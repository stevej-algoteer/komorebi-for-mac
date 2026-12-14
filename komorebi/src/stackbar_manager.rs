//! Draws a bar of tabs above stacks, with one tab for each window.
//!
//! A thread works out which bars there should be from the state of the window manager, and hands
//! them to the main thread, which is the only one to touch AppKit.

use crate::core::Rect;
use crate::core::StackbarLabel;
use crate::core::StackbarMode;
use crate::core_graphics::CoreGraphicsApi;
use crate::current_space_id;
use crate::window_manager::WindowManager;
use color_eyre::eyre;
use color_eyre::eyre::OptionExt;
use crossbeam_channel::Receiver;
use crossbeam_channel::RecvTimeoutError;
use crossbeam_channel::Sender;
use crossbeam_utils::atomic::AtomicCell;
use dispatch2::DispatchQueue;
use komorebi_themes::colour::Rgb;
use lazy_static::lazy_static;
use objc2::DefinedClass;
use objc2::MainThreadMarker;
use objc2::MainThreadOnly;
use objc2::define_class;
use objc2::msg_send;
use objc2::rc::Retained;
use objc2::rc::autoreleasepool;
use objc2_app_kit::NSBackingStoreType;
use objc2_app_kit::NSColor;
use objc2_app_kit::NSEvent;
use objc2_app_kit::NSFont;
use objc2_app_kit::NSLineBreakMode;
use objc2_app_kit::NSNormalWindowLevel;
use objc2_app_kit::NSPanel;
use objc2_app_kit::NSTextAlignment;
use objc2_app_kit::NSTextField;
use objc2_app_kit::NSView;
use objc2_app_kit::NSWindowAnimationBehavior;
use objc2_app_kit::NSWindowCollectionBehavior;
use objc2_app_kit::NSWindowOrderingMode;
use objc2_app_kit::NSWindowStyleMask;
use objc2_core_graphics::CGMainDisplayID;
use objc2_foundation::NSInteger;
use objc2_foundation::NSPoint;
use objc2_foundation::NSRect;
use objc2_foundation::NSSize;
use objc2_foundation::NSString;
use parking_lot::Mutex;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::OnceLock;
use std::sync::atomic::AtomicI32;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::Ordering;
use std::time::Duration;

pub static STACKBAR_FONT_SIZE: AtomicI32 = AtomicI32::new(0); // 0 will produce the system default
pub static STACKBAR_FOCUSED_TEXT_COLOUR: AtomicU32 = AtomicU32::new(16777215); // white
pub static STACKBAR_UNFOCUSED_TEXT_COLOUR: AtomicU32 = AtomicU32::new(11776947); // gray text
pub static STACKBAR_TAB_BACKGROUND_COLOUR: AtomicU32 = AtomicU32::new(3355443); // gray
pub static STACKBAR_TAB_HEIGHT: AtomicI32 = AtomicI32::new(40);
pub static STACKBAR_TAB_WIDTH: AtomicI32 = AtomicI32::new(200);
pub static STACKBAR_LABEL: AtomicCell<StackbarLabel> = AtomicCell::new(StackbarLabel::Title);
pub static STACKBAR_MODE: AtomicCell<StackbarMode> = AtomicCell::new(StackbarMode::Never);

lazy_static! {
    pub static ref STACKBAR_FONT_FAMILY: Mutex<Option<String>> = Mutex::new(None);
}

/// Nothing tells komorebi that the title of a window changed, so titles are read again this often
/// while there are bars to show them in
const TITLE_REFRESH: Duration = Duration::from_secs(2);

/// Space between the edges of a tab and its text
const TAB_PADDING: f64 = 8.0;

static CHANNEL: OnceLock<(Sender<()>, Receiver<()>)> = OnceLock::new();

fn channel() -> &'static (Sender<()>, Receiver<()>) {
    CHANNEL.get_or_init(|| crossbeam_channel::bounded(1))
}

/// Asks for the bars to be brought up to date. One request in the queue covers all that follow.
pub fn send_notification() {
    let _ = channel().0.try_send(());
}

pub fn should_have_stackbar(window_count: usize) -> bool {
    match STACKBAR_MODE.load() {
        StackbarMode::Always => window_count > 0,
        StackbarMode::OnStack => window_count > 1,
        StackbarMode::Never => false,
    }
}

/// Everything that decides what a bar looks like
#[derive(Debug, Clone, PartialEq)]
struct Bar {
    container_id: String,
    /// Left, top, width and height, from the top left of the main display
    rect: Rect,
    titles: Vec<String>,
    focused: usize,
    focused_window_id: u32,
    /// Focusing a window brings it in front of its bar, so the bar has to be ordered again
    has_focus: bool,
    style: Style,
}

#[derive(Debug, Clone, PartialEq)]
struct Style {
    tab_width: i32,
    font_family: Option<String>,
    font_size: i32,
    focused_text: u32,
    unfocused_text: u32,
    background: u32,
}

impl Style {
    fn current() -> Self {
        Self {
            tab_width: STACKBAR_TAB_WIDTH.load(Ordering::SeqCst),
            font_family: STACKBAR_FONT_FAMILY.lock().clone(),
            font_size: STACKBAR_FONT_SIZE.load(Ordering::SeqCst),
            focused_text: STACKBAR_FOCUSED_TEXT_COLOUR.load(Ordering::SeqCst),
            unfocused_text: STACKBAR_UNFOCUSED_TEXT_COLOUR.load(Ordering::SeqCst),
            background: STACKBAR_TAB_BACKGROUND_COLOUR.load(Ordering::SeqCst),
        }
    }
}

/// The width of a tab: the configured one, or less when the tabs would not all fit
fn tab_width(configured: f64, bar_width: f64, tabs: usize) -> f64 {
    configured.min(bar_width / tabs.max(1) as f64).max(1.0)
}

/// The tab at a distance from the left of the bar, if there is one
fn tab_at(x: f64, tab_width: f64, tabs: usize) -> Option<usize> {
    if x < 0.0 {
        return None;
    }

    let idx = (x / tab_width) as usize;
    (idx < tabs).then_some(idx)
}

pub fn listen_for_notifications(wm: Arc<Mutex<WindowManager>>) {
    let clicked_wm = wm.clone();
    let on_click: OnClick = Arc::new(move |container_id, idx| {
        let wm = clicked_wm.clone();
        // Clicks come in on the main thread, and the window manager waits for things that happen
        // there while it is locked
        std::thread::spawn(move || {
            if let Err(error) = focus_window(&wm, &container_id, idx) {
                tracing::warn!("could not focus the window of a tab: {error}");
            }
        });
    });

    std::thread::spawn(move || {
        tracing::info!("listening");

        let mut shown: Vec<Bar> = vec![];

        loop {
            let received = if shown.is_empty() {
                channel()
                    .1
                    .recv()
                    .map_err(|_| RecvTimeoutError::Disconnected)
            } else {
                channel().1.recv_timeout(TITLE_REFRESH)
            };

            if matches!(received, Err(RecvTimeoutError::Disconnected)) {
                return;
            }

            let bars = wanted_bars(&wm);
            if bars != shown {
                shown.clone_from(&bars);
                let on_click = on_click.clone();
                DispatchQueue::main().exec_async(move || {
                    autoreleasepool(|_| show(&bars, &on_click));
                });
            }
        }
    });
}

fn wanted_bars(wm: &Arc<Mutex<WindowManager>>) -> Vec<Bar> {
    if matches!(STACKBAR_MODE.load(), StackbarMode::Never) {
        return vec![];
    }

    let height = STACKBAR_TAB_HEIGHT.load(Ordering::SeqCst);
    let style = Style::current();
    let mut stacks = vec![];

    {
        let wm = wm.lock();
        let on_another_space = wm.space_id.is_some()
            && current_space_id().is_some()
            && wm.space_id != current_space_id();

        if wm.is_paused || on_another_space {
            return vec![];
        }

        for (monitor_idx, monitor) in wm.monitors().iter().enumerate() {
            let Some(workspace) = monitor.focused_workspace() else {
                continue;
            };

            if !workspace.tile || workspace.monocle_container.is_some() {
                continue;
            }

            for (idx, container) in workspace.containers().iter().enumerate() {
                if should_have_stackbar(container.windows().len())
                    && let Some(tile) = workspace.latest_layout.get(idx)
                {
                    let has_focus = monitor_idx == wm.focused_monitor_idx()
                        && idx == workspace.focused_container_idx();
                    stacks.push((container.clone(), *tile, has_focus));
                }
            }
        }
    }

    // An app that is busy can take long to say what the titles of its windows are, so they are
    // read when the window manager is no longer locked
    stacks
        .into_iter()
        .filter_map(|(container, tile, has_focus)| {
            Some(Bar {
                rect: Rect {
                    left: tile.left,
                    top: tile.top - height,
                    right: tile.right,
                    bottom: height,
                },
                titles: container
                    .windows()
                    .iter()
                    .map(|w| {
                        let title = match STACKBAR_LABEL.load() {
                            StackbarLabel::Title => w.title().filter(|t| !t.is_empty()),
                            StackbarLabel::Process => None,
                        };
                        title.or_else(|| w.exe()).unwrap_or_default()
                    })
                    .collect(),
                focused: container.focused_window_idx(),
                focused_window_id: container.focused_window()?.id,
                container_id: container.id,
                has_focus,
                style: style.clone(),
            })
        })
        .collect()
}

/// Shows the window of a stack whose tab was clicked
fn focus_window(wm: &Mutex<WindowManager>, container_id: &str, idx: usize) -> eyre::Result<()> {
    let mut wm = wm.lock();

    let (monitor_idx, container_idx) = wm
        .monitors()
        .iter()
        .enumerate()
        .find_map(|(m, monitor)| {
            monitor
                .focused_workspace()?
                .containers()
                .iter()
                .position(|c| c.id == container_id)
                .map(|c| (m, c))
        })
        .ok_or_eyre("the stack of the tab is not on show any more")?;

    wm.focus_monitor(monitor_idx)?;
    wm.focused_workspace_mut()?.focus_container(container_idx);
    wm.focus_container_window(idx)?;
    drop(wm);

    crate::border_manager::send_notification(None, None, false);

    Ok(())
}

/// Called with the container and the tab that was clicked
type OnClick = Arc<dyn Fn(String, usize) + Send + Sync>;

struct TabsIvars {
    container_id: String,
    tab_width: f64,
    tabs: usize,
    on_click: OnClick,
}

define_class! {
    #[unsafe(super(NSView))]
    #[thread_kind = MainThreadOnly]
    #[ivars = TabsIvars]
    struct TabsView;

    impl TabsView {
        #[unsafe(method(acceptsFirstMouse:))]
        fn accepts_first_mouse(&self, _event: Option<&NSEvent>) -> bool {
            true
        }

        // Clicks on a title belong to its tab
        #[unsafe(method(hitTest:))]
        fn hit_test(&self, _point: NSPoint) -> *const NSView {
            let view: &NSView = self;
            view
        }

        #[unsafe(method(mouseDown:))]
        fn mouse_down(&self, event: &NSEvent) {
            let ivars = self.ivars();
            // The view fills its window, so a place in one is the same place in the other
            let Some(idx) = tab_at(event.locationInWindow().x, ivars.tab_width, ivars.tabs) else {
                return;
            };

            (ivars.on_click)(ivars.container_id.clone(), idx);
        }
    }
}

impl TabsView {
    fn new(mtm: MainThreadMarker, frame: NSRect, ivars: TabsIvars) -> Retained<Self> {
        let this = Self::alloc(mtm).set_ivars(ivars);
        unsafe { msg_send![super(this), initWithFrame: frame] }
    }
}

thread_local! {
    /// Only ever used on the main thread
    static PANELS: RefCell<HashMap<String, (Bar, Retained<NSPanel>)>> =
        RefCell::new(HashMap::new());
}

fn show(bars: &[Bar], on_click: &OnClick) {
    let Some(mtm) = MainThreadMarker::new() else {
        tracing::error!("stackbars can only be shown from the main thread");
        return;
    };

    PANELS.with_borrow_mut(|panels| {
        panels.retain(|id, (_, panel)| {
            let keep = bars.iter().any(|b| &b.container_id == id);
            if !keep {
                panel.close();
            }
            keep
        });

        for bar in bars {
            let panel = match panels.get(&bar.container_id) {
                Some((_, panel)) => panel.clone(),
                None => new_panel(mtm),
            };

            if panels.get(&bar.container_id).map(|(shown, _)| shown) != Some(bar) {
                let frame = ns_rect(&bar.rect);
                panel.setFrame_display(frame, false);
                draw_tabs(mtm, &panel, bar, frame.size, on_click);
            }

            panel.orderWindow_relativeTo(
                NSWindowOrderingMode::Below,
                bar.focused_window_id as NSInteger,
            );

            panels.insert(bar.container_id.clone(), (bar.clone(), panel));
        }
    });
}

/// AppKit measures from the bottom left of the main display
fn ns_rect(rect: &Rect) -> NSRect {
    let main = Rect::from(CoreGraphicsApi::display_bounds(CGMainDisplayID()));

    NSRect::new(
        NSPoint::new(
            f64::from(rect.left),
            f64::from(main.bottom - rect.top - rect.bottom),
        ),
        NSSize::new(f64::from(rect.right), f64::from(rect.bottom)),
    )
}

fn new_panel(mtm: MainThreadMarker) -> Retained<NSPanel> {
    let panel = NSPanel::initWithContentRect_styleMask_backing_defer(
        NSPanel::alloc(mtm),
        NSRect::ZERO,
        NSWindowStyleMask::Borderless | NSWindowStyleMask::NonactivatingPanel,
        NSBackingStoreType::Buffered,
        false,
    );

    // The panel is released when the last reference to it goes, and not when it is closed as well
    unsafe { panel.setReleasedWhenClosed(false) };
    panel.setAnimationBehavior(NSWindowAnimationBehavior::None);
    panel.setRestorable(false);
    panel.setHidesOnDeactivate(false);
    panel.setHasShadow(false);
    panel.setLevel(NSNormalWindowLevel);
    panel.setMovableByWindowBackground(false);
    panel.setCollectionBehavior(
        NSWindowCollectionBehavior::CanJoinAllSpaces
            | NSWindowCollectionBehavior::Stationary
            | NSWindowCollectionBehavior::IgnoresCycle,
    );

    panel
}

fn ns_color(colour: u32) -> Retained<NSColor> {
    let rgb = Rgb::from(colour);

    NSColor::colorWithSRGBRed_green_blue_alpha(
        f64::from(rgb.r) / 255.0,
        f64::from(rgb.g) / 255.0,
        f64::from(rgb.b) / 255.0,
        1.0,
    )
}

fn draw_tabs(mtm: MainThreadMarker, panel: &NSPanel, bar: &Bar, size: NSSize, on_click: &OnClick) {
    let tabs = bar.titles.len();
    let width = tab_width(f64::from(bar.style.tab_width), size.width, tabs);
    let view = TabsView::new(
        mtm,
        NSRect::new(NSPoint::ZERO, size),
        TabsIvars {
            container_id: bar.container_id.clone(),
            tab_width: width,
            tabs,
            on_click: on_click.clone(),
        },
    );

    let font_size = match bar.style.font_size {
        size if size > 0 => f64::from(size),
        _ => NSFont::smallSystemFontSize(),
    };
    let font = bar
        .style
        .font_family
        .as_ref()
        .and_then(|name| NSFont::fontWithName_size(&NSString::from_str(name), font_size))
        .unwrap_or_else(|| NSFont::boldSystemFontOfSize(font_size));

    for (idx, title) in bar.titles.iter().enumerate() {
        let label = NSTextField::labelWithString(&NSString::from_str(title), mtm);
        label.setFont(Some(&font));
        label.setTextColor(Some(&ns_color(if idx == bar.focused {
            bar.style.focused_text
        } else {
            bar.style.unfocused_text
        })));
        label.setAlignment(NSTextAlignment::Center);
        label.setLineBreakMode(NSLineBreakMode::ByTruncatingTail);

        let height = label.intrinsicContentSize().height.min(size.height);
        label.setFrame(NSRect::new(
            NSPoint::new(
                idx as f64 * width + TAB_PADDING,
                ((size.height - height) / 2.0).round(),
            ),
            NSSize::new((width - TAB_PADDING * 2.0).max(1.0), height),
        ));
        view.addSubview(&label);
    }

    panel.setBackgroundColor(Some(&ns_color(bar.style.background)));
    panel.setContentView(Some(&view));
    panel.displayIfNeeded();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tabs_shrink_when_they_do_not_all_fit() {
        assert_eq!(tab_width(100.0, 960.0, 3), 100.0);
        assert_eq!(tab_width(100.0, 960.0, 12), 80.0);
        assert_eq!(tab_width(100.0, 960.0, 0), 100.0);
    }

    #[test]
    fn a_click_is_on_the_tab_under_it() {
        assert_eq!(tab_at(0.0, 100.0, 3), Some(0));
        assert_eq!(tab_at(99.9, 100.0, 3), Some(0));
        assert_eq!(tab_at(100.0, 100.0, 3), Some(1));
        assert_eq!(tab_at(299.0, 100.0, 3), Some(2));
    }

    #[test]
    fn a_click_beside_the_tabs_is_on_none() {
        assert_eq!(tab_at(300.0, 100.0, 3), None);
        assert_eq!(tab_at(-1.0, 100.0, 3), None);
    }
}
