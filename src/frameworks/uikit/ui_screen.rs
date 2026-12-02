/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//! `UIScreen`.

use crate::frameworks::core_graphics::{CGFloat, CGPoint, CGRect, CGSize};
use crate::window::DeviceOrientation;
use crate::objc::{id, msg, msg_class, nil, objc_classes, ClassExports, TrivialHostObject, SEL};

#[derive(Default)]
pub struct State {
    main_screen: Option<id>,
}

pub const CLASSES: ClassExports = objc_classes! {

(env, this, _cmd);

@implementation UIScreen: NSObject

// MARK: - Singleton

+ (id)mainScreen {
    if let Some(screen) = env.framework_state.uikit.ui_screen.main_screen {
        screen
    } else {
        let new = env.objc.alloc_static_object(
            this,
            Box::new(TrivialHostObject),
            &mut env.mem,
        );
        env.framework_state.uikit.ui_screen.main_screen = Some(new);
        new
    }
}

+ (id)screens {
    // Only one screen is ever available.
    let main: id = msg![env; this mainScreen];
    msg_class![env; NSArray arrayWithObject:main]
}

// MARK: - Retain / release (singleton — no-ops)

- (id)retain      { this }
- (())release     {}
- (id)autorelease { this }

// MARK: - Geometry

- (CGRect)bounds {
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_UISCREEN_LANDSCAPE_ONLY").is_ok()
    {
        // MEGAHLE_BTC_FORCE_UISCREEN_LANDSCAPE_ONLY
        let rect = CGRect {
            origin: crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 },
            size: crate::frameworks::core_graphics::CGSize {
                width: std::env::var("MEGAHLE_BTC_UISCREEN_W").ok().and_then(|v| v.parse().ok()).unwrap_or(1024.0),
                height: std::env::var("MEGAHLE_BTC_UISCREEN_H").ok().and_then(|v| v.parse().ok()).unwrap_or(768.0),
            },
        };
        log!("BTC FORCE UISCREEN LANDSCAPE ONLY: bounds -> {:?}", rect);
        return rect;
    }

    // BTC_FORCE_UISCREEN_LANDSCAPE_BOUNDS
    // Break the Cookie Sports is a landscape-only Kobold2D/Cocos2D app.
    // If UIScreen.bounds stays 320x480, UIWindow/EAGLView are created portrait,
    // and Cocos builds a portrait projection even if GL viewport is forced later.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                && std::env::var("MEGAHLE_BTC_FORCE_UISCREEN_640x480").is_ok()
            {
        if std::env::var("MEGAHLE_BTC_FORCE_IPAD_LANDSCAPE_SURFACE").is_ok() {
            // BTC_FORCE_UISCREEN_IPAD_LANDSCAPE
            let rect = CGRect {
                origin: crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 },
                size: crate::frameworks::core_graphics::CGSize {
                width: std::env::var("MEGAHLE_BTC_UISCREEN_W").ok().and_then(|v| v.parse().ok()).unwrap_or(1024.0),
                height: std::env::var("MEGAHLE_BTC_UISCREEN_H").ok().and_then(|v| v.parse().ok()).unwrap_or(768.0),
            },
            };
            log!("BTC FORCE UISCREEN: bounds -> {:?}", rect);
            return rect;
        }

        let rect = crate::frameworks::core_graphics::CGRect {
            origin: crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 },
            size: crate::frameworks::core_graphics::CGSize { width: 640.0, height: 480.0 },
        };
        log!("BTC FORCE UISCREEN: bounds -> {:?}", rect);
        return rect;
    }

    let (mut width, mut height) = env.window().device_family().portrait_size();

// MegaHLE Buddy/Bear modern-landscape hack:
// these apps are landscape games, but if UIScreen.bounds reports portrait,
// their UIKit window can be 320x480 or 768x1024 while GL renders 480x320
// or 1024x768, causing a black/portrait screen after loading.
let megahle_buddy_bear_landscape =
    !env.is_app_picker
    && matches!(
        env.bundle.bundle_identifier(),
        "com.chillfleet.buddy"
            | "com.playgendary.bear.adfree"
            | "com.crustalli.ktbnmhd"
    );

if megahle_buddy_bear_landscape {
    match env.window().current_rotation() {
        DeviceOrientation::LandscapeLeft | DeviceOrientation::LandscapeRight => {
            std::mem::swap(&mut width, &mut height);
        }
        _ => {}
    }
}
    CGRect {
        origin: CGPoint { x: 0.0, y: 0.0 },
        size: CGSize {
            width:  width  as CGFloat,
            height: height as CGFloat,
        },
    }
}

- (CGRect)nativeBounds {
    // Same as bounds at scale 1 — we don't model the physical pixel grid.
    msg![env; this bounds]
}

- (CGRect)applicationFrame {
    let mut bounds: CGRect = msg![env; this bounds];
    const STATUS_BAR_HEIGHT: CGFloat = 20.0;
    if !env.framework_state.uikit.ui_application.status_bar_hidden {
        bounds.origin.y    += STATUS_BAR_HEIGHT;
        bounds.size.height -= STATUS_BAR_HEIGHT;
    }
    bounds
}

// MARK: - Scale

- (CGFloat)scale {
    env.window().device_family().scale_factor() as CGFloat
}

- (CGFloat)nativeScale {
    // Physical pixels == points for our purposes.
    1.0
}

// MARK: - Brightness

- (CGFloat)brightness {
    1.0
}

- (())setBrightness:(CGFloat)_brightness {
    log!("TODO: [UIScreen setBrightness:] (not implemented)");
}

- (bool)wantsSoftwareDimming {
    false
}

- (())setWantsSoftwareDimming:(bool)_value {
    log!("TODO: [UIScreen setWantsSoftwareDimming:] (not implemented)");
}

// MARK: - Display mode / overscan

- (id)currentMode {
    let (mut width, mut height) = env.window().device_family().portrait_size();

// MegaHLE Buddy/Bear modern-landscape hack:
// these apps are landscape games, but if UIScreen.bounds reports portrait,
// their UIKit window can be 320x480 or 768x1024 while GL renders 480x320
// or 1024x768, causing a black/portrait screen after loading.
let megahle_buddy_bear_landscape =
    !env.is_app_picker
    && matches!(
        env.bundle.bundle_identifier(),
        "com.chillfleet.buddy"
            | "com.playgendary.bear.adfree"
            | "com.crustalli.ktbnmhd"
    );

if megahle_buddy_bear_landscape {
    match env.window().current_rotation() {
        DeviceOrientation::LandscapeLeft | DeviceOrientation::LandscapeRight => {
            std::mem::swap(&mut width, &mut height);
        }
        _ => {}
    }
}
    let size = CGSize {
        width:  width  as CGFloat,
        height: height as CGFloat,
    };

    // Call your new helper function directly
    crate::frameworks::uikit::ui_screen_mode::from_size(env, size, 1.0)
}

- (id)preferredMode {
    nil
}

- (id)availableModes {
    msg_class![env; NSArray new]
}

// Apple's
// <https://developer.apple.com/documentation/uikit/uiscreen/1617815-setcurrentmode>
// (now deprecated, was originally on UIScreen but in iOS 5+ Apple moved
// resolution control to UIScreenMode itself). The setter is documented as
// a no-op on screens that have only a single supported mode, which is
// the case for every device we emulate (a single fixed framebuffer).
// Accept the call so apps that probe / try to set the mode at launch
// don't get a "doesNotRecognizeSelector" log spam.
- (())setCurrentMode:(id)_mode {
    log_dbg!("[UIScreen setCurrentMode:] ignored; we emulate a single fixed display mode.");
}

- (CGFloat)overscanCompensationInsets {
    // UIEdgeInsetsZero as four floats would need a custom return type.
    // Return 0.0 as a stand-in; the real return type is UIEdgeInsets.
    0.0
}

// MARK: - Mirroring (iOS 4.3+)

- (id)mirroredScreen {
    nil
}

- (bool)isCaptured {
    false
}

// MARK: - Coordinate conversion helpers

- (CGRect)convertRect:(CGRect)rect toScreen:(id)_other_screen {
    // Single-screen device — coordinates are always the same.
    rect
}

- (CGRect)convertRect:(CGRect)rect fromScreen:(id)_other_screen {
    rect
}

- (CGPoint)convertPoint:(CGPoint)point toScreen:(id)_other_screen {
    point
}

- (CGPoint)convertPoint:(CGPoint)point fromScreen:(id)_other_screen {
    point
}
// MARK: - Display Link

- (id)displayLinkWithTarget:(id)target selector:(SEL)selector {
    msg_class![env; CADisplayLink displayLinkWithTarget:target selector:selector]
}

@end

};
