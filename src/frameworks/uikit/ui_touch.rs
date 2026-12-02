/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0.
 * If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//! `UITouch`.

use super::ui_event;
use crate::frameworks::core_graphics::{CGPoint, CGRect};
use crate::frameworks::foundation::{NSInteger, NSTimeInterval, NSUInteger};
use crate::mem::MutVoidPtr;
use crate::objc::{
    autorelease, id, msg, msg_class, msg_send_no_type_checking, nil, objc_classes, release, retain,
    ClassExports, HostObject, NSZonePtr,
};
use crate::window::{Coords, Event, FingerId};
use crate::Environment;
use std::collections::hash_map::{Entry, HashMap};
use std::collections::HashSet;

pub type UITouchPhase = NSInteger;
pub const UITouchPhaseBegan: UITouchPhase = 0;
pub const UITouchPhaseMoved: UITouchPhase = 1;
pub const UITouchPhaseStationary: UITouchPhase = 2;
pub const UITouchPhaseEnded: UITouchPhase = 3;

#[derive(Default)]
pub struct State {
    pub current_touches: HashMap<FingerId, id>,
}

#[derive(Default)]
pub(super) struct UITouchHostObject {
    pub(super) view: id,
    pub(super) window: id,
    location: CGPoint,
    previous_location: CGPoint,
    timestamp: NSTimeInterval,
    phase: UITouchPhase,
}
impl HostObject for UITouchHostObject {}

pub const CLASSES: ClassExports = objc_classes! {

(env, this, _cmd);

@implementation UITouch: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(UITouchHostObject {
        view: nil,
        window: nil,
        location: CGPoint { x: 0.0, y: 0.0 },
        previous_location: CGPoint { x: 0.0, y: 0.0 },
        timestamp: 0.0,
        phase: UITouchPhaseBegan,
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

- (())dealloc {
    let &mut UITouchHostObject { view, window, .. } = env.objc.borrow_mut(this);
    release(env, view);
    release(env, window);
    env.objc.dealloc_object(this, &mut env.mem)
}


- (CGPoint)locationInView:(id)that_view {
    let &UITouchHostObject { location, window, .. } = env.objc.borrow(this);

    let location_in_window: CGPoint = msg![env; window
        convertPoint:location fromWindow:nil];

    let mut out: CGPoint = if that_view == nil {
        location_in_window
    } else {
        msg![env; that_view convertPoint:location_in_window fromView:window]
    };

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if let Ok(mode) = std::env::var("MEGAHLE_BTC_LOCATION_FIX") {
            let before_x = out.x;
            let before_y = out.y;

            let ox = std::env::var("MEGAHLE_BTC_LOCATION_OX")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(384.0);
            let oy = std::env::var("MEGAHLE_BTC_LOCATION_OY")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(288.0);

            match mode.as_str() {
                "plus384x" | "x+" => {
                    out.x += ox;
                }
                "minus384x" | "x-" => {
                    out.x -= ox;
                }
                "plus288y" | "y+" => {
                    out.y += oy;
                }
                "minus288y" | "y-" => {
                    out.y -= oy;
                }"plus384x_plus288y" | "x+y+" => {
                    out.x += ox;
                    out.y += oy;
                }
                "plus384x_minus288y" | "x+y-" => {
                    out.x += ox;
                    out.y -= oy;
                }
                "minus384x_plus288y" | "x-y+" => {
                    out.x -= ox;
                    out.y += oy;
                }
                "minus384x_minus288y" | "x-y-" => {
                    out.x -= ox;
                    out.y -= oy;
                }
                "swap" => {
                    out = CGPoint { x: out.y, y: out.x };
                }
                "rot_left_640" => {
                    out = CGPoint { x: out.y, y: 640.0 - out.x };
                }
                "rot_right_640" => {
                    out = CGPoint { x: 480.0 - out.y, y: out.x };
                }
                "flip_y_1024" => {
                    out.y = 1024.0 - out.y;
                }
                "flip_y_768" => {
                    out.y = 768.0 - out.y;
                }
                "flip_y_1024_xminus384" => {
                    out.x -= ox;
                    out.y = 1024.0 - out.y;
                }
                "flip_y_1024_xminus384_yminus" => {
                    out.x -= ox;
                    out.y = 1024.0 - out.y - oy;
                }
                "flip_y_1024_xminus384_yplus" => {
                    out.x -= ox;
                    out.y = 1024.0 - out.y + oy;
                }
                "affine" => {
                    let ax = std::env::var("MEGAHLE_BTC_AFFINE_AX").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1.0);
                    let bx = std::env::var("MEGAHLE_BTC_AFFINE_BX").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(0.0);
                    let ay = std::env::var("MEGAHLE_BTC_AFFINE_AY").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(-1.0);
                    let by = std::env::var("MEGAHLE_BTC_AFFINE_BY").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1024.0);
                    out.x = out.x * ax + bx;
                    out.y = out.y * ay + by;
                }
                "flip_y_1024_xplus384" => {
                    out.x += ox;
                    out.y = 1024.0 - out.y;
                }
                other => {
                    log!("BTC LOCATION FIX: unknown mode {}", other);
                }
            }

            let after_x = out.x;
            let after_y = out.y;
            log!(
                "BTC LOCATION FIX locationInView mode={} before=({}, {}) after=({}, {}) view={:?}",
                mode,
                before_x,
                before_y,
                after_x,
                after_y,
                that_view
            );
        }
    }

    out
}



- (CGPoint)previousLocationInView:(id)that_view {
    let &UITouchHostObject { previous_location, window, .. } = env.objc.borrow(this);

    let location_in_window: CGPoint = msg![env; window
        convertPoint:previous_location fromWindow:nil];

    let mut out: CGPoint = if that_view == nil {
        location_in_window
    } else {
        msg![env; that_view convertPoint:location_in_window fromView:window]
    };

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if let Ok(mode) = std::env::var("MEGAHLE_BTC_LOCATION_FIX") {
            let ox = std::env::var("MEGAHLE_BTC_LOCATION_OX")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(384.0);
            let oy = std::env::var("MEGAHLE_BTC_LOCATION_OY")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(288.0);

            match mode.as_str() {
                "plus384x" | "x+" => out.x += ox,
                "minus384x" | "x-" => out.x -= ox,
                "plus288y" | "y+" => out.y += oy,
                "minus288y" | "y-" => out.y -= oy,
                "plus384x_plus288y" | "x+y+" => { out.x += ox; out.y += oy; }
                "plus384x_minus288y" | "x+y-" => { out.x += ox; out.y -= oy; }
                "minus384x_plus288y" | "x-y+" => { out.x -= ox; out.y += oy; }
                "minus384x_minus288y" | "x-y-" => { out.x -= ox; out.y -= oy; }
                "swap" => out = CGPoint { x: out.y, y: out.x },
                "rot_left_640" => out = CGPoint { x: out.y, y: 640.0 - out.x },
                "rot_right_640" => out = CGPoint { x: 480.0 - out.y, y: out.x },
                "flip_y_1024" => out.y = 1024.0 - out.y,
                "flip_y_768" => out.y = 768.0 - out.y,
                "flip_y_1024_xminus384" => { out.x -= ox; out.y = 1024.0 - out.y; }
                "flip_y_1024_xminus384_yminus" => { out.x -= ox; out.y = 1024.0 - out.y - oy; }
                "flip_y_1024_xminus384_yplus" => { out.x -= ox; out.y = 1024.0 - out.y + oy; }
                "affine" => {
                    let ax = std::env::var("MEGAHLE_BTC_AFFINE_AX").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1.0);
                    let bx = std::env::var("MEGAHLE_BTC_AFFINE_BX").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(0.0);
                    let ay = std::env::var("MEGAHLE_BTC_AFFINE_AY").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(-1.0);
                    let by = std::env::var("MEGAHLE_BTC_AFFINE_BY").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1024.0);
                    out.x = out.x * ax + bx;
                    out.y = out.y * ay + by;
                }
                "flip_y_1024_xplus384" => { out.x += ox; out.y = 1024.0 - out.y; }
                _ => {}
            }
        }
    }

    out
}


- (id)view {
    env.objc.borrow::<UITouchHostObject>(this).view
}

- (id)window {
    env.objc.borrow::<UITouchHostObject>(this).window
}

- (NSTimeInterval)timestamp {
    env.objc.borrow::<UITouchHostObject>(this).timestamp
}

- (NSUInteger)tapCount {
    1
}

- (UITouchPhase)phase {
    env.objc.borrow::<UITouchHostObject>(this).phase
}

@end

};


fn btc_touch_location(env: &Environment, coords: Coords) -> CGPoint {
    let mut x = coords.0;
    let mut y = coords.1;

    // MEGAHLE_BTC_TOUCH_ROTATE_640
    // BTC is currently visually rotated/off, but the game logic is still a 640x480 Cocos world.
    // Rotate host touch coordinates into the Cocos 640x480 space before EAGLView/CCTouchDispatcher see them.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if let Ok(mode) = std::env::var("MEGAHLE_BTC_TOUCH_ROTATE_640") {
            let old_x = x;
            let old_y = y;

            let sx = old_x.clamp(0.0_f32, 639.0_f32);
            let sy = old_y.clamp(0.0_f32, 479.0_f32);

            match mode.as_str() {
                // 90 degrees clockwise into 640x480.
                "cw" | "90" => {
                    x = (640.0_f32 * sy / 480.0).clamp(0.0_f32, 639.0_f32);
                    y = (480.0_f32 * (1.0_f32 - sx / 640.0)).clamp(0.0_f32, 479.0_f32);
                }
                // 90 degrees counter-clockwise into 640x480.
                "ccw" | "-90" | "270" => {
                    x = (640.0_f32 * (1.0_f32 - sy / 480.0)).clamp(0.0_f32, 639.0_f32);
                    y = (480.0_f32 * sx / 640.0).clamp(0.0_f32, 479.0_f32);
                }
                "180" => {
                    x = (639.0_f32 - sx).clamp(0.0_f32, 639.0_f32);
                    y = (479.0_f32 - sy).clamp(0.0_f32, 479.0_f32);
                }
                "flipx" => {
                    x = (639.0_f32 - sx).clamp(0.0_f32, 639.0_f32);
                    y = sy;
                }
                "flipy" => {
                    x = sx;
                    y = (479.0_f32 - sy).clamp(0.0_f32, 479.0_f32);
                }
                _ => {}
            }

            log!("BTC TOUCH ROTATE 640: mode={} ({}, {}) -> ({}, {})", mode, old_x, old_y, x, y);
        }
    }

    // BTC_TOUCH_PRESENT_REMAP
    // When BTC is visually presented as a scaled 640x480 game surface, map
    // host/presenter coordinates back into the game coordinate space.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_PRESENT_TUNE").ok().as_deref() == Some("1")
        && (x > 640.0 || y > 480.0)
    {
        let px = std::env::var("MEGAHLE_BTC_PRESENT_X").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(240.0);
        let py = std::env::var("MEGAHLE_BTC_PRESENT_Y").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(0.0);
        let pw = std::env::var("MEGAHLE_BTC_PRESENT_W").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1440.0);
        let ph = std::env::var("MEGAHLE_BTC_PRESENT_H").ok().and_then(|v| v.parse::<f32>().ok()).unwrap_or(1080.0);


        let old_x = x;
        let old_y = y;
        x = ((x - px) * 640.0_f32 / pw).clamp(0.0_f32, 639.0_f32);
        y = ((y - py) * 480.0_f32 / ph).clamp(0.0_f32, 479.0_f32);

        log!("BTC TOUCH REMAP: ({}, {}) -> ({}, {})", old_x, old_y, x, y);
    } else if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        log!("BTC TOUCH REMAP: already game coords ({}, {})", x, y);
    }

    // MEGAHLE_BTC_TOUCH_CROP_640_FROM_1024
    // In BTC crop mode, subtract the 1024x768 shell's original 640x480 window offset.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_TOUCH_CROP_640_FROM_1024").is_ok()
    {
        let ox = x;
        let oy = y;

        x = (x - 384.0).clamp(0.0, 640.0);
        y = (y - 288.0).clamp(0.0, 480.0);

        if std::env::var("MEGAHLE_BTC_TOUCH_COORD_LOG").is_ok() {
            log!("BTC TOUCH CROP 640 FROM 1024: ({}, {}) -> ({}, {})", ox, oy, x, y);
        }
    }

    // MEGAHLE_BTC_EXACT_TOUCH_RECOORD
    // Map host/view touch coords into BTC's real 640x480 game coords before
    // CCTouchDispatcher / KKInputTouch sees them. This is not a button box hack.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if let Ok(mode) = std::env::var("MEGAHLE_BTC_TOUCH_COORD_MODE") {
            let ox = x;
            let oy = y;

            let (nx, ny) = match mode.as_str() {
                // Host is portrait-ish 480x640, game wants LandscapeLeft 640x480.
                "portrait_to_landscape_left" | "pll" => (oy, 480.0 - ox),

                // Opposite landscape direction.
                "portrait_to_landscape_right" | "plr" => {
                    // BTC final presenter uses MEGAHLE_BTC_PRESENT_UV_ROT=cw.
                    // Convert displayed 1024x768 landscape click back into the
                    // game's original 480x320 Kobold2D/Cocos coordinate space.
                    //
                    // sx/sy are host/display coords after final-present rotation.
                    // The title/main menu is a 480x320 world drawn into a portrait
                    // 768x1024 surface, then rotated CW for display.
                    let sx = ox;
                    let sy = oy;
                    let gx = (sy / 768.0) * 480.0;
                    let gy = ((1024.0 - sx) / 1024.0) * 320.0;
                    (gx, gy)
                },

                // Upside-down 640x480.
                "landscape_180" | "180" => (640.0 - ox, 480.0 - oy),

                // Mirror fixes, useful if menu is horizontally/vertically flipped.
                "flipx" => (640.0 - ox, oy),
                "flipy" => (ox, 480.0 - oy),

                // No transform.
                "identity" | "none" => (ox, oy),

                other => {
                    log!("BTC EXACT TOUCH RECOORD: unknown mode {}, using identity", other);
                    (ox, oy)
                }
            };

            x = nx.clamp(0.0, 640.0);
            y = ny.clamp(0.0, 480.0);

            if std::env::var("MEGAHLE_BTC_TOUCH_COORD_LOG").is_ok() {
                log!("BTC EXACT TOUCH RECOORD: mode={} ({}, {}) -> ({}, {})", mode, ox, oy, x, y);
            }
        }
    }

    // MEGAHLE_BTC_SAVE_LAST_TOUCH_COORDS
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        std::env::set_var("MEGAHLE_BTC_LAST_TOUCH_X", format!("{}", x));
        std::env::set_var("MEGAHLE_BTC_LAST_TOUCH_Y", format!("{}", y));
        if std::env::var("MEGAHLE_BTC_TOUCH_COORD_LOG").is_ok() {
            log!("BTC TOUCH COORD SAVE: x={} y={}", x, y);
        }
    }

    CGPoint { x, y }
}


pub fn handle_event(env: &mut Environment, event: Event) {
    let touch_ids: Vec<id> = env
        .framework_state
        .uikit
        .ui_touch
        .current_touches
        .values()
        .cloned()
        .collect();
    for touch in touch_ids {
        env.objc.borrow_mut::<UITouchHostObject>(touch).phase = UITouchPhaseStationary;
    }
    match event {
        Event::TouchesDown(map) => handle_touches_down(env, map),
        Event::TouchesMove(map) => handle_touches_move(env, map),
        Event::TouchesUp(map) => handle_touches_up(env, map),
        other => {
            // ui_touch::handle_event only ever wants touch events; non-touch
            // events are filtered out before getting here. Log instead of
            // panicking the host if that contract is ever violated.
            log!(
                "Warning: ui_touch::handle_event: unsupported event {:?}; ignored.",
                other
            );
        }
    }
}

fn handle_touches_down(env: &mut Environment, map: HashMap<FingerId, Coords>) {
    let pool: id = msg_class![env;
        NSAutoreleasePool new];

    let timestamp: NSTimeInterval = {
        let process_info = msg_class![env; NSProcessInfo processInfo];
        msg![env; process_info systemUptime]
    };

    let touches: id = msg_class![env;
        NSMutableSet
        allocWithZone:(MutVoidPtr::null())];

    for (finger_id, coords) in map {
        if env
            .framework_state
            .uikit
            .ui_touch
            .current_touches
            .contains_key(&finger_id)
        {
            log!(
                "Warning: New touch {:?} initiated but old one exists.",
                finger_id
            );
            return handle_touches_move(env, HashMap::from([(finger_id, coords)]));
        }

        let location = btc_touch_location(env, coords);
        if env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump") {
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_X", format!("{}", coords.0));
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_Y", format!("{}", coords.1));
        }
        let new_touch: id = msg_class![env; UITouch alloc];
        *env.objc.borrow_mut(new_touch) = UITouchHostObject {
            view: nil,
            window: nil,
            location,
            previous_location: location,
            timestamp,
            phase: UITouchPhaseBegan,
        };
        autorelease(env, new_touch);

        let _: () = msg![env; touches addObject:new_touch];
        env.framework_state
            .uikit
            .ui_touch
            .current_touches
            .insert(finger_id, new_touch);
        retain(env, new_touch);
    }

    let all_touches_set: id = msg_class![env; NSMutableSet
        allocWithZone:(MutVoidPtr::null())];
    let existing_touches: Vec<id> = env
        .framework_state
        .uikit
        .ui_touch
        .current_touches
        .values()
        .cloned()
        .collect();
    for touch in existing_touches {
        let _: () = msg![env; all_touches_set addObject:touch];
    }

    let event = ui_event::new_event(env, all_touches_set);
    autorelease(env, event);
    let views_with_existing_touches: HashSet<id> = env
        .framework_state
        .uikit
        .ui_touch
        .current_touches
        .values()
        .map(|&touch| env.objc.borrow::<UITouchHostObject>(touch).view)
        .collect();
    let mut view_touches: HashMap<id, id> = HashMap::new();
    let touches_arr: id = msg![env; touches allObjects];
    let touches_count: NSUInteger = msg![env;
        touches_arr count];

    for i in 0..touches_count {
        let touch: id = msg![env;
            touches_arr objectAtIndex:i];
        let &UITouchHostObject { location, .. } = env.objc.borrow(touch);

        let windows = env.framework_state.uikit.ui_view.ui_window.windows.clone();
        let found_window = windows.iter().rev().find_map(|&window| {
            let location_in_window: CGPoint = msg![env; window
                convertPoint:location fromWindow:nil];
            if msg![env; window pointInside:location_in_window withEvent:event] {
                Some((window, location_in_window))
            } else {
                None
            }
        });
        // SUPER HACK: Если окно отвергло касание, силой отправляем его в
        // главное окно!
        let Some((window, location_in_window)) = found_window.or_else(|| {
            windows.last().map(|&window| {
                let lx = location.x;
                let ly = location.y;
                log!(
                    "SUPER HACK: Forcing rejected touch at ({}, {}) into window",
                    lx,
                    ly
                );
                let loc: CGPoint = msg![env; window convertPoint:location fromWindow:nil];
                (window, loc)
            })
        }) else {
            let lx = location.x;
            let ly = location.y;
            log!(
                "Couldn't find ANY window for touch at ({}, {}), discarding",
                lx,
                ly
            );
            continue;
        };
        let mut view: id = msg![env; window hitTest:location_in_window withEvent:event];
        if view == nil {
            log!("SUPER HACK: hitTest failed, forcing touch directly into the window");
            view = window;
        } else {
            let f: CGRect = msg![env;
                view frame];
            let view_class: crate::objc::Class = msg![env; view class];
            let class_name = env.objc.get_class_name(view_class).to_owned();
            let lx = location_in_window.x;
            let ly = location_in_window.y;
            log!(
                "Touch at ({}, {}) hit {} {:?} with frame {:?}",
                lx,
                ly,
                class_name,
                view,
                f,
            );
        }

        let is_multi_touch_enabled: bool = msg![env; view isMultipleTouchEnabled];
        if !is_multi_touch_enabled
            && (view_touches.contains_key(&view) || views_with_existing_touches.contains(&view))
        {
            let stuck: Vec<FingerId> = env
                .framework_state
                .uikit
                .ui_touch
                .current_touches
                .iter()
                .filter(|(_, &t)| {
                    env.objc.borrow::<UITouchHostObject>(t).view == view && t != touch
                })
                .map(|(&fid, _)| fid)
                .collect();
            if !stuck.is_empty() {
                for fid in stuck {
                    if let Some(t) = env
                        .framework_state
                        .uikit
                        .ui_touch
                        .current_touches
                        .remove(&fid)
                    {
                        release(env, t);
                    }
                }
            } else {
                continue;
            }
        }

        if let Entry::Vacant(e) = view_touches.entry(view) {
            let s: id = msg_class![env;
                NSMutableSet
                allocWithZone:(MutVoidPtr::null())];
            e.insert(s);
        }
        let v_set: id = *view_touches.get(&view).unwrap();
        let _: () = msg![env; v_set addObject:touch];
        retain(env, view);
        retain(env, window);
        {
            let t_obj = env.objc.borrow_mut::<UITouchHostObject>(touch);
            t_obj.view = view;
            t_obj.window = window;
            t_obj.location = location;
        }
    }

    for (view, v_set) in view_touches {
        // BTC_TOUCH_DISPATCH_TRACE
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
            let view_class: crate::objc::Class = msg![env; view class];
            let class_name = env.objc.get_class_name(view_class).to_owned();
            log!("BTC TOUCH DISPATCH: touchesBegan -> {} {:?}", class_name, view);
        }
        let _: () = msg![env;
            view touchesBegan:v_set withEvent:event];
    }
    release(env, pool);
}

fn handle_touches_move(env: &mut Environment, map: HashMap<FingerId, Coords>) {
    let pool: id = msg_class![env;
        NSAutoreleasePool new];
    let timestamp: NSTimeInterval = {
        let pi = msg_class![env; NSProcessInfo processInfo];
        msg![env; pi systemUptime]
    };

    let mut view_touches: HashMap<id, id> = HashMap::new();
    for (finger_id, coords) in map {
        let Some(&touch) = env
            .framework_state
            .uikit
            .ui_touch
            .current_touches
            .get(&finger_id)
        else {
            continue;
        };
        let location = btc_touch_location(env, coords);
        if env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump") {
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_X", format!("{}", coords.0));
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_Y", format!("{}", coords.1));
        }
        let view = env.objc.borrow::<UITouchHostObject>(touch).view;
        let host = env.objc.borrow_mut::<UITouchHostObject>(touch);
        if host.location == location {
            continue;
        }
        host.previous_location = host.location;
        host.location = location;
        host.timestamp = timestamp;
        host.phase = UITouchPhaseMoved;

        if let Entry::Vacant(e) = view_touches.entry(view) {
            let s: id = msg_class![env;
                NSMutableSet
                allocWithZone:(MutVoidPtr::null())];
            e.insert(s);
        }
        let v_set: id = *view_touches.get(&view).unwrap();
        let _: () = msg![env; v_set addObject:touch];
    }

    let all_touches_set: id = msg_class![env; NSMutableSet
        allocWithZone:(MutVoidPtr::null())];
    let existing: Vec<id> = env
        .framework_state
        .uikit
        .ui_touch
        .current_touches
        .values()
        .cloned()
        .collect();
    for t in existing {
        let _: () = msg![env; all_touches_set addObject:t];
    }

    let event = ui_event::new_event(env, all_touches_set);
    autorelease(env, event);
    for (view, v_set) in view_touches {
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
            let view_class: crate::objc::Class = msg![env; view class];
            let class_name = env.objc.get_class_name(view_class).to_owned();
            log!("BTC TOUCH DISPATCH: touchesMoved -> {} {:?}", class_name, view);
        }
        let _: () = msg![env;
            view touchesMoved:v_set withEvent:event];
    }
    release(env, pool);
}

fn drain_minionjump_pending_callback(env: &mut Environment, select_only: bool) {
    if env.bundle.bundle_identifier_opt() != Some("com.apprisetec9.minionjump") {
        return;
    }

    let Some(target_raw) = std::env::var("MEGAHLE_MINIONJUMP_PENDING_TARGET")
        .ok()
        .and_then(|v| v.parse::<u32>().ok())
    else {
        return;
    };
    let Some(sel_raw) = std::env::var("MEGAHLE_MINIONJUMP_PENDING_SEL")
        .ok()
        .and_then(|v| v.parse::<u32>().ok())
    else {
        return;
    };
    let sender_raw = std::env::var("MEGAHLE_MINIONJUMP_PENDING_SENDER")
        .ok()
        .and_then(|v| v.parse::<u32>().ok())
        .unwrap_or(0);
    let callback_name = std::env::var("MEGAHLE_MINIONJUMP_PENDING_CALLBACK")
        .unwrap_or_else(|_| "<unknown>".to_string());
    let stage =
        std::env::var("MEGAHLE_MINIONJUMP_PENDING_STAGE").unwrap_or_else(|_| "0".to_string());

    // Level selection needs to run while the ended UITouch/sender is still alive,
    // but scene-changing menu/result buttons need to run after touch cleanup so the
    // next scene does not inherit a stuck press state.
    let is_level_select = callback_name == "selectLVAction:";
    if select_only != is_level_select {
        return;
    }

    std::env::remove_var("MEGAHLE_MINIONJUMP_PENDING_TARGET");
    std::env::remove_var("MEGAHLE_MINIONJUMP_PENDING_SEL");
    std::env::remove_var("MEGAHLE_MINIONJUMP_PENDING_SENDER");
    std::env::remove_var("MEGAHLE_MINIONJUMP_PENDING_CALLBACK");
    std::env::remove_var("MEGAHLE_MINIONJUMP_PENDING_STAGE");

    if target_raw == 0 || sel_raw == 0 {
        return;
    }

    let target_id = id::from_bits(target_raw);
    let sender = id::from_bits(sender_raw);
    let callback_sel_ptr = crate::mem::ConstPtr::<u8>::from_bits(sel_raw);
    let callback_sel: crate::objc::SEL = unsafe { std::mem::transmute(callback_sel_ptr) };

    let drain_timing = if is_level_select {
        "before touch cleanup"
    } else {
        "after touch cleanup"
    };

    log!(
        "MegaHLE MinionJump: draining pending callback selector={} target={:?} sender={:?} stage={} {}",
        callback_name,
        target_id,
        sender,
        stage,
        drain_timing
    );

    if callback_name == "selectLVAction:" && sender != nil {
        // Minion Jump decides the selected level from the sender's tag.
        // The Cocos release argument can be a recreated menu item whose tag
        // is stale/missing after returning to level select. Restore the tag
        // from the stage captured at GrowStarButton factory time before
        // calling selectLVAction:.
        let stage_num = stage.parse::<NSInteger>().unwrap_or(1);
        let tag_value: NSInteger = stage_num.saturating_sub(1);
        let set_tag_sel = env
            .objc
            .register_host_selector("setTag:".to_string(), &mut env.mem);
        log!(
            "MegaHLE MinionJump: forcing selectLVAction sender {:?} tag={} for stage={}",
            sender,
            tag_value,
            stage
        );
        let _: () = msg_send_no_type_checking(env, (sender, set_tag_sel, tag_value));
    }

    if callback_name.ends_with(':') {
        let _: () = msg_send_no_type_checking(env, (target_id, callback_sel, sender));
    } else {
        let _: () = msg_send_no_type_checking(env, (target_id, callback_sel));
    }
}

fn handle_touches_up(env: &mut Environment, map: HashMap<FingerId, Coords>) {
    let pool: id = msg_class![env;
        NSAutoreleasePool new];
    let timestamp: NSTimeInterval = {
        let pi = msg_class![env; NSProcessInfo processInfo];
        msg![env; pi systemUptime]
    };

    let touches: id = msg_class![env;
        NSMutableSet
        allocWithZone:(MutVoidPtr::null())];
    let all_touches_set: id = msg_class![env;
        NSMutableSet
        allocWithZone:(MutVoidPtr::null())];
    let existing: Vec<id> = env
        .framework_state
        .uikit
        .ui_touch
        .current_touches
        .values()
        .cloned()
        .collect();
    for t in existing {
        let _: () = msg![env; all_touches_set addObject:t];
    }

    let mut view_touches: HashMap<id, id> = HashMap::new();
    let mut ended_touches: Vec<(FingerId, id)> = Vec::new();
    for (finger_id, coords) in map {
        let Some(&touch) = env
            .framework_state
            .uikit
            .ui_touch
            .current_touches
            .get(&finger_id)
        else {
            continue;
        };
        // Route touch-up coordinates through the same BTC remapping used by
        // touchesBegan / touchesMoved. Previously this used raw host coords,
        // so the released touch landed in a different coordinate space than
        // where it began -- Cocos2D/KKInput resolves CCMenuItem selection on
        // touch-end and rejected the release, so weapon buttons and the menu
        // exit never fired from a real tap.
        let location = btc_touch_location(env, coords);
        if env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump") {
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_X", format!("{}", coords.0));
            std::env::set_var("MEGAHLE_MINIONJUMP_LAST_TOUCH_Y", format!("{}", coords.1));
        }
        let view = env.objc.borrow::<UITouchHostObject>(touch).view;
        {
            let host = env.objc.borrow_mut::<UITouchHostObject>(touch);
            host.previous_location = host.location;
            host.location = location;
            host.timestamp = timestamp;
            host.phase = UITouchPhaseEnded;
        }

        let _: () = msg![env;
            touches addObject:touch];

        if let Entry::Vacant(e) = view_touches.entry(view) {
            let s: id = msg_class![env;
                NSMutableSet
                allocWithZone:(MutVoidPtr::null())];
            e.insert(s);
        }
        let v_set: id = *view_touches.get(&view).unwrap();
        let _: () = msg![env; v_set addObject:touch];
        // Keep the UITouch alive and still registered until after touchesEnded:
        // has been delivered. Some Cocos2D menu code asks about the touch while
        // handling touchesEnded; removing/releasing it early can make buttons
        // visually press/release without running their real action cleanly.
        ended_touches.push((finger_id, touch));
    }

    let event = ui_event::new_event(env, all_touches_set);
    autorelease(env, event);
    for (view, v_set) in view_touches {
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
            let view_class: crate::objc::Class = msg![env; view class];
            let class_name = env.objc.get_class_name(view_class).to_owned();
            log!("BTC TOUCH DISPATCH: touchesEnded -> {} {:?}", class_name, view);

            // BTC_DIRECT_ACTION_AFTER_TOUCHESENDED_DISPATCH
            // Call the remembered BTC menu/action target immediately after a real touch end.
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
                if let (Ok(action_name), Ok(target_hex)) = (
                    std::env::var("MEGAHLE_BTC_TAP_ACTION"),
                    std::env::var("MEGAHLE_BTC_ACTION_TARGET"),
                ) {
                    if let Ok(bits) = u32::from_str_radix(target_hex.trim_start_matches("0x"), 16) {
                        let target = crate::mem::MutPtr::from_bits(bits);
                        let sel = env.objc.register_host_selector(action_name.clone(), &mut env.mem);

                        log!(
                            "BTC DIRECT ACTION TOUCHEND: calling {} on target=0x{:08x}",
                            action_name,
                            bits
                        );

                        if action_name.ends_with(':') {
                            let _: () = msg_send_no_type_checking(env, (target, sel, nil));
                        } else {
                            let _: () = msg_send_no_type_checking(env, (target, sel));
                        }
                    } else {
                        log!("BTC DIRECT ACTION TOUCHEND: bad target hex {}", target_hex);
                    }
                } else {
                    {
                        // BTC_TITLE_TOUCH_SETNEWSCENE_FALLBACK
                        // The old working path reaches this touch-end hook, but the env action target
                        // can be missing. Use the MainScreen object already remembered by messages.rs
                        // and call the real title transition from the user's actual tap.
                        let mut btc_title_touch_handled = false;

                        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                            && std::env::var("MEGAHLE_BTC_TITLE_TOUCH_SETNEWSCENE").is_ok()
                            && std::env::var("MEGAHLE_BTC_TITLE_TOUCH_SETNEWSCENE_DONE").is_err()
                        {
                            if let Ok(main_s) = std::env::var("MEGAHLE_BTC_MAINSCREEN") {
                                let main_trim = main_s.trim();
                                let bits_opt = if let Some(hex) = main_trim.strip_prefix("0x") {
                                    u32::from_str_radix(hex, 16).ok()
                                } else {
                                    main_trim.parse::<u32>().ok()
                                        .or_else(|| u32::from_str_radix(main_trim, 16).ok())
                                };

                                if let Some(bits) = bits_opt {
                                    let target: id = crate::mem::MutPtr::from_bits(bits);
                                    let scene_num: i32 = std::env::var("MEGAHLE_BTC_TITLE_TOUCH_SCENE")
                                        .ok()
                                        .and_then(|v| v.parse::<i32>().ok())
                                        .unwrap_or(7);

                                    if target != nil {
                                        let sel = env.objc.register_host_selector("setNewScene:".to_string(), &mut env.mem);
                                        let _: () = msg_send_no_type_checking(env, (target, sel, scene_num));

                                        std::env::set_var("MEGAHLE_BTC_TITLE_TOUCH_SETNEWSCENE_DONE", "1");
                                        btc_title_touch_handled = true;

                                        log!(
                                            "BTC TITLE TOUCH SETNEWSCENE: MainScreen=0x{:08x} setNewScene:{}",
                                            bits,
                                            scene_num
                                        );
                                    }
                                } else {
                                    log!("BTC TITLE TOUCH SETNEWSCENE: bad MEGAHLE_BTC_MAINSCREEN={}", main_s);
                                }
                            } else {
                                log!("BTC TITLE TOUCH SETNEWSCENE: no MEGAHLE_BTC_MAINSCREEN remembered yet");
                            }
                        }

                        if !btc_title_touch_handled {
                            {
                        // BTC_DIRECT_TITLE_FALLBACK
                        // Real touch reached EAGLView but no remembered action target was installed.
                        // Use the MainScreen object remembered by messages.rs and call the real scene transition.
                        let mut btc_did_title_fallback = false;

                        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                            && std::env::var("MEGAHLE_BTC_TITLE_DIRECT_FALLBACK_DONE").is_err()
                        {
                            if let Ok(main_s) = std::env::var("MEGAHLE_BTC_MAINSCREEN") {
                                let main_raw = main_s.trim();
                                let bits_res = if let Some(hex) = main_raw.strip_prefix("0x").or_else(|| main_raw.strip_prefix("0X")) {
                                    u32::from_str_radix(hex, 16)
                                } else {
                                    main_raw.parse::<u32>().or_else(|_| u32::from_str_radix(main_raw, 16))
                                };

                                if let Ok(bits) = bits_res {
                                    let target: id = crate::mem::MutPtr::from_bits(bits);

                                    if target != nil {
                                        let scene_num: i32 = std::env::var("MEGAHLE_BTC_TITLE_DIRECT_SCENE")
                                            .ok()
                                            .and_then(|v| v.parse::<i32>().ok())
                                            .unwrap_or(7);

                                        let sel = env.objc.register_host_selector("setNewScene:".to_string(), &mut env.mem);
                                        let _: () = msg_send_no_type_checking(env, (target, sel, scene_num));

                                        std::env::set_var("MEGAHLE_BTC_TITLE_DIRECT_FALLBACK_DONE", "1");
                                        btc_did_title_fallback = true;

                                        log!(
                                            "BTC DIRECT TITLE FALLBACK: MainScreen=0x{:08x} setNewScene:{}",
                                            bits,
                                            scene_num
                                        );
                                    }
                                } else {
                                    log!("BTC DIRECT TITLE FALLBACK: bad MEGAHLE_BTC_MAINSCREEN={}", main_raw);
                                }
                            } else {
                                log!("BTC DIRECT TITLE FALLBACK: no MEGAHLE_BTC_MAINSCREEN yet");
                            }
                        }

                        if !btc_did_title_fallback {
                            log!("BTC DIRECT ACTION TOUCHEND: missing MEGAHLE_BTC_TAP_ACTION or MEGAHLE_BTC_ACTION_TARGET");
                        }
                    }
                        }
                    }
                }
            }
        }
        let _: () = msg![env;
            view touchesEnded:v_set withEvent:event];
    }

    // BTC_GAMEMANAGER_SETNEWSCENE_TEST
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if let Ok(scene_raw) = std::env::var("MEGAHLE_BTC_FORCE_SCENE") {
            if let Ok(scene_id) = scene_raw.parse::<i32>() {
                let setnew_sel = env.objc.register_host_selector("setNewScene:".to_string(), &mut env.mem);
                let shared_sel = env.objc.register_host_selector("sharedGameManager".to_string(), &mut env.mem);
                let inst_resp_sel = env.objc.register_host_selector("instancesRespondToSelector:".to_string(), &mut env.mem);

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                if let Some(gm_class_bits) = std::env::var("MEGAHLE_BTC_GAMEMANAGER_CLASS")
                    .ok()
                    .and_then(|v| v.parse::<u32>().ok())
                {
                    let gm_class = crate::objc::id::from_bits(gm_class_bits);

                    let class_responds: bool = msg![env; gm_class respondsToSelector:setnew_sel];
                    let instances_respond: bool = msg_send_no_type_checking(env, (gm_class, inst_resp_sel, setnew_sel));

                    let manager_from_shared: crate::objc::id =
                        msg_send_no_type_checking(env, (gm_class, shared_sel));

                    let shared_responds: bool = if manager_from_shared == nil {
                        false
                    } else {
                        msg![env; manager_from_shared respondsToSelector:setnew_sel]
                    };

                    log!(
                        "BTC GAMEMANAGER SETNEWSCENE TEST2: class=0x{:08x} scene={} classResponds={} instancesRespond={} shared=0x{:08x} sharedResponds={}",
                        gm_class_bits,
                        scene_id,
                        class_responds,
                        instances_respond,
                        manager_from_shared.to_bits(),
                        shared_responds
                    );

                    // BTC_FORCE_SEND_SETNEWSCENE_ANYWAY_TEST2
                    // Do not trust respondsToSelector: here. Force-send and let the guest runtime prove it.
                    if manager_from_shared != nil {
                        let _: () = msg_send_no_type_checking(env, (manager_from_shared, setnew_sel, scene_id));
                        log!(
                            "BTC GAMEMANAGER SETNEWSCENE TEST2: FORCE sent shared setNewScene:{} despite sharedResponds={}",
                            scene_id,
                            shared_responds
                        );
                    } else {
                        let _: () = msg_send_no_type_checking(env, (gm_class, setnew_sel, scene_id));
                        log!(
                            "BTC GAMEMANAGER SETNEWSCENE TEST2: FORCE sent class setNewScene:{} despite classResponds={}",
                            scene_id,
                            class_responds
                        );
                    }
                } else {
                    log!("BTC GAMEMANAGER SETNEWSCENE TEST2: no GameManager class remembered yet");
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }
        }
    }

    // BTC_DIRECT_ACTION_TEST
    // Test whether MainScreen's own button/menu actions are alive.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {

        // BTC_DIRECT_ACTION_TARGET_FROM_ENV
        // If ns_invocation.rs remembered the real BTC menu/action target,
        // call it directly on touch end. This bypasses broken rendered buttons.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
            if let (Ok(action_name), Ok(target_hex)) = (
                std::env::var("MEGAHLE_BTC_TAP_ACTION"),
                std::env::var("MEGAHLE_BTC_ACTION_TARGET"),
            ) {
                if let Ok(bits) = u32::from_str_radix(target_hex.trim_start_matches("0x"), 16) {
                    let target = crate::mem::MutPtr::from_bits(bits);
                    let sel = env.objc.register_host_selector(action_name.clone(), &mut env.mem);

                    log!(
                        "BTC DIRECT ACTION: calling {} on remembered target=0x{:08x}",
                        action_name,
                        bits
                    );

                    if action_name.ends_with(':') {
                        let _: () = msg_send_no_type_checking(env, (target, sel, nil));
                    } else {
                        let _: () = msg_send_no_type_checking(env, (target, sel));
                    }

                    return;
                } else {
                    log!("BTC DIRECT ACTION: bad MEGAHLE_BTC_ACTION_TARGET={}", target_hex);
                }
            }
        }

        if let Ok(action_name) = std::env::var("MEGAHLE_BTC_TAP_ACTION") {
            if let Some(target_bits) = std::env::var("MEGAHLE_BTC_MAINSCREEN")
                .ok()
                .and_then(|v| v.parse::<u32>().ok())
            {
                let target = crate::objc::id::from_bits(target_bits);
                let sel = env.objc.register_host_selector(action_name.clone(), &mut env.mem);

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let responds: bool = msg![env; target respondsToSelector:sel];
                log!(
                    "BTC DIRECT ACTION TEST: target=0x{:08x} action={} responds={}",
                    target_bits,
                    action_name,
                    responds
                );

                if responds {
                    if action_name.ends_with(':') {
                        let _: () = msg_send_no_type_checking(env, (target, sel, nil));
                    } else {
                        let _: () = msg_send_no_type_checking(env, (target, sel));
                    }
                    log!("BTC DIRECT ACTION TEST: sent {}", action_name);
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            } else {
                log!("BTC DIRECT ACTION TEST: no MainScreen remembered yet");
            }
        }
    }

    drain_minionjump_pending_callback(env, true);

    for (finger_id, touch) in ended_touches {
        env.framework_state
            .uikit
            .ui_touch
            .current_touches
            .remove(&finger_id);
        release(env, touch);
    }

    drain_minionjump_pending_callback(env, false);

    release(env, pool);
}
