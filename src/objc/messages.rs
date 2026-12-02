/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0.
 * If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//!
//! Handling of Objective-C messaging (`objc_msgSend` and friends).
//!
//! Resources:
//! - Apple's [Objective-C Runtime Programming Guide](https://developer.apple.com/library/archive/documentation/Cocoa/Conceptual/ObjCRuntimeGuide/Articles/ocrtHowMessagingWorks.html)
//!
//!
//! - [Apple's documentation of `objc_msgSend`](https://developer.apple.com/documentation/objectivec/1456712-objc_msgsend)
//! - Mike Ash's [objc_msgSend's New Prototype](https://www.mikeash.com/pyblog/objc_msgsends-new-prototype.html)
//!
//!
//! - Peter Steinberger's [Calling Super at Runtime in Swift](https://steipete.com/posts/calling-super-at-runtime/) explains `objc_msgSendSuper2`

use super::{id, nil, Class, ObjC, IMP, SEL};
use crate::abi::{CallFromHost, GuestRet};
use crate::mem::{ConstPtr, MutVoidPtr, SafeRead};
use crate::Environment;
use std::any::TypeId;

// BTC Sports: remembered PhysicEntity nodes for touch filtering.
// The broad KKInput latch made every button hit refresh, so only body nodes may use it.
static BTC_PHYSIC_ENTITY_0: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_1: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_2: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_3: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_4: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_5: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_6: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
static BTC_PHYSIC_ENTITY_7: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);


/// Implements Apple's lazy `+initialize` contract:
/// > The runtime sends `initialize` to each class in a program just before the
/// > class, or any class that inherits from it, is sent its first message from
/// > within the program. Superclasses receive this message before their
/// > subclasses.
///
/// See <https://developer.apple.com/documentation/objectivec/nsobject/1418639-initialize>.
///
/// `class_to_init` must be a (regular) class, not a metaclass. The class is
/// marked as initialized *before* `+initialize` is dispatched, so that any
/// messages sent to it from within `+initialize` itself do not cause infinite
/// recursion.
fn ensure_class_initialized(env: &mut Environment, class_to_init: Class) {
    if class_to_init == nil {
        return;
    }
    if env.objc.initialized_classes.contains(&class_to_init) {
        return;
    }

    // Initialize the superclass first ("Superclasses receive this message
    // before their subclasses").
    let superclass = {
        let Some(host_object) = env.objc.get_host_object(class_to_init) else {
            // Class has no host object – nothing to initialize. Mark it as
            // done so we don't waste cycles re-checking on every dispatch.
            env.objc.initialized_classes.insert(class_to_init);
            return;
        };
        if let Some(co) = host_object
            .as_any()
            .downcast_ref::<super::ClassHostObject>()
        {
            co.superclass
        } else {
            // FakeClass / UnimplementedClass – nothing to initialize.
            env.objc.initialized_classes.insert(class_to_init);
            return;
        }
    };
    ensure_class_initialized(env, superclass);

    // Re-check after recursion (the recursive call could not have
    // initialised this class, but be defensive).
    if !env.objc.initialized_classes.insert(class_to_init) {
        return;
    }

    // Decide whether to actually dispatch `+initialize`. We send it iff
    // any class in the metaclass chain implements `initialize`. Otherwise
    // there is nothing to call (the inherited NSObject default is a no-op
    // anyway) and dispatching would just emit a "does not respond" warning.
    let metaclass = ObjC::read_isa(class_to_init, &env.mem);
    let Some(sel_initialize) = env.objc.lookup_selector("initialize") else {
        return;
    };
    if !env.objc.class_has_method(metaclass, sel_initialize) {
        return;
    }

    // `+initialize` only takes (self, _cmd); however, the *outer* message
    // dispatch we're nested inside has its real arguments sitting in r0..r3
    // (and possibly on the stack). Dispatching `+initialize` will clobber
    // r0..r3, so snapshot them and restore afterwards. SP/LR are already
    // preserved by `call_from_host`. Stack arguments and VFP registers used
    // for FP arguments aren't touched by a 2-argument `+initialize` call.
    let saved_r0_r3 = [
        env.cpu.regs()[0],
        env.cpu.regs()[1],
        env.cpu.regs()[2],
        env.cpu.regs()[3],
    ];
    log_dbg!("Dispatching +[{:?} initialize]", class_to_init);
    let _: () = msg_send_no_type_checking(env, (class_to_init, sel_initialize));
    let regs = env.cpu.regs_mut();
    regs[0..4].copy_from_slice(&saved_r0_r3);
}

/// The core implementation of `objc_msgSend`, the main function of Objective-C.
///
/// Note that while only two parameters (usually receiver and selector) are
/// defined by the wrappers over this function, a call to an `objc_msgSend`
/// variant may have additional arguments to be forwarded (or rather, left
/// untouched) by `objc_msgSend` when it tail-calls the method implementation it
/// looks up.
/// This is invisible to the Rust type system; we're relying on
/// [crate::abi::CallFromGuest] here.
///
/// Similarly, the return value of `objc_msgSend` is whatever value is returned
/// by the method implementation.
/// We are relying on CallFromGuest not
/// overwriting it.
#[allow(non_snake_case)]
fn objc_msgSend_inner(
    env: &mut Environment,
    receiver: id,
    selector: SEL,
    super2: Option<Class>,
    tolerate_type_mismatch: bool,
) {
    log_dbg!(
        "Dispatching {} for {:?}",
        selector.as_str(&env.mem),
        receiver
    );

    // BTCFREE_FORCE_MAINSCREEN_TRACE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BreakTheCookieFree") {
        let free_sel_name = selector.as_str(&env.mem).to_string();
        let free_recv_class = if receiver == nil {
            "<nil>".to_string()
        } else {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };

        // BTCFREE_FORCE_LOADBG_ON_MAINSCREEN
        // Free reaches MainScreen::update/visit/draw, but black screen means the
        // scene has no visible children. Force MainScreen::loadBG once.
        if std::env::var("MEGAHLE_BTCFREE_FORCE_LOADBG").is_ok()
            && std::env::var("MEGAHLE_BTCFREE_LOADBG_DONE").is_err()
            && free_recv_class == "MainScreen"
            && free_sel_name == "update:"
        {
            std::env::set_var("MEGAHLE_BTCFREE_LOADBG_DONE", "1");

            let saved_free_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let load_bg_sel = env
                .objc
                .register_host_selector("loadBG".to_string(), &mut env.mem);

            let _: () = msg_send_no_type_checking(env, (receiver, load_bg_sel));

            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_free_r0_r3);

            log!(
                "BTCFREE FORCE LOADBG: called MainScreen loadBG on {:?}",
                receiver
            );
        }

        if std::env::var("MEGAHLE_BTCFREE_TRACE").is_ok() {
            if free_recv_class.contains("MainScreen")
                || free_recv_class.contains("GameLayer")
                || free_recv_class.contains("KKAppDelegate")
                || free_recv_class.contains("KKStartup")
                || free_recv_class.contains("CCDirector")
                || free_sel_name == "setFirstSceneClassName:"
                || free_sel_name == "tryToRunFirstScene"
                || free_sel_name == "runWithScene:"
                || free_sel_name == "replaceScene:"
                || free_sel_name == "loadBG"
                || free_sel_name == "getTapped:"
                || free_sel_name == "setNewScene:"
                || free_sel_name == "spriteWithFile:"
                || free_sel_name == "spriteWithSpriteFrameName:"
            {
                log!(
                    "BTCFREE TRACE: class={} receiver={:?} selector={} r2=0x{:08x} r3=0x{:08x}",
                    free_recv_class,
                    receiver,
                    free_sel_name,
                    env.cpu.regs()[2],
                    env.cpu.regs()[3]
                );
            }
        }

        // The app reaches render loop black. Force the first scene once if KKStartup does not.
        if std::env::var("MEGAHLE_BTCFREE_FORCE_MAINSCREEN_SCENE").is_ok()
            && std::env::var("MEGAHLE_BTCFREE_FORCED_MAINSCREEN_DONE").is_err()
            && free_recv_class.contains("CCDirector")
            && (free_sel_name == "drawScene" || free_sel_name == "mainLoop")
        {
            std::env::set_var("MEGAHLE_BTCFREE_FORCED_MAINSCREEN_DONE", "1");

            let scene_cls = env.objc.get_known_class("MainScreen", &mut env.mem);
            let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
            let run_sel = env.objc.register_host_selector("runWithScene:".to_string(), &mut env.mem);
            let replace_sel = env.objc.register_host_selector("replaceScene:".to_string(), &mut env.mem);

            let scene: id = msg_send_no_type_checking(env, (scene_cls, node_sel));

            if scene != nil {
                let _: () = msg_send_no_type_checking(env, (receiver, run_sel, scene));
                let _: () = msg_send_no_type_checking(env, (receiver, replace_sel, scene));
                log!(
                    "BTCFREE FORCE MAINSCREEN: CCDirector {:?} forced MainScreen node {:?} via runWithScene/replaceScene",
                    receiver,
                    scene
                );
            } else {
                log!("BTCFREE FORCE MAINSCREEN: MainScreen node returned nil");
            }
        }
    }



    // BTC_NIL_BACKGROUND_SPRITE_FILE_RESCUE
    // Break the Cookie Sports: GameLayer asks CCSprite spriteWithFile:nil
    // for the background. Replace only nil spriteWithFile argument with
    // a real background PNG before the existing spriteWithFile factory runs.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_RESCUE_NIL_BACKGROUND_SPRITE_FILE").is_ok()
        && selector.as_str(&env.mem) == "spriteWithFile:"
        && env.cpu.regs()[2] == 0
    {
        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let bg_file = std::env::var("MEGAHLE_BTC_RESCUE_BACKGROUND_FILE")
            .unwrap_or_else(|_| "iPad_BG_runningtrack.png".to_string());

        let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
        let string_sel = env
            .objc
            .register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);
        let cstr = env.mem.alloc_and_write_cstr(bg_file.as_bytes()).cast_const();
        let bg_ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

        log!(
            "BTC NIL BG SPRITE RESCUE: spriteWithFile:nil -> {} ns={:?}",
            bg_file,
            bg_ns
        );

        if bg_ns != nil {
            env.cpu.regs_mut()[2] = bg_ns.to_bits();
            std::env::set_var("MEGAHLE_BTC_RESCUE_PENDING_BG_SPRITE", "1");
        }
    }

    // BTC_BINARY_BACKGROUND_SPRITE_NIL_FIX
    // BTC: Sports sometimes asks +[CCSprite spriteWithFile:nil] for the
    // gameplay background after entering GameLayer. The real default background
    // is the box room until changed through the menu.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_BINARY_COMPAT_FIXES").is_ok()
        && selector.as_str(&env.mem) == "spriteWithFile:"
        && env.cpu.regs()[2] == 0
    {
        let bg = std::env::var("MEGAHLE_BTC_GM_BACKGROUND_FILE")
            .unwrap_or_else(|_| "iPad_BG_box.png".to_string());

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let bg_ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, bg.clone());

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

        if bg_ns != nil {
            env.cpu.regs_mut()[2] = bg_ns.to_bits();
            std::env::set_var("MEGAHLE_BTC_PENDING_BINARY_BG_SPRITE", "1");
            log!("BTC BINARY BG FIX: spriteWithFile:nil -> {} ({:?})", bg, bg_ns);
        }
    }

    // BTC_SPRITEWITHFILE_FACTORY_FIX
    // Break the Cookie Sports: +[CCSprite spriteWithFile:] returns nil on this path.
    // Do alloc/initWithFile manually and return the real sprite to the caller.
    if std::env::var("MEGAHLE_BTC_ENABLE_SPRITEWITHFILE_RESCUE").is_ok()
            && env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && selector.as_str(&env.mem) == "spriteWithFile:"
    {
        let filename = crate::objc::id::from_bits(env.cpu.regs()[2]);

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let alloc_sel = env
            .objc
            .register_host_selector("alloc".to_string(), &mut env.mem);
        let init_sel = env
            .objc
            .register_host_selector("initWithFile:".to_string(), &mut env.mem);

        let _: () = msg_send_no_type_checking(env, (receiver, alloc_sel));
        let sprite = crate::objc::id::from_bits(env.cpu.regs()[0]);

        let _: () = msg_send_no_type_checking(env, (sprite, init_sel, filename));
        let result = env.cpu.regs()[0];

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
        env.cpu.regs_mut()[0] = result;
        env.cpu.regs_mut()[1] = 0;

        log!(
            "BTC SPRITEWITHFILE FIX: receiver={:?} filename={:?} -> 0x{:08x}",
            receiver,
            filename,
            result
        );

// BTC_SPRITEWITHFILE_FORCE_R0_RETURN
// The helper made a valid CCSprite, but the guest still saw nil.
// Force objc_msgSend's return register to the sprite object.
env.cpu.regs_mut()[0] = sprite.to_bits();
log!("BTC SPRITEWITHFILE FIX: forced return r0=0x{:08x}", sprite.to_bits());

// BTC_SPRITEWITHFILE_EARLY_RETURN_AFTER_R0
// Do not continue into normal objc dispatch, because that overwrites r0 back to nil.
return;

        return;
    }

    // BTC_FORCE_LAST_SPRITE_CHILD
    // Break the Cookie Sports: CCSprite initWithFile: creates a valid sprite,
    // but +spriteWithFile: appears to return nil, so MainScreen addChild: gets nil.
    // Temporarily force the last created CCSprite into MainScreen's nil child arg.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        let btc_sel_name = selector.as_str(&env.mem).to_string();


        // BTC_DRAG_REALFIX_NO_REFRESH_SPAM
        // Refresh is only health reset. It must never be used as drag/material compatibility.
        if btc_sel_name == "update:" {
            std::env::remove_var("MEGAHLE_BTC_PENDING_REAL_REFRESH_TAP_DELAY");
        }


    // BTC_CREATE_MATERIAL_ON_GAMEPLAY_TOUCH_BEGAN_PASS_THROUGH
    // Create the selected material during the real gameplay touch begin, then let the original
    // GameLayer touch handler continue so dragging/collision/damage logic can attach normally.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && false /* disabled: touch-began weapon create lockup */ && std::env::var("MEGAHLE_BTC_CREATE_MATERIAL_ON_TOUCH_BEGAN_PASS_THROUGH").is_ok()
    {
        let is_game_touch_begin =
            btc_sel_name == "ccTouchesBegan:withEvent:"
            || btc_sel_name == "touchesBegan:withEvent:"
            || btc_sel_name == "ccTouchBegan:withEvent:"
            || btc_sel_name == "touchBegan:withEvent:";

        if is_game_touch_begin {
            let live_gl = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER_BITS")
                .ok()
                .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok());

            if live_gl == Some(receiver.to_bits()) {
                if let Ok(id_s) = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID") {
                    if let Ok(material_id) = id_s.parse::<i32>() {
                        let already = std::env::var("MEGAHLE_BTC_TOUCH_BEGAN_CREATE_GUARD").ok();
                        if already.as_deref() != Some("1") {
                            std::env::set_var("MEGAHLE_BTC_TOUCH_BEGAN_CREATE_GUARD", "1");

                            let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                            let spawn_x: f32 = std::env::var("MEGAHLE_BTC_TOUCH_CREATE_X")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(240.0);
                            let spawn_y: f32 = std::env::var("MEGAHLE_BTC_TOUCH_CREATE_Y")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(160.0);

                            let spawn_point = crate::frameworks::core_graphics::CGPoint { x: spawn_x, y: spawn_y };
                            let _: () = msg_send_no_type_checking(env, (receiver, create_sel, spawn_point));

                            log!(
                                "BTC TOUCH BEGAN CREATE PASS THROUGH: selector={} id={} point=({}, {}) GameLayer={:?}",
                                btc_sel_name,
                                material_id,
                                spawn_x,
                                spawn_y,
                                receiver
                            );

                            std::env::remove_var("MEGAHLE_BTC_TOUCH_BEGAN_CREATE_GUARD");
                        }
                    }
                }
            }
        }
    }

    // BTC_RESTORE_FORCED_CLOSED_GAMEMENU_ON_OPEN
    // If we forced GameMenuMain offscreen to close it, put it back before reopening.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if (btc_sel_name == "menuButtonTapped:" || btc_sel_name == "openMenu")
            && std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED").is_ok()
        {
            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
            let open_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_OPEN_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
            let open_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_OPEN_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
            let open_pos = crate::frameworks::core_graphics::CGPoint { x: open_x, y: open_y };

            let _: () = msg_send_no_type_checking(env, (receiver, set_pos_sel, open_pos));

            std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED");
            std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");

            log!("BTC RESTORE GAMEMENU BEFORE OPEN: menu={:?} pos=({}, {}) selector={}", receiver, open_x, open_y, btc_sel_name);
        }
    }

    // BTC_REAL_GAMEMENU_BUTTON_TOGGLE_CLOSE
    // Second tap on the real GameMenuMain menu button should close, not reopen/stick.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if btc_sel_name == "openMenu" {
            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", receiver.to_bits()));
            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN", "1");
            log!("BTC REAL GAMEMENU OPEN STATE: menu={:?}", receiver);
        }

        if btc_sel_name == "closeMenu" {
            if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                if format!("{:08x}", receiver.to_bits()) == menu_s {
                    std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");
                    log!("BTC REAL GAMEMENU CLOSE STATE: menu={:?}", receiver);
                }
            }
        }

        if btc_sel_name == "menuButtonTapped:"
            && std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN").is_ok()
            && std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED").is_err()
        {
            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", receiver.to_bits()));
                                    // BTC disabled: removed dangling closeMenu/close_sel material-select call.

            std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");
            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
            std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
            std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "1");

            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
            let closed_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(480.0);
            let closed_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
            let closed_pos = crate::frameworks::core_graphics::CGPoint { x: closed_x, y: closed_y };
            let _: () = msg_send_no_type_checking(env, (receiver, set_pos_sel, closed_pos));

            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED", "1");
            log!("BTC REAL GAMEMENU BUTTON FORCE POSITION CLOSE: menu={:?} pos=({}, {})", receiver, closed_x, closed_y);
            log!("BTC REAL GAMEMENU BUTTON TOGGLE CLOSE: menu={:?}", receiver);
            return;
        }
    }

    // BTC_REMEMBER_REAL_GAMEMENU_RECEIVER
    // GameMenuMain owns menuButtonTapped:/openMenu/closeMenu. Remember that receiver.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        if btc_sel_name == "menuButtonTapped:" || btc_sel_name == "openMenu" {
            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", receiver.to_bits()));
            log!("BTC REMEMBER REAL GAMEMENU: selector={} receiver={:?}", btc_sel_name, receiver);
        }
    }

    
    // BTC_REAL_COCOS_TOUCH_DISPATCH_FOR_WEAPONS
    // Stop faking weapon creation. Once a material is selected, route gameplay
    // touches through Cocos2D's original CCTouchDispatcher so GameLayer/KKInput
    // can create, track, and damage naturally.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_REAL_COCOS_TOUCH_DISPATCH").is_ok()
    {
        let btc_real_dispatch_recv_class = {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };

        let is_eagl_touch =
            btc_real_dispatch_recv_class == "EAGLView"
            && (
                btc_sel_name == "touchesBegan:withEvent:"
                || btc_sel_name == "touchesMoved:withEvent:"
                || btc_sel_name == "touchesEnded:withEvent:"
                || btc_sel_name == "touchesCancelled:withEvent:"
            );

        let selected_material = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID")
            .ok()
            .and_then(|v| v.parse::<i32>().ok())
            .unwrap_or(-1);

        let selected_item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .or_else(|| {
                std::env::var("MEGAHLE_BTC_LAST_MATERIAL_ITEM")
                    .ok()
                    .filter(|v| !v.trim().is_empty())
            })
            .unwrap_or_default();

        let selected_material_valid = selected_material >= 0 && !selected_item.trim().is_empty();

        let menu_or_submenu_active =
            std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
            || std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS").is_ok()
            || std::env::var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY").is_ok();

        if is_eagl_touch && selected_material_valid && !menu_or_submenu_active {
            // IMPORTANT: these EAGLView touch args must survive.
            // sharedDispatcher / CCTouchDispatcher msg_send clobbers r0..r3.
            // If we do not restore them, the later KKInputTouch bridge receives
            // touches=(null) and event=CCTouchDispatcher, making weapons static/dead.
            let saved_touch_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let touches = env.cpu.regs()[2];
            let event = env.cpu.regs()[3];

            let disp_cls = env.objc.get_known_class("CCTouchDispatcher", &mut env.mem);
            let shared_sel = env.objc.register_host_selector("sharedDispatcher".to_string(), &mut env.mem);
            let dispatch_sel = env.objc.register_host_selector(btc_sel_name.to_string(), &mut env.mem);

            let dispatcher: crate::objc::id =
                msg_send_no_type_checking(env, (disp_cls, shared_sel));

            // Restore after sharedDispatcher before doing anything else.
            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_touch_r0_r3);

            if dispatcher != nil {
                let _: () = msg_send_no_type_checking(env, (dispatcher, dispatch_sel, touches, event));

                // Restore again after the dispatch call so the later KKInputTouch bridge
                // sees the original EAGLView touches/event.
                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_touch_r0_r3);

                log!(
                    "BTC REAL COCOS TOUCH DISPATCH: EAGLView {} -> CCTouchDispatcher {:?} selected_material={} touches=0x{:08x} event=0x{:08x}; restored touch regs",
                    btc_sel_name,
                    dispatcher,
                    selected_material,
                    touches,
                    event
                );
                // Do not return here. Let the later EAGLView -> KKInputTouch path run.
            } else {
                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_touch_r0_r3);
                log!("BTC REAL COCOS TOUCH DISPATCH: sharedDispatcher returned nil for {}", btc_sel_name);
            }
        }
    }

// BTC_GLOBAL_MATERIAL_PERMISSION_PROBE

    // BTC_QUEUE_CREATE_SELECTED_MATERIAL_FROM_NEXT_TOUCH
    // Real-ish material spawn: selecting a material only selects it.
    // The next gameplay touch queues createMaterial at the saved touch coordinate,
    // then a later GameLayer non-touch message applies it outside the UIKit touch callback.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
    {
        let btc_touch_hook_recv_class = {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };
        if btc_touch_hook_recv_class == "EAGLView" && btc_sel_name == "touchesBegan:withEvent:" {
            let selected = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(-1);

            let selected_item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM")
                .unwrap_or_default();

            let submenu_active =
                std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
                || std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS").is_ok()
                || std::env::var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY").is_ok();

            if selected >= 0 && !selected_item.trim().is_empty() && !submenu_active {
                let raw_x = std::env::var("MEGAHLE_BTC_LAST_TOUCH_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(240.0);
                let raw_y = std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(160.0);

                let game_h: f32 = std::env::var("MEGAHLE_BTC_GAME_TOUCH_HEIGHT")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(320.0);
                let game_w: f32 = std::env::var("MEGAHLE_BTC_GAME_TOUCH_WIDTH")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(480.0);

                let mut x = if std::env::var("MEGAHLE_BTC_TOUCH_NO_SWAP_XY").is_ok() {
                    raw_x
                } else {
                    raw_y
                };
                let mut y = if std::env::var("MEGAHLE_BTC_TOUCH_NO_SWAP_XY").is_ok() {
                    raw_y
                } else {
                    raw_x
                };

                if std::env::var("MEGAHLE_BTC_TOUCH_INVERT_Y").is_ok() {
                    y = game_h - y;
                }

                if x < 0.0 { x = 0.0; }
                if y < 0.0 { y = 0.0; }
                if x > game_w { x = game_w; }
                if y > game_h { y = game_h; }

                std::env::set_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_X", x.to_string());
                std::env::set_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_Y", y.to_string());
                std::env::set_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY", "3");

                log!(
                    "BTC QUEUE MATERIAL CREATE FROM TOUCH: id={} point=({}, {})",
                    selected,
                    x,
                    y
                );

                // BTC_LOW_TOUCH_DIRECT_MATERIAL_SPAWN_HARD_FIX
                // Spawn selected BTC weapon from the real low-level touch-ended route.
                // This bypasses the old gameplay-touch shim that was not firing.
                if std::env::var("MEGAHLE_BTC_CREATE_SELECTED_ON_GAMEPLAY_TOUCH_HLE").is_ok()
                    && std::env::var("MEGAHLE_BTC_LOW_TOUCH_MATERIAL_SPAWN_GUARD").is_err()
                    && (
                        btc_sel_name.contains("touchesEnded")
                        || btc_sel_name.contains("touchEnded")
                        || btc_sel_name.contains("ccTouchEnded")
                        || btc_sel_name.contains("ccTouchesEnded")
                    )
                {
                    let selected_opt = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID")
                        .ok()
                        .and_then(|v| v.trim().parse::<i32>().ok());

                    if let Some(selected) = selected_opt {
                        if selected >= 0 {
                            std::env::set_var("MEGAHLE_BTC_LOW_TOUCH_MATERIAL_SPAWN_GUARD", "1");

                            let mut gl_bits_opt: Option<u32> = None;
                            for name in [
                                "MEGAHLE_BTC_LIVE_GAMELAYER_BITS",
                                "MEGAHLE_BTC_SELECTED_MATERIAL_GAMELAYER_BITS",
                                "MEGAHLE_BTC_LAST_GAMELAYER_BITS",
                                "MEGAHLE_BTC_GAMELAYER_BITS",
                            ] {
                                if gl_bits_opt.is_none() {
                                    if let Ok(v) = std::env::var(name) {
                                        let t = v.trim().trim_start_matches("0x");
                                        gl_bits_opt = u32::from_str_radix(t, 16).ok()
                                            .or_else(|| v.trim().parse::<u32>().ok());
                                    }
                                }
                            }

                            if let Some(gl_bits) = gl_bits_opt {
                                let gl = crate::objc::id::from_bits(gl_bits);

                                let x = std::env::var("MEGAHLE_BTC_TOUCH_CREATE_X")
                                    .ok()
                                    .and_then(|v| v.parse::<f64>().ok())
                                    .unwrap_or(240.0);
                                let y = std::env::var("MEGAHLE_BTC_TOUCH_CREATE_Y")
                                    .ok()
                                    .and_then(|v| v.parse::<f64>().ok())
                                    .unwrap_or(160.0);

                                let xf: f32 = x as f32;
                                let yf: f32 = y as f32;

                                let saved_regs = [
                                    env.cpu.regs()[0],
                                    env.cpu.regs()[1],
                                    env.cpu.regs()[2],
                                    env.cpu.regs()[3],
                                ];

                                let set_sel = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                                let display_sel = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                                let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                                // Known BTC GameLayer selectedMaterialType ivar offset used by the existing BTC patches.
                                env.mem.write((gl + 356u32).cast(), selected);
                                let _: () = msg_send_no_type_checking(env, (gl, set_sel, selected));
                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_regs);

                                env.mem.write((gl + 356u32).cast(), selected);
                                let _: () = msg_send_no_type_checking(env, (gl, display_sel));
                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_regs);

                                env.mem.write((gl + 356u32).cast(), selected);

                                log!(
                                    "BTC LOW TOUCH DIRECT MATERIAL SPAWN PRECALL: selector={} class={} id={} item={} point=({},{}) bits=({:#010x},{:#010x}) GameLayer={:?}",
                                    btc_sel_name,
                                    "<unknown>",
                                    selected,
                                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                                    x,
                                    y,
                                    xf.to_bits(),
                                    yf.to_bits(),
                                    gl
                                );

                                let _: () = msg_send_no_type_checking(env, (gl, create_sel, xf.to_bits(), yf.to_bits()));
                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_regs);

                                log!(
                                    "BTC LOW TOUCH DIRECT MATERIAL SPAWN RETURNED: id={} item={} GameLayer={:?}",
                                    selected,
                                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                                    gl
                                );
                            } else {
                                log!(
                                    "BTC LOW TOUCH DIRECT MATERIAL SPAWN SKIP: no GameLayer bits selector={} class={} selected={} item={}",
                                    btc_sel_name,
                                    "<unknown>",
                                    selected,
                                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default()
                                );
                            }

                            std::env::remove_var("MEGAHLE_BTC_LOW_TOUCH_MATERIAL_SPAWN_GUARD");
                        }
                    }
                }

                // BTC_DIRECT_MATERIAL_CREATE_FROM_GAMEPLAY_TOUCH
                // Spawn immediately on the gameplay tap, not later from draw/update.
                // This keeps selected material id 0 valid and avoids draw-time half-spawns.
                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY");
                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_X");
                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_Y");

                if selected >= 0 && std::env::var("MEGAHLE_BTC_DIRECT_TOUCH_CREATE_GUARD").is_err() {
                    std::env::set_var("MEGAHLE_BTC_DIRECT_TOUCH_CREATE_GUARD", "1");

                    let gl_opt = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER_BITS")
                        .ok()
                        .and_then(|s| {
                            u32::from_str_radix(s.trim().trim_start_matches("0x"), 16)
                                .or_else(|_| s.trim().parse::<u32>())
                                .ok()
                        })
                        .map(crate::objc::id::from_bits);

                    if let Some(gl) = gl_opt {
                        let saved_direct_r0_r3 = [
                            env.cpu.regs()[0],
                            env.cpu.regs()[1],
                            env.cpu.regs()[2],
                            env.cpu.regs()[3],
                        ];

                        let set_sel = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                        let display_sel = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                        let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                        // Current known GameLayer selectedMaterialType ivar offset from existing BTC patches.
                        env.mem.write((gl + 356u32).cast(), selected);
                        let _: () = msg_send_no_type_checking(env, (gl, set_sel, selected));
                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_direct_r0_r3);

                        env.mem.write((gl + 356u32).cast(), selected);
                        let _: () = msg_send_no_type_checking(env, (gl, display_sel));
                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_direct_r0_r3);

                        env.mem.write((gl + 356u32).cast(), selected);
                        let xf: f32 = x as f32;
                        let yf: f32 = y as f32;

                        log!(
                            "BTC DIRECT MATERIAL CREATE FROM GAMEPLAY TOUCH PRECALL: id={} item={} point=({}, {}) bits=({:#010x},{:#010x}) GameLayer={:?}",
                            selected,
                            std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                            x,
                            y,
                            xf.to_bits(),
                            yf.to_bits(),
                            gl
                        );

                        let _: () = msg_send_no_type_checking(env, (gl, create_sel, xf.to_bits(), yf.to_bits()));
                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_direct_r0_r3);

                        log!(
                            "BTC DIRECT MATERIAL CREATE FROM GAMEPLAY TOUCH RETURNED: id={} item={} point=({}, {}) GameLayer={:?}",
                            selected,
                            std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                            x,
                            y,
                            gl
                        );
                    } else {
                        log!("BTC DIRECT MATERIAL CREATE SKIP: no live GameLayer for id={} point=({}, {})", selected, x, y);
                    }

                    std::env::remove_var("MEGAHLE_BTC_DIRECT_TOUCH_CREATE_GUARD");
                }
            }
        }

        let btc_touch_create_frame_selector = false;

        if btc_touch_hook_recv_class == "GameLayer"
            && btc_touch_create_frame_selector
            && btc_sel_name != "createMaterial:"
            && std::env::var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY").is_ok()
            && std::env::var("MEGAHLE_BTC_TOUCH_CREATE_APPLY_GUARD").is_err()
        {
            let delay = std::env::var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(0);

            if delay > 0 {
                std::env::set_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY", (delay - 1).to_string());
            } else {
                let x = std::env::var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(240.0);
                let y = std::env::var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(160.0);

                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_DELAY");
                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_X");
                std::env::remove_var("MEGAHLE_BTC_PENDING_TOUCH_CREATE_Y");

                std::env::set_var("MEGAHLE_BTC_TOUCH_CREATE_APPLY_GUARD", "1");

                let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);
                let point = crate::frameworks::core_graphics::CGPoint { x, y };
                let _: () = msg_send_no_type_checking(env, (receiver, create_sel, point));

                std::env::remove_var("MEGAHLE_BTC_TOUCH_CREATE_APPLY_GUARD");

                log!(
                    "BTC APPLY QUEUED MATERIAL CREATE FROM TOUCH: id={} item={} point=({}, {}) GameLayer={:?} during={}",
                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default(),
                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                    x,
                    y,
                    receiver,
                    btc_sel_name
                );
            }
        }
    }


    // BTC_APPLY_PENDING_CREATE_MATERIAL_DELAY
    // Consumes MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY queued by touch-end/after-select paths.
    // The old code queued this variable but never applied it, so some gameplay taps did nothing.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY").is_ok()
        && std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_APPLY_GUARD").is_err()
    {
        let btc_pending_create_recv_class = if receiver == nil {
            "<nil>".to_string()
        } else {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };

        let is_frame_selector =
            btc_sel_name == "update:"
            || btc_sel_name == "draw"
            || btc_sel_name == "visit"
            || btc_sel_name == "onEnter"
            || btc_sel_name == "onEnterTransitionDidFinish";

        if btc_pending_create_recv_class == "GameLayer" && is_frame_selector && btc_sel_name != "createMaterial:" {
            let delay = std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(0);

            if delay > 0 {
                std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY", (delay - 1).to_string());
            } else {
                let x = std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(240.0);
                let y = std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(160.0);

                std::env::remove_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY");
                std::env::remove_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_X");
                std::env::remove_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_Y");

                let selected_raw = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default();
                let item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM")
                    .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_MATERIAL_ITEM"))
                    .unwrap_or_default();

                if let Ok(material_id) = selected_raw.parse::<i32>() {
                    if material_id >= 0 && !item.trim().is_empty() {
                        std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_APPLY_GUARD", "1");

                        env.mem.write((receiver + 356u32).cast(), material_id);

                        let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);
                        let point = crate::frameworks::core_graphics::CGPoint { x, y };
                        let _: () = msg_send_no_type_checking(env, (receiver, create_sel, point));

                        std::env::remove_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_APPLY_GUARD");

                        log!(
                            "BTC APPLY PENDING CREATE MATERIAL: id={} item={} point=({}, {}) GameLayer={:?} during={}",
                            material_id,
                            item,
                            x,
                            y,
                            receiver,
                            btc_sel_name
                        );
                    } else {
                        log!(
                            "BTC APPLY PENDING CREATE MATERIAL SKIP: invalid selected_id={} item={}",
                            selected_raw,
                            item
                        );
                    }
                } else {
                    log!(
                        "BTC APPLY PENDING CREATE MATERIAL SKIP: bad selected_id={} item={}",
                        selected_raw,
                        item
                    );
                }
            }
        }
    }

    // Global probe: catches nested msg_send_no_type_checking calls too.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_MATERIAL_ALLOWED_OWNED").is_ok()
    {
        if btc_sel_name == "createMaterial:" {
            let x = f32::from_bits(env.cpu.regs()[2]);
            let y = f32::from_bits(env.cpu.regs()[3]);

            let selected_raw = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default();
            let selected_ok = selected_raw.parse::<i32>().map(|v| v >= 0).unwrap_or(false);
            let item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default();
            let item_ok = !item.trim().is_empty();
            let apply_guard = std::env::var("MEGAHLE_BTC_TOUCH_CREATE_APPLY_GUARD").ok().as_deref() == Some("1");
            let bogus_zero_point = x.abs() < 0.001 && y.abs() < 0.001;

            if !apply_guard && (!selected_ok || !item_ok) {
                log!(
                    "BTC CREATE MATERIAL BLOCK: no selected weapon selected_id={} item={} point=({}, {}) receiver={:?}",
                    selected_raw,
                    item,
                    x,
                    y,
                    receiver
                );
                return;
            }

            if !apply_guard && bogus_zero_point {
                let fix_x = std::env::var("MEGAHLE_BTC_DRAG_X")
                    .or_else(|_| std::env::var("MEGAHLE_BTC_KK_TOUCH_X"))
                    .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"))
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(240.0);
                let fix_y = std::env::var("MEGAHLE_BTC_DRAG_Y")
                    .or_else(|_| std::env::var("MEGAHLE_BTC_KK_TOUCH_Y"))
                    .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"))
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(160.0);

                env.cpu.regs_mut()[2] = fix_x.to_bits();
                env.cpu.regs_mut()[3] = fix_y.to_bits();

                log!(
                    "BTC CREATE MATERIAL FIX ZERO POINT: selected_id={} item={} 0,0 -> ({}, {}) receiver={:?}",
                    selected_raw,
                    item,
                    fix_x,
                    fix_y,
                    receiver
                );
            }

            if let Ok(sel_material_id) = selected_raw.parse::<i32>() {
                if sel_material_id >= 0 && item_ok && receiver != nil && receiver.to_bits() >= 0x10000000 {
                    env.mem.write((receiver + 356u32).cast(), sel_material_id);
                    log!(
                        "BTC CREATE MATERIAL FORCE SELECTED IVAR: id={} item={} GameLayer={:?}",
                        sel_material_id,
                        item,
                        receiver
                    );
                }
            }

            log!(
                "BTC CREATE MATERIAL ENTER GLOBAL: selected_id={} item={} point=({}, {}) receiver={:?}",
                selected_raw,
                item,
                f32::from_bits(env.cpu.regs()[2]),
                f32::from_bits(env.cpu.regs()[3]),
                receiver
            );
        }

        if btc_sel_name == "isMaterialAllowed:"
            || btc_sel_name == "isMaterialOwned:"
        {
            let asked_id = env.cpu.regs()[2] as i32;

            if std::env::var("MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS").is_ok() {
                env.cpu.regs_mut()[0] = 1;
                log!(
                    "BTC REAL LEAF MATERIAL PERMIT FORCE: {} id={} -> true during {}",
                    btc_sel_name,
                    asked_id,
                    std::env::var("MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS").unwrap_or_default()
                );
                return;
            }
            let selected = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID")
                .ok()
                .and_then(|v| v.parse::<i32>().ok());

            if selected == Some(asked_id) {
                env.cpu.regs_mut()[0] = 1;
                log!("BTC MATERIAL PERMIT FORCE GLOBAL: {} id={} -> true", btc_sel_name, asked_id);
                return;
            } else {
                log!("BTC MATERIAL PERMIT CHECK GLOBAL: {} asked={} selected={:?}", btc_sel_name, asked_id, selected);
            }
        }

        if btc_sel_name == "isMaterialExists:" {
            let asked_id = env.cpu.regs()[2] as i32;

            if std::env::var("MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS").is_ok() {
                env.cpu.regs_mut()[0] = 0;
                log!(
                    "BTC REAL LEAF MATERIAL EXISTS FORCE: id={} -> false during {}",
                    asked_id,
                    std::env::var("MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS").unwrap_or_default()
                );
                return;
            }
            let selected = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID")
                .ok()
                .and_then(|v| v.parse::<i32>().ok());

            if selected == Some(asked_id) {
                env.cpu.regs_mut()[0] = 0;
                log!("BTC MATERIAL EXISTS FORCE GLOBAL: id={} -> false", asked_id);
                return;
            } else {
                log!("BTC MATERIAL EXISTS CHECK GLOBAL: id={} selected={:?}", asked_id, selected);
            }
        }
    }

        let btc_recv_class = if receiver == nil {
            "<nil>".to_string()
        } else {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };

        // BTC_HARD_BLOCK_REFRESH_COMPAT
        // Refresh in Break the Cookie only resets/restores health. It is not a weapon spawn
        // or drag compatibility path. When this flag is enabled, no HLE compatibility route
        // is allowed to call/forward refresh/reset selectors.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_HARD_BLOCK_REFRESH_COMPAT").is_ok()
        {
            if btc_sel_name == "refreshButtonTapped"
                || btc_sel_name == "refreshButtonTapped:"
                || btc_sel_name == "refreshRagdoll"
                || btc_sel_name == "refreshRagdoll:"
                || btc_sel_name == "activateRefreshButton"
                || btc_sel_name == "activateRefreshButton:"
            {
                log!("BTC HARD BLOCK REFRESH COMPAT: swallowed {} on class={} receiver={:?}", btc_sel_name, btc_recv_class, receiver);
                env.cpu.regs_mut()[0] = 0;
                return;
            }
        }

        // BTC_DRAG_STAND_THROW_GUARD
        // While the cursor drag path owns the cookie, never let the game instantly stand
        // him back up. After release, keep a short thrown window so momentum/fall can show.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_DRAG_STAND_THROW_GUARD").is_ok()
            && btc_recv_class == "GameLayer"
        {
            let drag_active = std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok();
            let throw_frames = std::env::var("MEGAHLE_BTC_THROW_FRAMES")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(0);

            if btc_sel_name == "update:" && throw_frames > 0 {
                std::env::set_var("MEGAHLE_BTC_THROW_FRAMES", (throw_frames - 1).to_string());
            }

            if btc_sel_name == "isRagdollDragged" && (drag_active || throw_frames > 0) {
                env.cpu.regs_mut()[0] = 1;
                log!("BTC DRAG STAND GUARD: isRagdollDragged -> YES drag={} throw_frames={}", drag_active, throw_frames);
                return;
            }

            if btc_sel_name == "isMouseJointActive" && drag_active {
                env.cpu.regs_mut()[0] = 1;
                log!("BTC DRAG STAND GUARD: isMouseJointActive -> YES via cursor drag");
                return;
            }

            if btc_sel_name == "makeRagdollStand" && (drag_active || throw_frames > 0) {
                env.cpu.regs_mut()[0] = 0;
                log!("BTC DRAG STAND GUARD: skipped makeRagdollStand drag={} throw_frames={}", drag_active, throw_frames);
                return;
            }
        }


        // BTC_FORCE_NIL_INPUT_HITTEST
        // Sports sometimes asks nil input helpers whether a touch exists / is on a node.
        // nil would return NO, so GameLayer mouseDrag falls back into makeRagdollStand.
        // Test-only: make those input helper answers positive during gameplay.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_FORCE_NIL_INPUT_HITTEST").is_ok()
            && receiver == nil
        {
            if btc_sel_name == "touchesAvailable"
                || btc_sel_name == "anyTouchBeganThisFrame"
                || btc_sel_name == "anyTouchEndedThisFrame"
                || btc_sel_name == "isAnyTouchOnNode:touchPhase:"
            {
                env.cpu.regs_mut()[0] = 1;
                log!(
                    "BTC FORCE NIL INPUT HITTEST: selector={} -> YES r2=0x{:08x} r3=0x{:08x}",
                    btc_sel_name,
                    env.cpu.regs()[2],
                    env.cpu.regs()[3]
                );
                return;
            }
        }

        // BTC_DAMAGE_VISUAL_RAGDOLL_ONLY
        // Do NOT force dragging. Only let the ragdoll stay loose after a real collision impulse.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_DAMAGE_VISUAL_RAGDOLL_ONLY").is_ok()
        {
            if btc_recv_class == "PhysicEntity" && btc_sel_name == "setCollisionImpulse:" {
                let impulse = f32::from_bits(env.cpu.regs()[2]);

                if impulse >= 4.0 {
                    std::env::set_var("MEGAHLE_BTC_DAMAGE_VISUAL_FRAMES", "45");
                    log!(
                        "BTC DAMAGE VISUAL RAGDOLL: collision impulse={} -> loose visual frames",
                        impulse
                    );
                }
            }

            if btc_recv_class == "GameLayer" && btc_sel_name == "update:" {
                let frames = std::env::var("MEGAHLE_BTC_DAMAGE_VISUAL_FRAMES")
                    .ok()
                    .and_then(|v| v.parse::<i32>().ok())
                    .unwrap_or(0);

                if frames > 0 {
                    std::env::set_var("MEGAHLE_BTC_DAMAGE_VISUAL_FRAMES", format!("{}", frames - 1));
                }
            }

            if btc_recv_class == "GameLayer" && btc_sel_name == "makeRagdollStand" {
                let frames = std::env::var("MEGAHLE_BTC_DAMAGE_VISUAL_FRAMES")
                    .ok()
                    .and_then(|v| v.parse::<i32>().ok())
                    .unwrap_or(0);

                if frames > 0 {
                    env.cpu.regs_mut()[0] = 0;
                    log!(
                        "BTC DAMAGE VISUAL RAGDOLL: skipped makeRagdollStand after damage frames={}",
                        frames
                    );
                    return;
                }
            }
        }

        // BTC_IS_RAGDOLL_DRAGGED_MOUSEJOINT_FIX
        // isRagdollDragged returns NO if the mouse joint body check fails.
        // Safer fix: only override it when the game's own isMouseJointActive says YES.

        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_IS_RAGDOLL_DRAGGED_MOUSEJOINT_FIX").is_ok()
            && btc_recv_class == "GameLayer"
            && btc_sel_name.as_str() == "isRagdollDragged"
        {
            let active_sel = env.objc.register_host_selector("isMouseJointActive".to_string(), &mut env.mem);
            let active: u32 = msg_send_no_type_checking(env, (receiver, active_sel));

            log!(
                "BTC IS_RAGDOLL_MOUSEJOINT FIX: isMouseJointActive returned {}",
                active
            );

            if active != 0 {
                env.cpu.regs_mut()[0] = 1;
                log!("BTC IS_RAGDOLL_MOUSEJOINT FIX: isRagdollDragged -> YES via active mouseJoint");
                return;
            }
        }

        // BTC_GETBODY_TOUCH_POINT_FIX
        // mouseDrag is reaching getBodyAtPosition:, but the CGPoint arg is 0,0.
        // Feed the latest latched UIKit/Cocos touch point into the body picker.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_GETBODY_TOUCH_POINT_FIX").is_ok()
            && btc_recv_class == "GameLayer"
            && btc_sel_name.as_str() == "getBodyAtPosition:"
        {
            let old_x_bits = env.cpu.regs()[2];
            let old_y_bits = env.cpu.regs()[3];

            let x: f32 = std::env::var("MEGAHLE_BTC_DRAG_X")
                .or_else(|_| std::env::var("MEGAHLE_BTC_KK_TOUCH_X"))
                .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"))
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(240.0);

            let y: f32 = std::env::var("MEGAHLE_BTC_DRAG_Y")
                .or_else(|_| std::env::var("MEGAHLE_BTC_KK_TOUCH_Y"))
                .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"))
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(160.0);

            if old_x_bits == 0 && old_y_bits == 0 {
                env.cpu.regs_mut()[2] = x.to_bits();
                env.cpu.regs_mut()[3] = y.to_bits();

                log!(
                    "BTC GETBODY TOUCH POINT FIX: getBodyAtPosition 0,0 -> {},{} bits=0x{:08x},0x{:08x}",
                    x,
                    y,
                    x.to_bits(),
                    y.to_bits()
                );
            } else {
                let old_x = f32::from_bits(old_x_bits);
                let old_y = f32::from_bits(old_y_bits);
                log!(
                    "BTC GETBODY TOUCH POINT FIX: getBodyAtPosition already had {},{} bits=0x{:08x},0x{:08x}",
                    old_x,
                    old_y,
                    old_x_bits,
                    old_y_bits
                );
            }
        }

        // BTC_MOUSEJOINT_TRACE_ONLY
        // Trace the real drag pipeline without changing behavior.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")

            && std::env::var("MEGAHLE_BTC_MOUSEJOINT_TRACE").is_ok()
            && btc_recv_class == "GameLayer"
        {
            match btc_sel_name.as_str() {
                "mouseDrag"
                | "getBodyAtPosition:"
                | "isRagdollDragged"
                | "makeRagdollStand"
                | "dragBody:"
                | "dragBody::"
                | "isMouseJointActive"
                | "getTorsoBody"
                | "getHandleBody" => {
                    log!(
                        "BTC MOUSEJOINT TRACE: class={} receiver={:?} selector={} r0=0x{:08x} r1=0x{:08x} r2=0x{:08x} r3=0x{:08x}",
                        "<unknown>",
                        receiver,
                        btc_sel_name,
                        env.cpu.regs()[0],
                        env.cpu.regs()[1],
                        env.cpu.regs()[2],
                        env.cpu.regs()[3]
                    );
                }
                _ => {}
            }
        }

        // BTC_RAGDOLL_VISUAL_DRAG_FIX
        // Cookie damage can work internally while the visible ragdoll keeps standing.
        // The pattern is mouseDrag -> isRagdollDragged -> makeRagdollStand.
        // While real dragging is happening, keep the dragged state true and skip the stand reset.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_RAGDOLL_VISUAL_DRAG_FIX").is_ok()
            && btc_recv_class == "GameLayer"
        {
            if btc_sel_name == "mouseDrag" {
                std::env::set_var("MEGAHLE_BTC_RAGDOLL_DRAG_FRAMES", "10");
                log!("BTC RAGDOLL VISUAL FIX: mouseDrag seen, drag window refreshed");
            }

            if btc_sel_name == "update:" {
                let frames = std::env::var("MEGAHLE_BTC_RAGDOLL_DRAG_FRAMES")
                    .ok()
                    .and_then(|v| v.parse::<i32>().ok())
                    .unwrap_or(0);

                if frames > 0 {
                    std::env::set_var("MEGAHLE_BTC_RAGDOLL_DRAG_FRAMES", format!("{}", frames - 1));
                }
            }

            let drag_frames = std::env::var("MEGAHLE_BTC_RAGDOLL_DRAG_FRAMES")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(0);

            if drag_frames > 0 && btc_sel_name == "isRagdollDragged" {
                env.cpu.regs_mut()[0] = 1;
                log!("BTC RAGDOLL VISUAL FIX: isRagdollDragged -> YES frames={}", drag_frames);
                return;
            }

            if drag_frames > 0 && btc_sel_name == "makeRagdollStand" {
                env.cpu.regs_mut()[0] = 0;
                log!("BTC RAGDOLL VISUAL FIX: skipped makeRagdollStand frames={}", drag_frames);
                return;
            }
        }

        // BTC_COOKIE_DRAG_TRACE
        // Trace only: prove whether normal cookie dragging reaches GameLayer/KKInput.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_COOKIE_DRAG_TRACE").is_ok()
        {
            let interesting =
                btc_recv_class == "EAGLView"
                || btc_recv_class == "KKInputTouch"
                || btc_recv_class == "KKTouches"
                || btc_recv_class == "GameLayer"
                || btc_recv_class == "PhysicEntity"
                || btc_sel_name == "touchesBegan:withEvent:"
                || btc_sel_name == "touchesMoved:withEvent:"
                || btc_sel_name == "touchesEnded:withEvent:"
                || btc_sel_name == "ccTouchesBegan:withEvent:"
                || btc_sel_name == "ccTouchesMoved:withEvent:"
                || btc_sel_name == "ccTouchesEnded:withEvent:"
                || btc_sel_name == "mouseDrag"
                || btc_sel_name == "isRagdollDragged"
                || btc_sel_name == "makeRagdollStand"
                || btc_sel_name == "applyDamage:"
                || btc_sel_name.contains("damage")
                || btc_sel_name.contains("Damage")
                || btc_sel_name.contains("hit")
                || btc_sel_name.contains("Hit");


        // BTC_MOVED_ONLY_BRIDGE_FIX
        // Break the Cookie's GameLayer mouseDrag path needs moved touch position.
        // Forward ONLY CCTouchDispatcher touchesMoved to the remembered real KKInputTouch.
        // Do not forward EAGLView begin/end here; that dirties press/release state.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && btc_recv_class == "CCTouchDispatcher"
            && btc_sel_name == "touchesMoved:withEvent:"
        {
            if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_KKINPUTTOUCH") {
                if let Ok(bits) = u32::from_str_radix(bits_s.trim_start_matches("0x"), 16)
                    .or_else(|_| bits_s.parse::<u32>())
                {
                    let kk = crate::objc::id::from_bits(bits);
                    let cc_sel = env
                        .objc
                        .register_host_selector("ccTouchesMoved:withEvent:".to_string(), &mut env.mem);
                    let touches = env.cpu.regs()[2];
                    let event = env.cpu.regs()[3];

                    let _: () = msg_send_no_type_checking(env, (kk, cc_sel, touches, event));

                    log!(
                        "BTC MOVED ONLY BRIDGE FIX: CCTouchDispatcher touchesMoved -> KKInputTouch {:?} touches={:?} event={:?}",
                        kk,
                        touches,
                        event
                    );
                }
            } else {
                log!("BTC MOVED ONLY BRIDGE FIX: no remembered KKInputTouch yet");
            }
        }
            if interesting {
                                // BTC SETSELECTEDMATERIAL ARG SHIFT FIX
                // BTC Sports sometimes reaches setSelectedMaterial: with r2=0 and the real sender/object in r3.
                // Do not use local r2/r3 vars here; this scope may not have them. Read/write CPU regs directly.
                if std::env::var("MEGAHLE_BTC_CREATE_SELECTED_ON_GAMEPLAY_TOUCH_HLE").is_ok()
                    && btc_sel_name == "setSelectedMaterial:"
                {
                    let btc_arg2 = env.cpu.regs()[2];
                    let btc_arg3 = env.cpu.regs()[3];

                    if btc_arg2 == 0 && btc_arg3 >= 0x3000_0000 {
                        log!(
                            "BTC SETSELECTEDMATERIAL ARG SHIFT FIX: r2 was 0, moving r3={:#010x} into r2",
                            btc_arg3
                        );
                        env.cpu.regs_mut()[2] = btc_arg3;
                    }
                }

                log!(
                    "BTC COOKIE DRAG TRACE: class={} receiver={:?} selector={} r2=0x{:08x} r3=0x{:08x}",
                    "<unknown>",
                    receiver,
                    btc_sel_name,
                    env.cpu.regs()[2],
                    env.cpu.regs()[3]
                );
            }
        }

        // BTC_SPORTS_REAL_SPAWN_TRACE
        // Trace only. Do not create fake weapons here.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_REAL_SPAWN_TRACE").is_ok()
        {
            let selected_material = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default();
            if !selected_material.is_empty() && true {
                let interesting =
                    btc_recv_class == "GameLayer"
                    || btc_recv_class == "KKInputTouch"
                    || btc_recv_class == "EAGLView"
                    || btc_sel_name.contains("Touch")
                    || btc_sel_name.contains("touch")
                    || btc_sel_name.contains("Material")
                    || btc_sel_name.contains("Refresh")
                    || btc_sel_name == "update:"
                    || btc_sel_name == "createMaterial:"
                    || btc_sel_name == "setSelectedMaterial:"
                    || btc_sel_name == "displaySelectedMaterial"
                    || btc_sel_name == "refreshButtonTapped"
                    || btc_sel_name == "activateRefreshButton"
                    || btc_sel_name == "deactivateRefreshButton";

                if interesting {
                    log!(
                        "BTC SPORTS REAL SPAWN TRACE: class={} receiver={:?} selector={} selected={} item={} r2=0x{:08x} r3=0x{:08x}",
                        "<unknown>",
                        receiver,
                        btc_sel_name,
                        selected_material,
                        std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                        env.cpu.regs()[2],
                        env.cpu.regs()[3]
                    );
                }
            }
        }

        // BTC_BINARY_COMPAT_FIXES
        // Binary-driven BTC: Sports compatibility fixes.
        //
        // Verified from ObjC metadata:
        // - MainScreen only has init/loadBG/update:, so startup is driven by input polling.
        // - GameManager has backgroundSpriteName and selectBackground: takes an object.
        // - KKInputTouch has ccTouchesBegan/Ended/Cancelled:withEvent:.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_BINARY_COMPAT_FIXES").is_ok()
        {
            // BTC_TRACK_RAGDOLL_ENTITIES
            // Track live PhysicEntity nodes. First six are the visible ragdoll pieces in practice:
            // head, torso, left arm/hand, right arm/hand, left shoe/foot, right shoe/foot.
            if std::env::var("MEGAHLE_BTC_TRACK_RAGDOLL_ENTITIES").is_ok()
                && btc_recv_class == "PhysicEntity"
                && receiver != nil
                && receiver.to_bits() >= 0x10000000
            {
                let addr = format!("{:08x}", receiver.to_bits());
                let mut map: Vec<String> = std::env::var("MEGAHLE_BTC_RAGDOLL_ENTITY_MAP")
                    .unwrap_or_default()
                    .split(',')
                    .filter(|v| !v.trim().is_empty())
                    .map(|v| v.trim().to_string())
                    .collect();

                if !map.iter().any(|v| v == &addr) && map.len() < 8 {
                    map.push(addr.clone());
                    std::env::set_var("MEGAHLE_BTC_RAGDOLL_ENTITY_MAP", map.join(","));
                    log!("BTC RAGDOLL TRACK: idx={} entity=0x{}", map.len() - 1, addr);
                }
            }


            // BTC_FULL_SKIN_FRAME_OVERRIDES
            // Force all ragdoll skin frame-name selectors, not just head/torso.
            if std::env::var("MEGAHLE_BTC_FORCE_BINARY_STATE").is_ok()
                && std::env::var("MEGAHLE_BTC_DISABLE_SKIN_FRAME_OVERRIDES").is_err()
                && btc_recv_class == "GameManager"
            {
                let forced_frame: Option<String> = match btc_sel_name.as_str() {
                    "headSpriteName:::" => std::env::var("MEGAHLE_BTC_HEAD_FRAME").ok(),
                    "torsoSpriteName::" => std::env::var("MEGAHLE_BTC_TORSO_FRAME").ok(),
                    "lArmSpriteName::" => std::env::var("MEGAHLE_BTC_LARM_FRAME").ok(),
                    "rArmSpriteName::" => std::env::var("MEGAHLE_BTC_RARM_FRAME").ok(),
                    "lLegSpriteName::" => std::env::var("MEGAHLE_BTC_LLEG_FRAME").ok(),
                    "rLegSpriteName::" => std::env::var("MEGAHLE_BTC_RLEG_FRAME").ok(),
                    _ => None,
                };

                if let Some(frame) = forced_frame {
                    let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, frame.clone());
                    env.cpu.regs_mut()[0] = ns_frame.to_bits();
                    log!("BTC FULL SKIN STATE: {} -> {}", btc_sel_name, frame);
                    return;
                }
            }


            // BTC_INTERACTIVE_GAMEPLAY_UI
            // Makes our real atlas UI buttons do something.
            // Uses region taps because the visual sprites are HLE-added nodes,
            // not the original ivars wired into KKInput.
            if std::env::var("MEGAHLE_BTC_INTERACTIVE_GAMEPLAY_UI").is_ok() {
                if btc_recv_class == "GameLayer"
                    && receiver != nil
                    && receiver.to_bits() >= 0x10000000
                {
                    std::env::set_var("MEGAHLE_BTC_LIVE_GAMELAYER", format!("{:08x}", receiver.to_bits()));

                    // BTC_MATERIAL_PERMISSION_PROBE_REMOVED_WRONG_SCOPE
                                        // BTC_DEFERRED_REAL_REFRESH_TAP_ON_UPDATE
                    // Spawn selected weapon through the game's own refresh path, not through a touch hook.
                    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                        && false /* BTC HARD BLOCK: refresh is health reset, never weapon spawn */
                        && btc_sel_name == "update:"
                    {
                        if let Ok(delay_s) = std::env::var("MEGAHLE_BTC_PENDING_REAL_REFRESH_TAP_DELAY") {
                            let mut delay = delay_s.parse::<i32>().unwrap_or(0);

                            if delay > 0 {
                                delay -= 1;
                                log!("BTC DRAG REALFIX: not extending refresh delay");
                            } else {
                                std::env::remove_var("MEGAHLE_BTC_PENDING_REAL_REFRESH_TAP_DELAY");

                                if std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_err()
                                    && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_err()
                                {
                                    let material_id = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default();
                                    let item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default();

                                    let activate_sel = env.objc.register_host_selector("activateRefreshButton".to_string(), &mut env.mem);
                                    let refresh_sel = env.objc.register_host_selector("refreshButtonTapped".to_string(), &mut env.mem);

                                    let _: () = msg_send_no_type_checking(env, (receiver, activate_sel));
                                    let _: () = msg_send_no_type_checking(env, (receiver, refresh_sel));

                                    log!(
                                        "BTC REAL MATERIAL REFRESH TAP APPLY: id={} item={} via activateRefreshButton/refreshButtonTapped",
                                        material_id,
                                        item
                                    );
                                } else {
                                    log!("BTC REAL MATERIAL REFRESH TAP SKIP: menu/submenu still open");
                                }
                            }
                        }
                    }

                    // BTC_CUSTOM_MENU_CLOSE_CLEANUP_ON_UPDATE
                    // Force-close our BTC menu/submenu overlay state. This is used after selecting
                    // a weapon or tapping the menu button while a menu is already open.
                    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                        && btc_sel_name == "update:"
                    {
                        if let Ok(t_s) = std::env::var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS") {
                            let mut ticks = t_s.parse::<i32>().unwrap_or(0);

                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                            let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };

                            // Cheap cleanup only: move tracked custom menu/submenu overlay nodes offscreen.
                            // Do NOT sweep thousands of tags. That freezes the game.
                            let mut moved_nodes = 0i32;

                            if let Ok(bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                for bits_s in bits_csv.split(',') {
                                    if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                        if bits >= 0x10000000 {
                                            let node: id = crate::mem::MutPtr::from_bits(bits);
                                            let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, off));
                                            moved_nodes += 1;
                                        }
                                    }
                                }
                            }

                            for (key, bits_s) in std::env::vars() {
                                if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                                    || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_LABEL_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_LABEL_TAG_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_TEXT_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_TEXT_TAG_")
                                {
                                    if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                        if bits >= 0x10000000 {
                                            let node: id = crate::mem::MutPtr::from_bits(bits);
                                            let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, off));
                                            moved_nodes += 1;
                                        }
                                    }
                                }
                            }

                            // Clear state that reopens/redraws/swallow touches.
                            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                            std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                            std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                            std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                            std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");
                            std::env::remove_var("MEGAHLE_BTC_MENU_LABELS_DONE");
                            std::env::remove_var("MEGAHLE_BTC_MENU_VISUAL_OPEN");
                            std::env::remove_var("MEGAHLE_BTC_MENU_VISUAL_REQUEST");
                            std::env::remove_var("MEGAHLE_BTC_MENU_ICON_OVERLAY_SUPPRESS_LOGGED");
                            std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");
                            if std::env::var("MEGAHLE_BTC_CUSTOM_MENU_DISABLED_AFTER_SELECT").is_ok() {
                                // Stop the custom menu renderer/hitboxes from coming back over gameplay.
                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL");
                                std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_OVERLAY");
                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_BINARY_VISUALS");
                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_BINARY_ACTIONS");
                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_DIRECT_CHILD");
                                std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES");
                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_AFTER_UI_TOUCH_LOG");
                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                log!("BTC CUSTOM MENU DISABLED AFTER SELECT: overlay redraw/touch consume stopped");
                            }

                            // BTC_CLOSE_REAL_GAMEMENU_TOO_DISABLED
                            if std::env::var("MEGAHLE_BTC_MENU_CLOSE_CLEANUP_LOGGED").is_err() {
                                log!("BTC MENU CLOSE CLEANUP: moved tracked custom menu/submenu overlays offscreen");
                                std::env::set_var("MEGAHLE_BTC_MENU_CLOSE_CLEANUP_LOGGED", "1");
                            }

                            ticks -= 1;
                            if ticks > 0 {
                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", ticks.to_string());
                            } else {
                                std::env::remove_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS");
                                std::env::remove_var("MEGAHLE_BTC_MENU_CLOSE_CLEANUP_LOGGED");
                            }
                        }
                    }

                    // BTC_DEFERRED_REAL_SET_SELECTED_MATERIAL_ON_UPDATE
                    // Apply real material selection from GameLayer::update, not from submenu/touch callbacks.
                    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                        && std::env::var("MEGAHLE_BTC_DEFER_REAL_SET_SELECTED_MATERIAL").is_ok()
                        && btc_sel_name == "update:"
                    {
                        if let Ok(delay_s) = std::env::var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_DELAY") {
                            let mut delay = delay_s.parse::<i32>().unwrap_or(0);
                            if delay > 0 {
                                delay -= 1;
                                std::env::set_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_DELAY", delay.to_string());
                            } else if let Ok(id_s) = std::env::var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ID") {
                                if let Ok(material_id) = id_s.parse::<i32>() {
                                    let set_sel = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                                    let display_sel = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                                    // BTC disabled: removed dangling closeMenu/close_sel material-select call.

                                    // Real game state: selectedMaterialType + real material icon.
                                    // Do NOT activateRefreshButton: in BTC Sports it restores/resets the cookie.
                                    let _: () = msg_send_no_type_checking(env, (receiver, set_sel, material_id));
                                    let _: () = msg_send_no_type_checking(env, (receiver, display_sel));
                                    // BTC disabled: do not call GameLayer closeMenu after selecting a material.

                                    env.mem.write((receiver + 356u32).cast(), material_id);

                                    std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ID", material_id.to_string());
                                    std::env::remove_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ID");
                                    std::env::remove_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_DELAY");

                                    let item = std::env::var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ITEM").unwrap_or_default();
                                    std::env::remove_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ITEM");
                                    // BTC_CLOSE_MENU_AFTER_PENDING_REAL_SET_MATERIAL
                                    // Real material has been applied; close custom submenu + main menu so gameplay touches work.
                                    std::env::remove_var("MEGAHLE_BTC_CUSTOM_MENU_DISABLED_AFTER_SELECT"); // BTC select-close: do not permanently disable menu patches
                                    std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");
                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                    std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                    std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");
                                    log!("BTC PENDING REAL MATERIAL SET CLOSE MENU: id={} item={}", material_id, item);
                                    // BTC_CLOSE_BOTH_MENUS_AFTER_PENDING_REAL_SET_MATERIAL
                                    // Selection is applied now; force the real menu and HLE overlays closed.
                                    if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                        if let Ok(menu_bits) = u32::from_str_radix(menu_s.trim().trim_start_matches("0x"), 16) {
                                            if menu_bits >= 0x10000000 {
                                                let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                                let close_menu_sel = env.objc.register_host_selector("closeMenu".to_string(), &mut env.mem);
                                                let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                let closed_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(480.0);
                                                let closed_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                let closed_pos = crate::frameworks::core_graphics::CGPoint { x: closed_x, y: closed_y };
                                                let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                let _: () = msg_send_no_type_checking(env, (menu, close_menu_sel));
                                                let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, closed_pos));
                                                for child_off in [228u32, 236u32, 240u32, 244u32, 248u32] {
                                                    let child_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + child_off));
                                                    if child_bits >= 0x10000000 {
                                                        let child: id = crate::mem::MutPtr::from_bits(child_bits);
                                                        let _: () = msg_send_no_type_checking(env, (child, set_pos_sel, off));
                                                    }
                                                }
                                                std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED", "1");
                                                log!("BTC PENDING REAL MATERIAL CLOSED REAL GAMEMENU: id={} item={} menu={:?} pos=({}, {})", material_id, item, menu, closed_x, closed_y);
                                            }
                                        }
                                    }

                                    // BTC_DIRECT_CREATE_AFTER_REAL_SELECT
                                    // Debug/proof spawn: after the real selectedMaterial state is applied,
                                    // call GameLayer createMaterial: immediately instead of relying on touch/pending queue.
                                    if false && std::env::var("MEGAHLE_BTC_DIRECT_CREATE_AFTER_REAL_SELECT").is_ok() {
                                        let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                                        let spawn_x: f32 = std::env::var("MEGAHLE_BTC_DIRECT_CREATE_X")
                                            .ok()
                                            .and_then(|v| v.parse().ok())
                                            .unwrap_or(240.0);
                                        let spawn_y: f32 = std::env::var("MEGAHLE_BTC_DIRECT_CREATE_Y")
                                            .ok()
                                            .and_then(|v| v.parse().ok())
                                            .unwrap_or(160.0);

                                        let spawn_point = crate::frameworks::core_graphics::CGPoint {
                                            x: spawn_x,
                                            y: spawn_y,
                                        };

                                        let _: () = msg_send_no_type_checking(env, (receiver, create_sel, spawn_point));

                                        log!(
                                            "BTC DIRECT CREATE AFTER REAL SELECT: id={} item={} point=({}, {}) GameLayer={:?}",
                                            material_id,
                                            item,
                                            spawn_x,
                                            spawn_y,
                                            receiver
                                        );
                                    }

                                    log!(
                                        "BTC REAL MATERIAL SELECT APPLY: id={} item={} via setSelectedMaterial/displaySelectedMaterial",
                                        material_id,
                                        item
                                    );
                                }
                            }
                        }
                    }
                }

                if (btc_sel_name == "touchesBegan:withEvent:"
                    || btc_sel_name == "touchesMoved:withEvent:"
                    || btc_sel_name == "touchesEnded:withEvent:"
                    || btc_sel_name == "touchesCancelled:withEvent:")
                    && btc_recv_class == "EAGLView"
                {
                    if let Some((raw_x, raw_y)) = {
                        fn read_touch_pair() -> Option<(f32, f32)> {
                            let pairs = [
                                ("MEGAHLE_BTC_LAST_TOUCH_X", "MEGAHLE_BTC_LAST_TOUCH_Y"),
                                ("MEGAHLE_BTC_LAST_TOUCH_RAW_X", "MEGAHLE_BTC_LAST_TOUCH_RAW_Y"),
                                ("MEGAHLE_BTC_TOUCH_X", "MEGAHLE_BTC_TOUCH_Y"),
                                ("MEGAHLE_BTC_SAVED_TOUCH_X", "MEGAHLE_BTC_SAVED_TOUCH_Y"),
                                ("MEGAHLE_BTC_LAST_RAW_X", "MEGAHLE_BTC_LAST_RAW_Y"),
                            ];

                            for (xk, yk) in pairs {
                                if let (Ok(xs), Ok(ys)) = (std::env::var(xk), std::env::var(yk)) {
                                    if let (Ok(x), Ok(y)) = (xs.parse::<f32>(), ys.parse::<f32>()) {
                                        return Some((x, y));
                                    }
                                }
                            }

                            None
                        }

                        read_touch_pair()
                    } {
                        let view_h: f32 = std::env::var("MEGAHLE_BTC_TOUCH_VIEW_H")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(320.0);
                        let flip_y = view_h - raw_y;

                        // BTC_FIXED_GAMEPLAY_COORDS
                        // In this BTC Sports landscape-left path, menu hitboxes already prove
                        // raw_x ~= visual/game Y and raw_y ~= visual/game X.  The old cursor drag
                        // used raw_x as X and raw_y as Y, which makes drag feel swapped/inverted.
                        // Default: game_x = raw_y, game_y = raw_x.  Optional env vars allow quick
                        // testing without another source edit.
                        let game_h_for_touch: f32 = std::env::var("MEGAHLE_BTC_GAME_TOUCH_HEIGHT")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(320.0);
                        let game_w_for_touch: f32 = std::env::var("MEGAHLE_BTC_GAME_TOUCH_WIDTH")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(480.0);

                        let mut btc_game_x = if std::env::var("MEGAHLE_BTC_TOUCH_NO_SWAP_XY").is_ok() {
                            raw_x
                        } else {
                            raw_y
                        };
                        let mut btc_game_y = if std::env::var("MEGAHLE_BTC_TOUCH_NO_SWAP_XY").is_ok() {
                            raw_y
                        } else {
                            raw_x
                        };

                        if std::env::var("MEGAHLE_BTC_TOUCH_INVERT_Y").is_ok() {
                            btc_game_y = game_h_for_touch - btc_game_y;
                        }

                        if btc_game_x < 0.0 { btc_game_x = 0.0; }
                        if btc_game_y < 0.0 { btc_game_y = 0.0; }
                        if btc_game_x > game_w_for_touch { btc_game_x = game_w_for_touch; }
                        if btc_game_y > game_h_for_touch { btc_game_y = game_h_for_touch; }

                        let hit = |cx: f32, cy: f32, w: f32, h: f32| -> bool {
                            let x1 = cx - (w * 0.5);
                            let x2 = cx + (w * 0.5);
                            let y1 = cy - (h * 0.5);
                            let y2 = cy + (h * 0.5);

                            let normal = raw_x >= x1 && raw_x <= x2 && raw_y >= y1 && raw_y <= y2;
                            let flipped = raw_x >= x1 && raw_x <= x2 && flip_y >= y1 && flip_y <= y2;
                            normal || flipped
                        };

                        let menu_x: f32 = std::env::var("MEGAHLE_BTC_MENU_HIT_X").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_MENU_BUTTON_X").ok().and_then(|v| v.parse().ok())).unwrap_or(455.0);
                        let menu_y: f32 = std::env::var("MEGAHLE_BTC_MENU_HIT_Y").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_MENU_BUTTON_Y").ok().and_then(|v| v.parse().ok())).unwrap_or(300.0);
                        let cookie_x: f32 = std::env::var("MEGAHLE_BTC_COOKIE_HIT_X").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_COOKIE_BUTTON_X").ok().and_then(|v| v.parse().ok())).unwrap_or(225.0);
                        let cookie_y: f32 = std::env::var("MEGAHLE_BTC_COOKIE_HIT_Y").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_COOKIE_BUTTON_Y").ok().and_then(|v| v.parse().ok())).unwrap_or(300.0);
                        let gummy_x: f32 = std::env::var("MEGAHLE_BTC_GUMMY_HIT_X").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_GUMMY_BUTTON_X").ok().and_then(|v| v.parse().ok())).unwrap_or(180.0);
                        let gummy_y: f32 = std::env::var("MEGAHLE_BTC_GUMMY_HIT_Y").ok().and_then(|v| v.parse().ok()).or_else(|| std::env::var("MEGAHLE_BTC_GUMMY_BUTTON_Y").ok().and_then(|v| v.parse().ok())).unwrap_or(300.0);

                        let bw: f32 = std::env::var("MEGAHLE_BTC_BUTTON_HIT_W").ok().and_then(|v| v.parse().ok()).unwrap_or(52.0);
                        let bh: f32 = std::env::var("MEGAHLE_BTC_BUTTON_HIT_H").ok().and_then(|v| v.parse().ok()).unwrap_or(52.0);

                        // BTC_TOUCH_SAVED_REGS
                        // Shared by the menu/submenu branches below.
                        let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                        if std::env::var("MEGAHLE_BTC_UI_TOUCH_TRACE").is_ok() {
                            log!(
                                "BTC UI TOUCH: {} raw={},{} flip_y={} menu={} cookie={} gummy={}",
                                btc_sel_name,
                                raw_x,
                                raw_y,
                                flip_y,
                                hit(menu_x, menu_y, bw, bh),
                                hit(cookie_x, cookie_y, bw, bh),
                                hit(gummy_x, gummy_y, bw, bh)
                            );
                        }

                        // BTC_REAL_WEAPON_SPAWN_BY_ITEM_NAME_ARM_ONLY
                        // Do not manually call createMaterial here anymore.
                        // The log proved manual createMaterial ran, but nothing appeared, which means
                        // the manual EAGLView-side create is outside the real live weapon pipeline.
                        // This block only commits selectedMaterialType from the item-name map and
                        // lets the real EAGLView -> CCTouchDispatcher -> KKInput/GameLayer touch path
                        // create the material naturally.
                        if btc_sel_name == "touchesBegan:withEvent:"
                            && std::env::var("MEGAHLE_BTC_CREATE_SELECTED_ON_GAMEPLAY_TOUCH_HLE").is_ok()
                        {
                            let selected_item = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM")
                                .ok()
                                .filter(|v| !v.trim().is_empty())
                                .or_else(|| {
                                    std::env::var("MEGAHLE_BTC_LAST_MATERIAL_ITEM")
                                        .ok()
                                        .filter(|v| !v.trim().is_empty())
                                })
                                .unwrap_or_default();

                            let selected_material_opt: Option<i32> = match selected_item.as_str() {
                                "dinamite" => Some(0),
                                "grenade" => Some(1),
                                "rocket" => Some(2),
                                "mace" => Some(3),
                                "car" => Some(4),
                                "bush" => Some(5),
                                "c4" => Some(6),
                                "baseball" => Some(7),
                                "oscar" => Some(8),
                                "shotgun" => Some(9),
                                "uzi" => Some(10),
                                "injection" => Some(11),
                                "smog" => Some(12),
                                "explosion" => Some(13),
                                "fire" => Some(14),
                                "freeze" => Some(15),
                                "burning" => Some(16),
                                "water" => Some(17),
                                "dorky" => Some(18),
                                "rocket2" => Some(19),
                                "rifle" => Some(20),
                                "knife" => Some(21),
                                "truck" => Some(22),
                                "bard" => Some(23),
                                "shuriken" => Some(24),
                                "colt" => Some(25),
                                "magnum" => Some(26),
                                "laserPistol" => Some(27),
                                "flamethrower" => Some(28),
                                "golf" => Some(29),
                                "guitar" => Some(30),
                                _ => None,
                            };

                            if let Some(selected_material) = selected_material_opt {
                                let parse_bits = |s: &str| -> Option<u32> {
                                    u32::from_str_radix(s.trim().trim_start_matches("0x"), 16)
                                        .ok()
                                        .or_else(|| s.trim().parse::<u32>().ok())
                                };

                                let gl_bits_opt = std::env::var("MEGAHLE_BTC_TRUE_GAMELAYER_BITS")
                                    .ok()
                                    .and_then(|v| parse_bits(&v))
                                    .or_else(|| {
                                        std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER")
                                            .ok()
                                            .and_then(|v| parse_bits(&v))
                                    });

                                if let Some(gl_bits) = gl_bits_opt {
                                    if gl_bits >= 0x10000000 {
                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                        let set_sel = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                                        let display_sel = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);

                                        let saved_spawn_r0_r3 = [
                                            env.cpu.regs()[0],
                                            env.cpu.regs()[1],
                                            env.cpu.regs()[2],
                                            env.cpu.regs()[3],
                                        ];

                                        std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ID", selected_material.to_string());
                                        std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM", selected_item.clone());
                                        std::env::set_var("MEGAHLE_BTC_LAST_MATERIAL_ID", selected_material.to_string());
                                        std::env::set_var("MEGAHLE_BTC_LAST_MATERIAL_ITEM", selected_item.clone());

                                        // Clear stale menu variables so the real dispatcher is not blocked.
                                        std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                        std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                        std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                        std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                        std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                        std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");

                                        env.mem.write((gl + 356u32).cast(), selected_material);
                                        let _: () = msg_send_no_type_checking(env, (gl, set_sel, selected_material));
                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_spawn_r0_r3);

                                        env.mem.write((gl + 356u32).cast(), selected_material);
                                        let _: () = msg_send_no_type_checking(env, (gl, display_sel));
                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_spawn_r0_r3);
                                        env.mem.write((gl + 356u32).cast(), selected_material);

                                        log!(
                                            "BTC REAL WEAPON ARM BY ITEM: item={} id={} raw=({}, {}) game=({}, {}) GameLayer={:?}; waiting for real touch dispatcher create",
                                            selected_item,
                                            selected_material,
                                            raw_x,
                                            raw_y,
                                            btc_game_x,
                                            btc_game_y,
                                            gl
                                        );

                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                        // Do not return. The rest of the real touch chain must run.
                                    }
                                } else {
                                    log!("BTC REAL WEAPON ARM BY ITEM SKIP: no GameLayer item={} id={}", selected_item, selected_material);
                                }
                            } else if std::env::var("MEGAHLE_BTC_REAL_SPAWN_TRACE").is_ok() {
                                log!(
                                    "BTC REAL WEAPON ARM BY ITEM SKIP: no selected item; selected_id_env={}",
                                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default()
                                );
                            }
                        }

                        // BTC_BINARY_SUBMENU_ITEM_ACTIONS
                        // Active submenu item taps, derived from the real binary ButtonTapped: methods.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_SUBMENU_BINARY_ACTIONS").is_ok()
                        {
                            let active_bits_opt = std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS")
                                .ok()
                                .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok());

                            let active_label = std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").unwrap_or_default();

                            if let Some(active_bits) = active_bits_opt {
                                if active_bits >= 0x10000000 {
                                    let sub: id = crate::mem::MutPtr::from_bits(active_bits);

                                    let entries: &[(&str, &str, f32, f32)] = match active_label.as_str() {
                                        "materials" => &[
                                            // MaterialGroupsSubMenu page 1, replacing the main menu panel.
                                            ("firearmsButtonTapped:",   "firearms",   335.0, 225.0),
                                            ("beatersButtonTapped:",    "beaters",    475.0, 225.0),
                                            ("explosivesButtonTapped:", "explosives", 335.0, 135.0),
                                            ("liquidsButtonTapped:",    "liquids",    475.0, 135.0),
                                            ("btcMaterialsNextPage:",   "materials2", 405.0,  95.0),
                                        ],
                                        "materials2" => &[
                                            // MaterialGroupsSubMenu page 2.
                                            ("coldweaponsButtonTapped:", "coldweapons", 335.0, 225.0),
                                            ("vehicleButtonTapped:",     "vehicle",     475.0, 225.0),
                                            ("btcMaterialsBackPage:",    "materials",   405.0,  95.0),
                                        ],
                                        "background" => &[
                                            ("boxButtonTapped:",                "box",          315.0, 225.0),
                                            ("theatreButtonTapped:",            "theatre",      385.0, 225.0),
                                            ("streetButtonTapped:",             "street",       455.0, 225.0),
                                            ("spaceButtonTapped:",              "space",        525.0, 225.0),

                                            ("laboratoryButtonTapped:",         "laboratory",   315.0, 155.0),
                                            ("arenaButtonTapped:",              "arena",        385.0, 155.0),
                                            ("ringButtonTapped:",               "ring",         455.0, 155.0),
                                            ("runningtrackButtonTapped:",       "runningtrack", 525.0, 155.0),
                                        ],
                                        "etc" => &[
                                            ("twitterButtonTapped:",    "twitter",    335.0, 215.0),
                                            ("facebookButtonTapped:",   "facebook",   405.0, 215.0),
                                            ("soundButtonTapped:",      "sound",      475.0, 215.0),
                                            ("bloodButtonTapped:",      "blood",      335.0, 145.0),
                                            ("extraMoneyButtonTapped:", "extramoney", 405.0, 145.0),
                                        ],
                                        "photo" => &[
                                            ("screenshotButtonTapped:",              "screenshot", 335.0, 205.0),
                                            ("facebookFriendsBrowserButtonTapped:",  "friends",    405.0, 205.0),
                                            ("faceButtonTapped:",                    "face",       475.0, 205.0),
                                        ],
                                        "firearms" => &[
                                            ("uziButtonTapped:",       "uzi",     335.0, 225.0),
                                            ("shotgunButtonTapped:",   "shotgun", 475.0, 225.0),
                                            ("rifleButtonTapped:",     "rifle",   335.0, 135.0),
                                            ("coltButtonTapped:",      "colt",    475.0, 135.0),
                                        ],
                                        "beaters" => &[
                                            ("baseballButtonTapped:",  "baseball", 335.0, 225.0),
                                            ("oscarButtonTapped:",     "oscar",    475.0, 225.0),
                                            ("golfButtonTapped:",      "golf",     335.0, 135.0),
                                            ("guitarButtonTapped:",    "guitar",   475.0, 135.0),
                                        ],
                                        "explosives" => &[
                                            ("dinamiteButtonTapped:",  "dinamite", 335.0, 225.0),
                                            ("grenadeButtonTapped:",   "grenade",  475.0, 225.0),
                                            ("rocketButtonTapped:",    "rocket",   335.0, 135.0),
                                            ("c4ButtonTapped:",        "c4",       475.0, 135.0),
                                        ],
                                        "liquids" => &[
                                            ("waterButtonTapped:",     "water",   335.0, 225.0),
                                            ("smogButtonTapped:",      "smog",    475.0, 225.0),
                                            ("fireButtonTapped:",      "fire",    335.0, 135.0),
                                            ("burningButtonTapped:",   "burning", 475.0, 135.0),
                                        ],
                                        "coldweapons" => &[
                                            ("knifeButtonTapped:",    "knife",    335.0, 225.0),
                                            ("maceButtonTapped:",     "mace",     475.0, 225.0),
                                            ("shurikenButtonTapped:", "shuriken", 335.0, 135.0),
                                        ],
                                        "vehicle" => &[
                                            ("carButtonTapped:",      "car",      335.0, 225.0),
                                            ("truckButtonTapped:",    "truck",    475.0, 225.0),
                                        ],
                                        _ => &[],
                                    };

                                    let hit_w: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_ITEM_HIT_W").ok().and_then(|v| v.parse().ok()).unwrap_or(52.0);
                                    let hit_h: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_ITEM_HIT_H").ok().and_then(|v| v.parse().ok()).unwrap_or(52.0);

                                    for (sel_name, item_name, cx, cy) in entries {
                                        // Touch raw coords are effectively swapped from the Cocos visual coords here:
                                        // visual item (x,y) is tapped around raw=(y,x).
                                        let hit_raw_x = *cy;
                                        let hit_raw_y = *cx;
                                        if raw_x >= hit_raw_x - hit_w * 0.5
                                            && raw_x <= hit_raw_x + hit_w * 0.5
                                            && raw_y >= hit_raw_y - hit_h * 0.5
                                            && raw_y <= hit_raw_y + hit_h * 0.5
                                        {
                                            let sel = env.objc.register_host_selector((*sel_name).to_string(), &mut env.mem);
                                            log!(
                                                "BTC SUBMENU ITEM ACTION: {} {} -> {} target={:?}",
                                                active_label,
                                                item_name,
                                                sel_name,
                                                sub
                                            );
                                            // BTC_REAL_LEAF_MATERIAL_SELECTOR_CALL
                                            // Leaf weapon/item pages must run the real binary selector
                                            // like -[FirearmsMaterialsSubMenu uziButtonTapped:], not just our guessed id map.
                                            // The NSInvocation hook already remembered the real sender button for this selector.
                                            if matches!(
                                                active_label.as_str(),
                                                "firearms"
                                                    | "beaters"
                                                    | "explosives"
                                                    | "liquids"
                                                    | "coldweapons"
                                                    | "vehicle"
                                            ) {
                                                let sender_key = format!(
                                                    "MEGAHLE_BTC_SUBMENU_ACTION_SENDER_{}",
                                                    (*sel_name).replace(":", "_")
                                                );
                                                let real_sender: id = std::env::var(&sender_key)
                                                    .ok()
                                                    .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok())
                                                    .map(crate::mem::MutPtr::from_bits)
                                                    .unwrap_or(sub);

                                                std::env::set_var(
                                                    "MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS",
                                                    format!("{}:{}:{}", active_label, item_name, sel_name)
                                                );

                                                let _: () = msg_send_no_type_checking(env, (sub, sel, real_sender));

                                                std::env::remove_var("MEGAHLE_BTC_REAL_LEAF_SELECT_IN_PROGRESS");

                                                // Close both HLE overlay state and the real GameMenuMain after the real selector runs.
                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");

                                                if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                                    if let Ok(menu_bits) = u32::from_str_radix(menu_s.trim().trim_start_matches("0x"), 16) {
                                                        if menu_bits >= 0x10000000 {
                                                            let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                                            let close_sel = env.objc.register_host_selector("closeMenu".to_string(), &mut env.mem);
                                                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                            let closed_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(480.0);
                                                            let closed_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                            let closed_pos = crate::frameworks::core_graphics::CGPoint { x: closed_x, y: closed_y };

                                                            let _: () = msg_send_no_type_checking(env, (menu, close_sel));
                                                            let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, closed_pos));
                                                            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED", "1");

                                                            log!(
                                                                "BTC REAL LEAF MATERIAL SELECTOR CLOSED REAL MENU: page={} item={} selector={} target={:?} sender={:?} menu={:?}",
                                                                active_label,
                                                                item_name,
                                                                sel_name,
                                                                sub,
                                                                real_sender,
                                                                menu
                                                            );
                                                        }
                                                    }
                                                }

                                                log!(
                                                    "BTC REAL LEAF MATERIAL SELECTOR CALL: page={} item={} selector={} target={:?} sender={:?}; closed both menus",
                                                    active_label,
                                                    item_name,
                                                    sel_name,
                                                    sub,
                                                    real_sender
                                                );

                                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                                // BTC: do not return here; fall through to manual material select/map fallback.
                                            }

                                            // BTC_DIRECT_CHILD_MATERIAL_SUBMENUS
                                            // The real group selector is called with a real sender now, but it still
                                            // depends on scene/menu state we do not fully reproduce. For group page
                                            // taps, directly instantiate the real child submenu ObjC class.
                                            if std::env::var("MEGAHLE_BTC_SUBMENU_DIRECT_CHILD").is_ok()
                                                && (active_label == "materials" || active_label == "materials2")
                                            {
                                                let child_info: Option<(&str, &str, i32)> = match *sel_name {
                                                    "firearmsButtonTapped:" => Some(("FirearmsMaterialsSubMenu", "firearms", 425300i32)),
                                                    "beatersButtonTapped:" => Some(("BeatersMaterialsSubMenu", "beaters", 425301i32)),
                                                    "explosivesButtonTapped:" => Some(("ExplosivesMaterialsSubMenu", "explosives", 425302i32)),
                                                    "liquidsButtonTapped:" => Some(("LiquidsMaterialsSubMenu", "liquids", 425303i32)),
                                                    "btcMaterialsNextPage:" => Some(("MaterialGroupsSubMenu", "materials2", 425306i32)),
                                                    "btcMaterialsBackPage:" => Some(("MaterialGroupsSubMenu", "materials", 425307i32)),
                                                    "coldweaponsButtonTapped:" => Some(("ColdweaponsMaterialsSubMenu", "coldweapons", 425304i32)),
                                                    "vehicleButtonTapped:" => Some(("VehicleMaterialsSubMenu", "vehicle", 425305i32)),
                                                    _ => None,
                                                };

                                                if let Some((child_class_name, child_label, child_tag)) = child_info {
                                                    // Move our previous visual overlay offscreen so it does not sit over the child page.
                                                    let cleanup_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                    let offscreen_pos = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                    if let Ok(old_bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                                        for old_bits_s in old_bits_csv.split(',') {
                                                            let old_bits_s = old_bits_s.trim().trim_start_matches("0x");
                                                            if let Ok(old_bits) = u32::from_str_radix(old_bits_s, 16) {
                                                                if old_bits >= 0x10000000 {
                                                                    let old_node: id = crate::mem::MutPtr::from_bits(old_bits);
                                                                    let _: () = msg_send_no_type_checking(env, (old_node, cleanup_pos_sel, offscreen_pos));
                                                                }
                                                            }
                                                        }
                                                        std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                        log!("BTC SUBMENU DIRECT CHILD: moved group visual overlay offscreen");
                                                    }

                                                    let child_cls = env.objc.get_known_class(child_class_name, &mut env.mem);
                                                    let alloc_sel = env.objc.register_host_selector("alloc".to_string(), &mut env.mem);
                                                    let init_sel = env.objc.register_host_selector("init".to_string(), &mut env.mem);
                                                    let load_bg_sel = env.objc.register_host_selector("loadBackground".to_string(), &mut env.mem);
                                                    let load_menu_sel = env.objc.register_host_selector("loadMenu".to_string(), &mut env.mem);
                                                    let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                    let child_alloc: id = msg_send_no_type_checking(env, (child_cls, alloc_sel));
                                                    let child: id = msg_send_no_type_checking(env, (child_alloc, init_sel));

                                                    if child != nil {
                                                        if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                                            if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                                if gl_bits >= 0x10000000 {
                                                                    let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                                                    let _: () = msg_send_no_type_checking(env, (gl, add_sel, child, 430i32, child_tag));
                                                                }
                                                            }
                                                        }

                                                        let _: () = msg_send_no_type_checking(env, (child, load_bg_sel));
                                                        let _: () = msg_send_no_type_checking(env, (child, load_menu_sel));

                                                        std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS", format!("{:08x}", child.to_bits()));
                                                        std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL", child_label);
                                            std::env::set_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY", "1");

                                                        // BTC_DIRECT_CHILD_DRAW_REPLACEMENT_PAGE
                                                        // Draw the child page in the same right-side menu area.
                                                        // This replaces the MaterialGroups page instead of blanking back to gameplay.
                                                        if std::env::var("MEGAHLE_BTC_SUBMENU_BINARY_VISUALS").is_ok() {
                                                            let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                                                            let frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                                                            let set_pos_sel2 = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                            let set_scale_sel2 = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                                            let add_sel2 = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                            let gl_opt: Option<id> = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER").ok()
                                                                .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok())
                                                                .and_then(|bits| if bits >= 0x10000000 { Some(crate::mem::MutPtr::from_bits(bits)) } else { None });

                                                            if let Some(gl) = gl_opt {
                                                                let mut new_bits: Vec<String> = Vec::new();

                                                                let panel_frame = std::env::var("MEGAHLE_BTC_SUBMENU_PANEL_FRAME")
                                                                    .unwrap_or_else(|_| "MenuBackground_olympic.png".to_string());
                                                                let panel_frame_static: &'static str = Box::leak(panel_frame.clone().into_boxed_str());
                                                                let panel_ns = crate::frameworks::foundation::ns_string::get_static_str(env, panel_frame_static);
                                                                let panel: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, panel_ns));

                                                                if panel != nil {
                                                                    let panel_pos = crate::frameworks::core_graphics::CGPoint { x: 405.0, y: 170.0 };
                                                                    let _: () = msg_send_no_type_checking(env, (panel, set_pos_sel2, panel_pos));
                                                                    let _: () = msg_send_no_type_checking(env, (panel, set_scale_sel2, 1.0f32));
                                                                    let _: () = msg_send_no_type_checking(env, (gl, add_sel2, panel, 2500i32, 426000i32));
                                                                    new_bits.push(format!("{:08x}", panel.to_bits()));
                                                                    log!("BTC SUBMENU CHILD VISUAL: panel {} for {}", panel_frame, child_label);
                                                                } else {
                                                                    log!("BTC SUBMENU CHILD VISUAL: panel nil {}", panel_frame);
                                                                }

                                                                let entries: &[(&str, &str, f32, f32, f32)] = match child_label {
                                                                    "materials" => &[
                                                                        ("Icon_uzi.png",       "firearms",   335.0, 225.0, 1.25),
                                                                        ("Icon_baseball.png",  "beaters",    475.0, 225.0, 1.25),
                                                                        ("Icon_dinamite.png",  "explosives", 335.0, 135.0, 1.25),
                                                                        ("Icon_water.png",     "liquids",    475.0, 135.0, 1.25),
                                                                        ("nextArrow.png",      "next",       405.0,  95.0, 1.00),
                                                                    ],
                                                                    "materials2" => &[
                                                                        ("Icon_colt.png",      "coldweapons", 335.0, 225.0, 1.25),
                                                                        ("Icon_runningtrack.png", "vehicle",  475.0, 225.0, 1.00),
                                                                        ("backArrow.png",      "back",        405.0,  95.0, 1.00),
                                                                    ],
                                                                    "firearms" => &[
                                                                        ("Icon_uzi.png",     "uzi",     335.0, 225.0, 1.25),
                                                                        ("Icon_shotgun.png", "shotgun", 475.0, 225.0, 1.25),
                                                                        ("Icon_rifle.png",   "rifle",   335.0, 135.0, 1.25),
                                                                        ("Icon_colt.png",    "colt",    475.0, 135.0, 1.25),
                                                                        ("backArrow.png",    "back",    275.0, 255.0, 1.00),
                                                                    ],
                                                                    "beaters" => &[
                                                                        ("Icon_baseball.png", "baseball", 335.0, 225.0, 1.25),
                                                                        ("Icon_oscar.png",    "oscar",    475.0, 225.0, 1.25),
                                                                        ("Icon_golf.png",     "golf",     335.0, 135.0, 1.25),
                                                                        ("Icon_guitar.png",   "guitar",   475.0, 135.0, 1.25),
                                                                        ("backArrow.png",     "back",     275.0, 255.0, 1.00),
                                                                    ],
                                                                    "explosives" => &[
                                                                        ("Icon_dinamite.png", "dinamite", 335.0, 225.0, 1.25),
                                                                        ("Icon_grenade.png",  "grenade",  475.0, 225.0, 1.25),
                                                                        ("Icon_rocket.png",   "rocket",   335.0, 135.0, 1.25),
                                                                        ("Icon_c4.png",       "c4",       475.0, 135.0, 1.25),
                                                                        ("backArrow.png",     "back",     275.0, 255.0, 1.00),
                                                                    ],
                                                                    "liquids" => &[
                                                                        ("Icon_water.png",   "water",   335.0, 225.0, 1.25),
                                                                        ("Icon_smog.png",    "smog",    475.0, 225.0, 1.25),
                                                                        ("Icon_fire.png",    "fire",    335.0, 135.0, 1.25),
                                                                        ("Icon_burning.png", "burning", 475.0, 135.0, 1.25),
                                                                        ("backArrow.png",    "back",    275.0, 255.0, 1.00),
                                                                    ],
                                                                    "coldweapons" => &[
                                                                        ("Icon_colt.png",    "knife",    335.0, 225.0, 1.25),
                                                                        ("Icon_oscar.png",   "mace",     475.0, 225.0, 1.25),
                                                                        ("Icon_rifle.png",   "shuriken", 335.0, 135.0, 1.25),
                                                                        ("backArrow.png",    "back",     275.0, 255.0, 1.00),
                                                                    ],
                                                                    "vehicle" => &[
                                                                        ("Icon_runningtrack.png", "car",   335.0, 225.0, 1.00),
                                                                        ("Icon_street.png",       "truck", 475.0, 225.0, 1.00),
                                                                        ("backArrow.png",         "back",  275.0, 255.0, 1.00),
                                                                    ],
                                                                    _ => &[],
                                                                };

                                                                for (idx, (frame, name, x, y, scale)) in entries.iter().enumerate() {
                                                                    let frame_static: &'static str = Box::leak((*frame).to_string().into_boxed_str());
                                                                    let frame_ns = crate::frameworks::foundation::ns_string::get_static_str(env, frame_static);
                                                                    let spr: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, frame_ns));
                                                                    if spr != nil {
                                                                        let pos = crate::frameworks::core_graphics::CGPoint { x: *x, y: *y };
                                                                        let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel2, pos));
                                                                        let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel2, *scale));
                                                                        let tag = 426100i32 + idx as i32;
                                                                        let _: () = msg_send_no_type_checking(env, (gl, add_sel2, spr, 2510i32, tag));
                                                                        new_bits.push(format!("{:08x}", spr.to_bits()));
                                                                        log!("BTC SUBMENU CHILD VISUAL: {} item {} frame {}", child_label, name, frame);
                                                                    } else {
                                                                        log!("BTC SUBMENU CHILD VISUAL: nil {} item {} frame {}", child_label, name, frame);
                                                                    }
                                                                }

                                                                std::env::set_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS", new_bits.join(","));
                                                                log!("BTC SUBMENU CHILD VISUAL: tracked {} nodes for {}", new_bits.len(), child_label);
                                                            }
                                                        }

                                                        log!(
                                                            "BTC SUBMENU DIRECT CHILD: {} -> {} {:?}",
                                                            item_name,
                                                            child_class_name,
                                                            child
                                                        );
                                                        return;
                                                    } else {
                                                        log!("BTC SUBMENU DIRECT CHILD: {} init returned nil", child_class_name);
                                                    }
                                                }
                                            }

                                            // BTC_GROUP_CLICK_VISUAL_STATE
                                            // Group buttons should replace the current menu page visually.
                                            // Do not call the real group selector yet; it depends on scene state and does not transition here.
                                            if active_label == "materials" || active_label == "materials2" {
                                                let child_label_opt: Option<&str> = match *sel_name {
                                                    "firearmsButtonTapped:" => Some("firearms"),
                                                    "beatersButtonTapped:" => Some("beaters"),
                                                    "explosivesButtonTapped:" => Some("explosives"),
                                                    "liquidsButtonTapped:" => Some("liquids"),
                                                    "btcMaterialsNextPage:" => Some("materials2"),
                                                    _ => None,
                                                };

                                                if let Some(child_label) = child_label_opt {
                                                    std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL", child_label);
                                            std::env::set_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY", "1");
                                                    std::env::set_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE", child_label);
                                                    log!("BTC SUBMENU GROUP VISUAL: switched materials -> {}", child_label);
                                                    return;
                                                }
                                            }

                                            let sender_key = format!(
                                                "MEGAHLE_BTC_SUBMENU_ACTION_SENDER_{}",
                                                (*sel_name).replace(":", "_")
                                            );
                                            let remembered_sender: Option<id> = std::env::var(&sender_key)
                                                .ok()
                                                .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok())
                                                .map(crate::mem::MutPtr::from_bits);
                                            let sender = remembered_sender.unwrap_or(sub);

                                            // BTC_ROUTE_WEAPON_THROUGH_OLD_MATERIALSSUBMENU
                                                    // The binary has two systems:
                                                    //   FirearmsMaterialsSubMenu uziButtonTapped:
                                                    //   MaterialsSubMenu uziButtonTapped:
                                                    // The old all-in-one MaterialsSubMenu likely performs the complete select+close flow.
                                                    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                                                        && false /* old MaterialsSubMenu route disabled: does not close visible custom menu */
                                                    {
                                                        let old_sel_name: Option<&'static str> = match *item_name {
                                                            "uzi" => Some("uziButtonTapped:"),
                                                            "shotgun" => Some("shotgunButtonTapped:"),
                                                            "rifle" => Some("rifleButtonTapped:"),
                                                            "colt" => Some("coltButtonTapped:"),
                                                            "dinamite" => Some("dinamiteButtonTapped:"),
                                                            "grenade" => Some("grenadeButtonTapped:"),
                                                            "rocket" => Some("rocketButtonTapped:"),
                                                            "rocket2" => Some("rocket2ButtonTapped:"),
                                                            "c4" => Some("c4ButtonTapped:"),
                                                            "baseball" => Some("baseballButtonTapped:"),
                                                            "oscar" => Some("oscarButtonTapped:"),
                                                            "bush" => Some("bushButtonTapped:"),
                                                            "water" => Some("waterButtonTapped:"),
                                                            "smog" => Some("smogButtonTapped:"),
                                                            "fire" => Some("fireButtonTapped:"),
                                                            "burning" => Some("burningButtonTapped:"),
                                                            "dorky" => Some("dorkyButtonTapped:"),
                                                            "injection" => Some("injectionButtonTapped:"),
                                                            "knife" => Some("knifeButtonTapped:"),
                                                            "shuriken" => Some("shurikenButtonTapped:"),
                                                            "bard" => Some("bardButtonTapped:"),
                                                            _ => None,
                                                        };

                                                        if let Some(sel_name) = old_sel_name {
                                                            let cls = env.objc.get_known_class("MaterialsSubMenu", &mut env.mem);
                                                            let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                                            let load_sel = env.objc.register_host_selector("loadMenu".to_string(), &mut env.mem);
                                                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                            let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);
                                                            let tap_sel = env.objc.register_host_selector(sel_name.to_string(), &mut env.mem);

                                                            let old_menu: id = msg_send_no_type_checking(env, (cls, node_sel));

                                                            if old_menu != nil {
                                                                let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                                let _: () = msg_send_no_type_checking(env, (old_menu, set_pos_sel, off));

                                                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                                        if gl_bits >= 0x10000000 {
                                                                            let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, old_menu, 2600i32, 426900i32));
                                                                        }
                                                                    }
                                                                }

                                                                let _: () = msg_send_no_type_checking(env, (old_menu, load_sel));

                                                                // Sender is nil on purpose. These old methods probably only need self.
                                                                let _: () = msg_send_no_type_checking(env, (old_menu, tap_sel, nil));

                                                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "1");
                                                                // BTC_HARD_DISABLE_CUSTOM_MENU_AFTER_SELECT
                                                                // The custom menu overlay keeps redrawing/sticking after weapon select.
                                                                // Disable the custom menu overlay system for the rest of this run so gameplay gets touches.
                                                                // BTC disabled: do not disable custom menu after material select
                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                                                std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");

                                                                log!(
                                                                    "BTC OLD MATERIALSSUBMENU ACTION: item={} selector={} old_menu={:?}",
                                                                    item_name,
                                                                    sel_name,
                                                                    old_menu
                                                                );

                                                                return;
                                                            } else {
                                                                log!("BTC OLD MATERIALSSUBMENU ACTION: MaterialsSubMenu node returned nil item={}", item_name);
                                                            }
                                                        }
                                                    }

// BTC_SELECT_MATERIAL_BY_NAME_MAP
                                            // CCMenuItem tag returns -1 in this emulation path, so use a direct material map.
                                            if std::env::var("MEGAHLE_BTC_SELECT_MATERIAL_BY_NAME_MAP").is_ok()
                                                && (
                                                    active_label == "firearms"
                                                    || active_label == "beaters"
                                                    || active_label == "explosives"
                                                    || active_label == "liquids"
                                                    || active_label == "coldweapons"
                                                    || active_label == "vehicle"
                                                )
                                            {
                                                let material_id_opt: Option<i32> = match *item_name {
                                                    // Original MaterialsSubMenu order from ivars.
                                                    "dinamite" => Some(0),
                                                    "grenade" => Some(1),
                                                    "rocket" => Some(2),
                                                    "mace" => Some(3),
                                                    "car" => Some(4),
                                                    "oscar" => Some(8),
                                                    "bush" => Some(5),
                                                    "c4" => Some(6),
                                                    "baseball" => Some(7),
                                                    "shotgun" => Some(9),
                                                    "uzi" => Some(10),
                                                    "injection" => Some(11),
                                                    "smog" => Some(12),
                                                    "explosion" => Some(13),
                                                    "fire" => Some(14),
                                                    "freeze" => Some(15),
                                                    "burning" => Some(16),
                                                    "water" => Some(17),
                                                    "dorky" => Some(18),
                                                    "shuriken" => Some(24),
                                                    "rocket2" => Some(19),
                                                    "rifle" => Some(21),
                                                    "knife" => Some(21),
                                                    "truck" => Some(22),
                                                    "bard" => Some(23),

                                                    // Child-only guesses; adjust later if wrong.
                                                    "colt" => Some(25),
                                                    "magnum" => Some(26),
                                                    "laserPistol" => Some(27),
                                                    "flamethrower" => Some(28),
                                                    "golf" => Some(29),
                                                    "guitar" => Some(30),
                                                    _ => None,
                                                };

                                                if let Some(material_id_base) = material_id_opt {
                                                    let material_id_offset: i32 = std::env::var("MEGAHLE_BTC_MATERIAL_ID_OFFSET")
                                                        .ok()
                                                        .and_then(|v| v.parse().ok())
                                                        .unwrap_or(0);
                                                    let material_id = material_id_base + material_id_offset;

                                                    if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                                        if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                            if gl_bits >= 0x10000000 {
                                                                let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                                                // GameLayer.selectedMaterialType ivar from binary report: +356.
                                                                env.mem.write((gl + 356u32).cast(), material_id);



                                                                // Some paths overwrite/reject the ivar inside setSelectedMaterial:,
                                                                // so force it again after the call.
                                                                env.mem.write((gl + 356u32).cast(), material_id);




                                                                // Force again after display/refresh paths too.
                                                                env.mem.write((gl + 356u32).cast(), material_id);


                                                                if let Ok(old_bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                                                    let set_pos_sel3 = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                                    let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                                    for bits_s in old_bits_csv.split(',') {
                                                                        if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                            if bits >= 0x10000000 {
                                                                                let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                let _: () = msg_send_no_type_checking(env, (node, set_pos_sel3, off));
                                                                            }
                                                                        }
                                                                    }
                                                                }

                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");

                                                                std::env::set_var("MEGAHLE_BTC_LAST_MATERIAL_ID", material_id.to_string());
                                                                std::env::set_var("MEGAHLE_BTC_LAST_MATERIAL_ITEM", item_name.to_string());
                                                                std::env::set_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY", "1");

                                                                                                                                // BTC_SAFE_SELECTED_MATERIAL_ICON_ONLY
                                                                // Visual proof only. No real selector calls, no guessed GameLayer ivar writes.
                                                                if std::env::var("MEGAHLE_BTC_FORCE_SELECTED_MATERIAL_ICON").is_ok() {
                                                                    let frame_for_item: Option<&'static str> = match *item_name {
                                                                        "uzi" => Some("Icon_uzi.png"),
                                                                        "shotgun" => Some("Icon_shotgun.png"),
                                                                        "rifle" => Some("Icon_rifle.png"),
                                                                        "colt" => Some("Icon_colt.png"),
                                                                        "dinamite" => Some("Icon_dinamite.png"),
                                                                        "grenade" => Some("Icon_grenade.png"),
                                                                        "rocket" => Some("Icon_rocket.png"),
                                                                        "c4" => Some("Icon_c4.png"),
                                                                        "baseball" => Some("Icon_baseball.png"),
                                                                        "oscar" => Some("Icon_oscar.png"),
                                                                        "water" => Some("Icon_water.png"),
                                                                        "smog" => Some("Icon_smog.png"),
                                                                        "fire" => Some("Icon_fire.png"),
                                                                        "burning" => Some("Icon_burning.png"),
                                                                        _ => None,
                                                                    };

                                                                    if let Some(frame_name) = frame_for_item {
                                                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);

                                                                        if let Ok(old_bits_s) = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ICON_BITS") {
                                                                            if let Ok(old_bits) = u32::from_str_radix(old_bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if old_bits >= 0x10000000 {
                                                                                    let old_icon: id = crate::mem::MutPtr::from_bits(old_bits);
                                                                                    let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                                                    let _: () = msg_send_no_type_checking(env, (old_icon, set_pos_sel, off));
                                                                                }
                                                                            }
                                                                        }

                                                                        let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                                                                        let frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                                                                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                                        let frame_ns = crate::frameworks::foundation::ns_string::get_static_str(env, frame_name);
                                                                        let icon: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, frame_ns));

                                                                        if icon != nil {
                                                                            // Put selected item marker in the menu panel area.
                                                                            let pos = crate::frameworks::core_graphics::CGPoint { x: 530.0, y: 265.0 };
                                                                            let _: () = msg_send_no_type_checking(env, (icon, set_pos_sel, pos));
                                                                            let _: () = msg_send_no_type_checking(env, (icon, set_scale_sel, 0.85f32));
                                                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, icon, 2700i32, 427500i32));

                                                                            std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ICON_BITS", format!("{:08x}", icon.to_bits()));
                                                                            std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM", item_name.to_string());

                                                                            log!(
                                                                                "BTC MATERIAL ICON SAFE: item={} frame={} icon={:?}",
                                                                                item_name,
                                                                                frame_name,
                                                                                icon
                                                                            );
                                                                        } else {
                                                                            log!("BTC MATERIAL ICON SAFE: nil item={} frame={}", item_name, frame_name);
                                                                        }
                                                                    } else {
                                                                        log!("BTC MATERIAL ICON SAFE: no frame for item={}", item_name);
                                                                    }
                                                                }

// BTC_CLOSE_MENU_AFTER_MATERIAL_SELECT
                                                                // Weapon/material selected: close menu/submenu completely so gameplay touches can spawn/use it.
                                                                {
                                                                    let set_pos_sel4 = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                                    let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };

                                                                    // Hide current submenu replacement visuals.
                                                                    if let Ok(bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                                                        for bits_s in bits_csv.split(',') {
                                                                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if bits >= 0x10000000 {
                                                                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel4, off));
                                                                                }
                                                                            }
                                                                        }
                                                                    }

                                                                    // Hide selected-icon preview too; it was only proof-of-selection.
                                                                    if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ICON_BITS") {
                                                                        if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                            if bits >= 0x10000000 {
                                                                                let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                let _: () = msg_send_no_type_checking(env, (node, set_pos_sel4, off));
                                                                            }
                                                                        }
                                                                    }

                                                                    // Hide old main menu overlay sprites if they still exist.
                                                                    for (key, bits_s) in std::env::vars() {
                                                                        if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                                                                            || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                                                                        {
                                                                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if bits >= 0x10000000 {
                                                                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel4, off));
                                                                                }
                                                                            }
                                                                        }
                                                                    }

                                                                    // Clear menu/submenu state so gameplay touches are no longer swallowed.
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_ICON_OVERLAY_SUPPRESS_LOGGED");
                                                                    std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");

                                                                    // Keep chosen material stored for the gameplay/spawn path.
                                                                    std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ID", material_id.to_string());
                                                                    std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM", item_name.to_string());
                                                                }

                                                                // BTC_FINAL_SELECT_AND_CLOSE_MENU
                                                                // Clean weapon/material selection:
                                                                // - store selected material
                                                                // - show a safe selected icon
                                                                // - hide submenu/menu overlay art including label-only leftovers
                                                                // - clear menu state so gameplay touches work
                                                                {
                                                                    env.mem.write((gl + 356u32).cast(), material_id);

                                                                    std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ID", material_id.to_string());
                                                                    std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM", item_name.to_string());

                                                                    // BTC_SELECT_SPAWN_STATE_READY
                                                                    // Save true GameLayer and close/disable the custom menu overlay after select.
                                                                    std::env::set_var("MEGAHLE_BTC_TRUE_GAMELAYER_BITS", format!("{:08x}", gl.to_bits()));

                                                                    // BTC_SELECT_CLOSE_MENU_AFTER_MATERIAL_SELECT
                                                                    // Weapon selected: commit the material, then close submenu + main menu.
                                                                    std::env::remove_var("MEGAHLE_BTC_CUSTOM_MENU_DISABLED_AFTER_SELECT"); // BTC select-close: do not permanently disable menu patches
                                                                    std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                                                    std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");
                                                                    let btc_hide_sub_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                                    let btc_hide_sub_off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                                    let _: () = msg_send_no_type_checking(env, (sub, btc_hide_sub_sel, btc_hide_sub_off));
                                                                    log!(
                                                                        "BTC MATERIAL SELECT HIDE REAL SUBMENU NODE: page={} item={} sub={:?}",
                                                                        active_label,
                                                                        item_name,
                                                                        sub
                                                                    );

                                                                    log!(
                                                                        "BTC MATERIAL SELECT CLOSE MENU: page={} item={} id={} GameLayer={:?}",
                                                                        active_label,
                                                                        item_name,
                                                                        material_id,
                                                                        gl
                                                                    );
                                                                    // BTC_CLOSE_BOTH_MENUS_AFTER_MATERIAL_SELECT
                                                                    // Close the HLE submenu overlay AND the real remembered GameMenuMain.
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                    std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");

                                                                    if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                                                        if let Ok(menu_bits) = u32::from_str_radix(menu_s.trim().trim_start_matches("0x"), 16) {
                                                                            if menu_bits >= 0x10000000 {
                                                                                let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                                                                let close_menu_sel = env.objc.register_host_selector("closeMenu".to_string(), &mut env.mem);
                                                                                let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);

                                                                                let closed_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(480.0);
                                                                                let closed_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                                                let closed_pos = crate::frameworks::core_graphics::CGPoint { x: closed_x, y: closed_y };
                                                                                let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                                                let button_pos = crate::frameworks::core_graphics::CGPoint {
                                                                                    x: std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(455.0),
                                                                                    y: std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(300.0),
                                                                                };

                                                                                let _: () = msg_send_no_type_checking(env, (menu, close_menu_sel));
                                                                                let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, closed_pos));

                                                                                for child_off in [228u32, 236u32, 240u32, 244u32, 248u32] {
                                                                                    let child_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + child_off));
                                                                                    if child_bits >= 0x10000000 {
                                                                                        let child: id = crate::mem::MutPtr::from_bits(child_bits);
                                                                                        let _: () = msg_send_no_type_checking(env, (child, set_pos_sel, off));
                                                                                    }
                                                                                }

                                                                                let button_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 232));
                                                                                if button_bits >= 0x10000000 {
                                                                                    let button: id = crate::mem::MutPtr::from_bits(button_bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (button, set_pos_sel, button_pos));
                                                                                }

                                                                                std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED", "1");
                                                                                log!("BTC MATERIAL SELECT CLOSED BOTH MENUS: item={} id={} menu={:?} pos=({}, {})", item_name, material_id, menu, closed_x, closed_y);
                                                                            } else {
                                                                                log!("BTC MATERIAL SELECT CLOSED BOTH MENUS: bad menu bits {}", menu_s);
                                                                            }
                                                                        }
                                                                    } else {
                                                                        log!("BTC MATERIAL SELECT CLOSED BOTH MENUS: no remembered GameMenuMain");
                                                                    }

                                                                    // Queue real GameLayer material selection outside this submenu touch callback.
                                                                    // Calling real selector inside the menu touch path was what caused kickback/dirty state.
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ID", material_id.to_string());
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_ITEM", (*item_name).to_string());
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_REAL_SET_MATERIAL_DELAY", "2");
                                                                    if std::env::var("MEGAHLE_BTC_DEFER_REFRESH_AFTER_MATERIAL_SELECT").is_ok() {
                                                                        // Wait until setSelectedMaterial/displaySelectedMaterial/activateRefreshButton has run.
                                                                    log!("BTC DRAG REALFIX: not scheduling refresh tap");
                                                                    }

                                                                    let set_pos_sel4 = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                                    let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };

                                                                    // Safe selected-weapon indicator. No real selector calls, no guessed GameLayer ivar writes.
                                                                    if std::env::var("MEGAHLE_BTC_FORCE_SELECTED_MATERIAL_ICON").is_ok() {
                                                                        if let Ok(old_bits_s) = std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ICON_BITS") {
                                                                            if let Ok(old_bits) = u32::from_str_radix(old_bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if old_bits >= 0x10000000 {
                                                                                    let old_icon: id = crate::mem::MutPtr::from_bits(old_bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (old_icon, set_pos_sel4, off));
                                                                                }
                                                                            }
                                                                        }

                                                                        let frame_for_item: Option<&'static str> = match *item_name {
                                                                            "uzi" => Some("Icon_uzi.png"),
                                                                            "shotgun" => Some("Icon_shotgun.png"),
                                                                            "rifle" => Some("Icon_rifle.png"),
                                                                            "colt" => Some("Icon_colt.png"),
                                                                            "dinamite" => Some("Icon_dinamite.png"),
                                                                            "grenade" => Some("Icon_grenade.png"),
                                                                            "rocket" => Some("Icon_rocket.png"),
                                                                            "c4" => Some("Icon_c4.png"),
                                                                            "baseball" => Some("Icon_baseball.png"),
                                                                            "oscar" => Some("Icon_oscar.png"),
                                                                            "water" => Some("Icon_water.png"),
                                                                            "smog" => Some("Icon_smog.png"),
                                                                            "fire" => Some("Icon_fire.png"),
                                                                            "burning" => Some("Icon_burning.png"),
                                                                            _ => None,
                                                                        };

                                                                        if let Some(frame_name) = frame_for_item {
                                                                            let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                                                                            let frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                                                                            let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                                                            let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                                            let frame_ns = crate::frameworks::foundation::ns_string::get_static_str(env, frame_name);
                                                                            let icon: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, frame_ns));

                                                                            if icon != nil {
                                                                                // Put selected icon near top-right gameplay UI, not in the submenu.
                                                                                let pos = crate::frameworks::core_graphics::CGPoint { x: 455.0, y: 265.0 };
                                                                                let _: () = msg_send_no_type_checking(env, (icon, set_pos_sel4, pos));
                                                                                let _: () = msg_send_no_type_checking(env, (icon, set_scale_sel, 0.80f32));
                                                                                let _: () = msg_send_no_type_checking(env, (gl, add_sel, icon, 2700i32, 427500i32));

                                                                                std::env::set_var("MEGAHLE_BTC_SELECTED_MATERIAL_ICON_BITS", format!("{:08x}", icon.to_bits()));

                                                                                // BTC_QUEUE_REMEMBERED_GAMEMENU_CLOSE_AFTER_SELECT
                                                                // Close the remembered real GameMenuMain after weapon selection.
                                                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "2");
                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                // BTC_CLOSE_REMEMBERED_GAMEMENU_AFTER_MATERIAL_SELECT_DIRECT
                                                                // Weapon selected: close the actual remembered GameMenuMain now.
                                                                // Do not call GameLayer closeMenu.
                                                                if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                                                    if let Ok(menu_bits) = u32::from_str_radix(menu_s.trim().trim_start_matches("0x"), 16) {
                                                                        if menu_bits >= 0x10000000 {
                                                                            let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                    // BTC disabled: removed dangling closeMenu/close_sel material-select call.
                                    // BTC disabled: removed dangling closeMenu/close_sel material-select call.

                                                                            std::env::remove_var("MEGAHLE_BTC_REAL_GAMEMENU_IS_OPEN");
                                                                            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                            std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                            std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                            std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");
                                                                            std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "1");

                                                                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                                            let closed_x: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(480.0);
                                                                            let closed_y: f32 = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                                            let closed_pos = crate::frameworks::core_graphics::CGPoint { x: closed_x, y: closed_y };
                                                                            let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, closed_pos));

                                                                            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_FORCED_CLOSED", "1");
                                                                            // BTC_AUTO_QUEUE_CREATE_AFTER_SELECT
                                                                // Debug/proof spawn: after selecting a weapon, queue one createMaterial
                                                                // from GameLayer update at center. This avoids menu/gameplay touch issues.
                                                                if std::env::var("MEGAHLE_BTC_AUTO_CREATE_MATERIAL_AFTER_SELECT").is_ok() {
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_X", "240");
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_Y", "160");
                                                                    std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY", "2");
                                                                    log!("BTC AUTO CREATE QUEUED AFTER SELECT: id={} item={} point=(240,160)", material_id, item_name);
                                                                }

                                                                log!("BTC MATERIAL SELECT FORCE REAL GAMEMENU POSITION CLOSE: menu={:?} pos=({}, {})", menu, closed_x, closed_y);
                                                                            log!("BTC MATERIAL SELECT CLOSE REAL GAMEMENU DIRECT: menu={:?}", menu);
                                                                        } else {
                                                                            log!("BTC MATERIAL SELECT CLOSE REAL GAMEMENU DIRECT: bad bits {}", menu_s);
                                                                        }
                                                                    }
                                                                } else {
                                                                    log!("BTC MATERIAL SELECT CLOSE REAL GAMEMENU DIRECT: no remembered menu");
                                                                }

                                                                log!("BTC QUEUE REMEMBERED GAMEMENU CLOSE AFTER SELECT");

                                                                log!("BTC MATERIAL SELECT ICON: item={} frame={} icon={:?}", item_name, frame_name, icon);
                                                                            } else {
                                                                                log!("BTC MATERIAL SELECT ICON: nil item={} frame={}", item_name, frame_name);
                                                                            }
                                                                        }
                                                                    }

                                                                    // Hide current submenu replacement visuals.
                                                                    if let Ok(bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                                                        for bits_s in bits_csv.split(',') {
                                                                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if bits >= 0x10000000 {
                                                                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel4, off));
                                                                                }
                                                                            }
                                                                        }
                                                                    }

                                                                    // Hide all menu replacement overlays, including label-only leftovers.
                                                                    for (key, bits_s) in std::env::vars() {
                                                                        if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                                                                            || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_LABEL_BITS_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_LABEL_TAG_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_TEXT_BITS_")
                                                                            || key.starts_with("MEGAHLE_BTC_MENU_TEXT_TAG_")
                                                                        {
                                                                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                                if bits >= 0x10000000 {
                                                                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel4, off));
                                                                                }
                                                                            }
                                                                        }
                                                                    }

                                                                    // Close state hard. This is the important part: no submenu lock, no menu open state.
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_PENDING_SUBMENU_VISUAL_PAGE");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS");
                                                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_LABELS_DONE");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_VISUAL_OPEN");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_VISUAL_REQUEST");
                                                                    std::env::remove_var("MEGAHLE_BTC_MENU_ICON_OVERLAY_SUPPRESS_LOGGED");
                                                                    std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");

                                                                    // Short guard so the old menu overlay code cannot redraw on the next frame.
                                                                    std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");
                                                                }

                                                                // BTC_QUEUE_MENU_CLOSE_AFTER_MATERIAL_SELECT
                                                                // Weapon selected: keep the menu fully closed after selection.
                                                                std::env::remove_var("MEGAHLE_BTC_CUSTOM_MENU_DISABLED_AFTER_SELECT"); // BTC select-close: do not permanently disable menu patches
                                                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "25");
                                                                log!("BTC MATERIAL SELECT QUEUED MENU CLOSE: id={} item={}", material_id, item_name);

                                                                log!(
                                                                    "BTC MATERIAL SELECT MAP: page={} item={} material_id={} GameLayer={:?}; selected weapon and closed menu state",
                                                                    active_label,
                                                                    item_name,
                                                                    material_id,
                                                                    gl
                                                                );
                                                                return;
                                                            }
                                                        }
                                                    }
                                                } else {
                                                    log!("BTC MATERIAL SELECT MAP: no id for page={} item={}", active_label, item_name);
                                                }
                                            }

                                                                                        log!(
                                                "BTC SUBMENU ITEM ACTION CALL: target={:?} selector={} sender={:?} sender_key={} remembered={}",
                                                sub,
                                                sel_name,
                                                sender,
                                                sender_key,
                                                remembered_sender.is_some()
                                            );
                                            let _: () = msg_send_no_type_checking(env, (sub, sel, sender));

                                            // BTC_REFORCE_MATERIAL_AFTER_REAL_SELECTOR
                                            if std::env::var("MEGAHLE_BTC_SELECT_MATERIAL_BY_NAME_MAP").is_ok()
                                                && std::env::var("MEGAHLE_BTC_LAST_MATERIAL_ID").is_ok()
                                                && (
                                                    active_label == "firearms"
                                                    || active_label == "beaters"
                                                    || active_label == "explosives"
                                                    || active_label == "liquids"
                                                    || active_label == "coldweapons"
                                                    || active_label == "vehicle"
                                                )
                                            {
                                                if let (Ok(id_s), Ok(gl_s)) = (
                                                    std::env::var("MEGAHLE_BTC_LAST_MATERIAL_ID"),
                                                    std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER"),
                                                ) {
                                                    if let (Ok(material_id), Ok(gl_bits)) = (
                                                        id_s.parse::<i32>(),
                                                        u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16),
                                                    ) {
                                                        if gl_bits >= 0x10000000 {
                                                            let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                                            env.mem.write((gl + 356u32).cast(), material_id);

                                                            let set_sel2 = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                                                            let display_sel2 = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                                                            // Do not call activateRefreshButton here: in BTC Sports it can reset/restore the cookie.

                                                            let _: () = msg_send_no_type_checking(env, (gl, set_sel2, material_id));
                                                            env.mem.write((gl + 356u32).cast(), material_id);
                                                            let _: () = msg_send_no_type_checking(env, (gl, display_sel2));

                                                            // Keep menu closed after selection; do not relock submenu overlay.
                                                            std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");

                                                            log!(
                                                                "BTC MATERIAL SELECT REFORCE: page={} material_id={} GameLayer={:?}",
                                                                active_label,
                                                                material_id,
                                                                gl
                                                            );
                                                        }
                                                    }
                                                }
                                            }
                                            return;
                                        }
                                    }
                                }
                            }
                        }

                                                // BTC_MENU_BUTTON_SECOND_TAP_CLOSE
                        // If menu/submenu is already open, tapping the menu button should close it.
                        if false && env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
                            let any_menu_open =
                                std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
                                || std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                                || std::env::var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE").is_ok()
                                || std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS").is_ok();

                            if any_menu_open {
                                let close_hit =
                                    raw_x >= 250.0 && raw_x <= 340.0
                                    && raw_y >= 410.0 && raw_y <= 480.0;

                                if close_hit {
                                    std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", "1");
                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL");
                                    std::env::remove_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS");
                                    std::env::remove_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR");
                                    std::env::remove_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED");

                                    log!("BTC MENU BUTTON CLOSE: raw=({}, {}) queued cleanup", raw_x, raw_y);
                                    return;
                                }
                            }
                        }

// BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES
                        // While a submenu/replacement page is active, do not let touches fall through
                        // to the old main menu category buttons underneath.
                        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                            && std::env::var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES").is_ok()
                            && std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
                        {
                            if std::env::var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED").is_err() {
                                std::env::set_var("MEGAHLE_BTC_CONSUME_ACTIVE_SUBMENU_TOUCHES_LOGGED", "1");
                                let label = std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").unwrap_or_default();
                                log!("BTC SUBMENU CONSUME: active submenu {} is swallowing fallthrough touches", label);
                            }
                            return;
                        }

                        // BTC_SPAWN_SELECTED_MATERIAL_ON_GAMEPLAY_TAP
                        // After selecting a material and closing the menu, gameplay taps should spawn/use it.
                        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                            && false // MEGAHLE_BTC_SPAWN_SELECTED_MATERIAL_ON_GAMEPLAY_TAP disabled: softlocks
                            && std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").is_ok()
                            && std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_err()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_err()
                        {
                            // Do not steal the top-right menu button tap.
                            let menu_x: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(455.0);
                            let menu_y: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(300.0);
                            let game_y = 320.0f32 - raw_y;
                            let dx = raw_x - menu_x;
                            let dy = game_y - menu_y;
                            let near_menu_button = (dx * dx + dy * dy).sqrt() < 55.0;

                            if !near_menu_button {
                                if let (Ok(id_s), Ok(gl_s)) = (
                                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID"),
                                    std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER"),
                                ) {
                                    if let (Ok(material_id), Ok(gl_bits)) = (
                                        id_s.parse::<i32>(),
                                        u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16),
                                    ) {
                                        if gl_bits >= 0x10000000 {
                                            let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                            // Keep GameLayer.selectedMaterialType set.
                                            env.mem.write((gl + 356u32).cast(), material_id);

                                            // Try the real game creation path.
                                            let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                                            // createMaterial: takes CGPoint, not material_id.
                                            // selectedMaterialType is already stored on GameLayer +356.
                                            let spawn_x = raw_x;
                                            let spawn_y = game_y;
                                            let spawn_pos = crate::frameworks::core_graphics::CGPoint { x: spawn_x, y: spawn_y };
                                            let _: () = msg_send_no_type_checking(env, (gl, create_sel, spawn_pos));

                                            log!(
                                                "BTC MATERIAL SPAWN TAP POINT: material_id={} item={} point=({}, {}) raw=({}, {}) GameLayer={:?}",
                                                material_id,
                                                std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                                                spawn_x,
                                                spawn_y,
                                                raw_x,
                                                raw_y,
                                                gl
                                            );

                                            return;
                                        }
                                    }
                                }
                            }
                        }

                        // BTC_SUBMENU_AFTER_UI_TOUCH_LOG
                        // Runs in the proven raw touch path, before menu/cookie/gummy returns.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_SUBMENU_AFTER_UI_TOUCH_LOG").is_ok()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                        {
                            let hit_menu_icon = |cy: f32, cx: f32, w: f32, h: f32| -> bool {
                                raw_x >= cy - w * 0.5
                                    && raw_x <= cy + w * 0.5
                                    && raw_y >= cx - h * 0.5
                                    && raw_y <= cx + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_W").ok().and_then(|v| v.parse().ok()).unwrap_or(210.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_H").ok().and_then(|v| v.parse().ok()).unwrap_or(210.0);

                            log!(
                                "BTC SUBMENU TRACE: raw={},{} materials={} background={} etc={} photo={}",
                                raw_x,
                                raw_y,
                                hit_menu_icon(222.0, 365.0, hit_w, hit_h),
                                hit_menu_icon(222.0, 445.0, hit_w, hit_h),
                                hit_menu_icon(132.0, 365.0, hit_w, hit_h),
                                hit_menu_icon(132.0, 445.0, hit_w, hit_h)
                            );

                            let action =
                                if hit_menu_icon(222.0, 365.0, hit_w, hit_h) {
                                    Some(("MaterialGroupsSubMenu", "materials", 424810i32))
                                } else if hit_menu_icon(222.0, 445.0, hit_w, hit_h) {
                                    Some(("BackgroundSubMenu", "background", 424811i32))
                                } else if hit_menu_icon(132.0, 365.0, hit_w, hit_h) {
                                    Some(("EtcSubMenu", "etc", 424812i32))
                                } else if hit_menu_icon(132.0, 445.0, hit_w, hit_h) {
                                    Some(("PhotoSubMenu", "photo", 424813i32))
                                } else {
                                    None
                                };

                            if let Some((class_name, label, tag)) = action {
                                let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                        let cls = env.objc.get_known_class(class_name, &mut env.mem);
                                        let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                        let sub: id = msg_send_no_type_checking(env, (cls, node_sel));

                                        if sub != nil {
                                            let pos = crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 };
                                            let _: () = msg_send_no_type_checking(env, (sub, set_pos_sel, pos));
                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, sub, 45000i32, tag));

                                            if class_name == "MaterialsSubMenu" || class_name == "BackgroundSubMenu" {
                                                let load_bg_sel = env.objc.register_host_selector("loadBackground".to_string(), &mut env.mem);
                                                let _: () = msg_send_no_type_checking(env, (sub, load_bg_sel));
                                            }

                                            // BTC_SUBMENU_CALL_REAL_LOADMENU
                                            // Binary report shows MaterialsSubMenu/BackgroundSubMenu have real loadMenu methods.
                                            // Call it after init/loadBackground so the real button ivars/menu get created.
                                            if std::env::var("MEGAHLE_BTC_SUBMENU_CALL_LOADMENU").is_ok()
                                                && (label == "materials" || label == "background")
                                            {
                                                let load_menu_sel = env.objc.register_host_selector("loadMenu".to_string(), &mut env.mem);
                                                let _: () = msg_send_no_type_checking(env, (sub, load_menu_sel));
                                                log!("BTC SUBMENU REAL: called loadMenu on {} {:?}", label, sub);
                                            }

                                            // BTC_BINARY_SUBMENU_VISUAL_GRID
                                            std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL", label);
                                            std::env::set_var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY", "1");

                                            if std::env::var("MEGAHLE_BTC_SUBMENU_BINARY_VISUALS").is_ok() {
                                                let set_pos_cleanup_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                let offscreen_cleanup_pos = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                                                if let Ok(old_bits_csv) = std::env::var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS") {
                                                    for old_bits_s in old_bits_csv.split(',') {
                                                        let old_bits_s = old_bits_s.trim().trim_start_matches("0x");
                                                        if let Ok(old_bits) = u32::from_str_radix(old_bits_s, 16) {
                                                            if old_bits >= 0x10000000 {
                                                                let old_node: id = crate::mem::MutPtr::from_bits(old_bits);
                                                                let _: () = msg_send_no_type_checking(env, (old_node, set_pos_cleanup_sel, offscreen_cleanup_pos));
                                                            }
                                                        }
                                                    }
                                                    log!("BTC SUBMENU BINARY VISUAL: moved old submenu visuals offscreen");
                                                }
                                                let mut btc_submenu_new_visual_bits: Vec<String> = Vec::new();

                                                // BTC_HIDE_MAIN_MENU_WHILE_SUBMENU
                                                // Actually replace the main menu page:
                                                // hide the real GameMenuMain ivars using MEGAHLE_BTC_REAL_GAMEMENU_BITS,
                                                // and hide the visual-only icon overlay sprites too.
                                                if std::env::var("MEGAHLE_BTC_REPLACE_MAINMENU_WITH_SUBMENU").is_ok() {
                                                    let set_pos_hide_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                    let offscreen_menu_pos = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };

                                                    if let Ok(menu_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                                        if let Ok(menu_bits) = u32::from_str_radix(menu_s.trim().trim_start_matches("0x"), 16) {
                                                            if menu_bits >= 0x10000000 {
                                                                let menu: id = crate::mem::MutPtr::from_bits(menu_bits);

                                                                // GameMenuMain ivars:
                                                                // +228 background/MenuPanel, +232 menuButton,
                                                                // +236 materials, +240 photo, +244 etc, +248 background.
                                                                for off in [228u32, 232, 236, 240, 244, 248] {
                                                                    let node: id = env.mem.read((menu + off).cast().cast_const());
                                                                    if node != nil {
                                                                        let _: () = msg_send_no_type_checking(env, (node, set_pos_hide_sel, offscreen_menu_pos));
                                                                    }
                                                                }

                                                                log!("BTC SUBMENU REPLACE: moved real GameMenuMain nodes offscreen menu={:?}", menu);
                                                            }
                                                        }
                                                    } else {
                                                        log!("BTC SUBMENU REPLACE: MEGAHLE_BTC_REAL_GAMEMENU_BITS missing");
                                                    }

                                                    // Hide every visual-only menu/category overlay sprite.
                                                    // These keys are usually numeric tag keys, not names like "materials".
                                                    for (key, bits_s) in std::env::vars() {
                                                        if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                                                            || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                                                            || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                                                        {
                                                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                                                if bits >= 0x10000000 {
                                                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_hide_sel, offscreen_menu_pos));
                                                                    log!("BTC SUBMENU REPLACE: hid overlay sprite {}", key);
                                                                }
                                                            }
                                                        }
                                                    }
                                                }

                                                                                                let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                                                let frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                                                let set_pos_sel2 = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                let set_scale_sel2 = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                                let add_sel2 = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                let gl_opt: Option<id> = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS").ok()
                                                    .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok())
                                                    .and_then(|bits| if bits >= 0x10000000 { Some(crate::mem::MutPtr::from_bits(bits)) } else { None })
                                                    .or_else(|| {
                                                        std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER").ok()
                                                            .and_then(|s| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok())
                                                            .and_then(|bits| if bits >= 0x10000000 { Some(crate::mem::MutPtr::from_bits(bits)) } else { None })
                                                    });

                                                if let Some(gl) = gl_opt {
                                                    let panel_frame = std::env::var("MEGAHLE_BTC_SUBMENU_PANEL_FRAME")
                                                        .unwrap_or_else(|_| "MenuBackground_olympic.png".to_string());
                                                    let panel_frame_static: &'static str = Box::leak(panel_frame.clone().into_boxed_str());
                                                    let panel_ns = crate::frameworks::foundation::ns_string::get_static_str(env, panel_frame_static);
                                                    let panel: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, panel_ns));

                                                    if panel != nil {
                                                        let panel_pos = crate::frameworks::core_graphics::CGPoint { x: 405.0, y: 170.0 };
                                                        let _: () = msg_send_no_type_checking(env, (panel, set_pos_sel2, panel_pos));
                                                        let _: () = msg_send_no_type_checking(env, (panel, set_scale_sel2, 1.0f32));
                                                        let _: () = msg_send_no_type_checking(env, (gl, add_sel2, panel, 2500i32, 425000i32));
                                                        btc_submenu_new_visual_bits.push(format!("{:08x}", panel.to_bits()));
                                                        log!("BTC SUBMENU BINARY VISUAL: panel {} for {}", panel_frame, label);
                                                    } else {
                                                        log!("BTC SUBMENU BINARY VISUAL: panel nil {}", panel_frame);
                                                    }

                                                    let entries: &[(&str, &str, f32, f32, f32)] = match label {
                                                        "materials" => &[
                                                            // MaterialGroupsSubMenu page 1, replacing the main menu panel.
                                                            ("Icon_uzi.png",       "firearms",   335.0, 225.0, 1.25),
                                                            ("Icon_baseball.png",  "beaters",    475.0, 225.0, 1.25),
                                                            ("Icon_dinamite.png",  "explosives", 335.0, 135.0, 1.25),
                                                            ("Icon_water.png",     "liquids",    475.0, 135.0, 1.25),
                                                            ("nextArrow.png",      "next",       405.0,  95.0, 1.00),
                                                            ("backArrow.png",      "back",       275.0, 255.0, 1.00),
                                                        ],
                                                        "materials2" => &[
                                                            ("Icon_colt.png",         "coldweapons", 335.0, 225.0, 1.25),
                                                            ("Icon_runningtrack.png", "vehicle",     475.0, 225.0, 1.00),
                                                            ("backArrow.png",         "back",        405.0,  95.0, 1.00),
                                                        ],
                                                        "background" => &[
                                                            ("Icon_box_olympic.png",     "box",          315.0, 225.0, 1.0),
                                                            ("Icon_theatre.png",         "theatre",      385.0, 225.0, 1.0),
                                                            ("Icon_street.png",          "street",       455.0, 225.0, 1.0),
                                                            ("Icon_space.png",           "space",        525.0, 225.0, 1.0),
                                                            ("Icon_laboratory.png",      "laboratory",   315.0, 155.0, 1.0),
                                                            ("Icon_arena.png",           "arena",        385.0, 155.0, 1.0),
                                                            ("Icon_ring.png",            "ring",         455.0, 155.0, 1.0),
                                                            ("Icon_runningtrack.png",    "runningtrack", 525.0, 155.0, 1.0),
                                                        ],
                                                        "etc" => &[
                                                            ("twitter.png",        "twitter",    335.0, 215.0, 1.0),
                                                            ("facebook.png",       "facebook",   405.0, 215.0, 1.0),
                                                            ("SoundOn.png",        "sound",      475.0, 215.0, 1.0),
                                                            ("BloodOn.png",        "blood",      335.0, 145.0, 1.0),
                                                            ("extramoneyicon.png", "extramoney", 405.0, 145.0, 1.0),
                                                        ],
                                                        "photo" => &[
                                                            ("Icon_screenshot.png",      "screenshot", 335.0, 205.0, 1.0),
                                                            ("facebook.png",             "friends",    405.0, 205.0, 1.0),
                                                            ("face-off-ikon be.png",     "face",       475.0, 205.0, 1.0),
                                                        ],
                                                        _ => &[],
                                                    };

                                                    for (idx, (frame, name, x, y, scale)) in entries.iter().enumerate() {
                                                        let frame_ns = crate::frameworks::foundation::ns_string::get_static_str(env, frame);
                                                        let spr: id = msg_send_no_type_checking(env, (sprite_cls, frame_sel, frame_ns));
                                                        if spr != nil {
                                                            let pos = crate::frameworks::core_graphics::CGPoint { x: *x, y: *y };
                                                            let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel2, pos));
                                                            let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel2, *scale));
                                                            let tag = 425100i32 + idx as i32;
                                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel2, spr, 2510i32, tag));
                                                            btc_submenu_new_visual_bits.push(format!("{:08x}", spr.to_bits()));
                                                            log!("BTC SUBMENU BINARY VISUAL: {} item {} frame {}", label, name, frame);
                                                        } else {
                                                            log!("BTC SUBMENU BINARY VISUAL: nil {} item {} frame {}", label, name, frame);
                                                        }
                                                    }
                                                    std::env::set_var("MEGAHLE_BTC_SUBMENU_VISUAL_NODE_BITS", btc_submenu_new_visual_bits.join(","));
                                                    log!("BTC SUBMENU BINARY VISUAL: tracked {} visual nodes", btc_submenu_new_visual_bits.len());
                                                }
                                            }

                                            std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS", format!("{:08x}", sub.to_bits()));
                                            log!("BTC SUBMENU OPENED: {} {} {:?}", label, class_name, sub);

                                            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                            return;
                                        }

                                        log!("BTC SUBMENU OPENED: {} class {} node nil", label, class_name);
                                    }
                                }

                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                log!("BTC SUBMENU OPENED: {} hit but no live GameLayer", label);
                                return;
                            }
                        }




                        // BTC_VISUAL_MENU_ICON_TOUCHES
                        // Raw coords are landscape-swapped here: raw_x ~= cocos_y, raw_y ~= cocos_x.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_MENU_VISUAL_ONLY").is_ok()
                            && std::env::var("MEGAHLE_BTC_MENU_VISUAL_OPEN").is_ok()
                        {
                            let menu_icon_hit = |cx: f32, cy: f32, w: f32, h: f32| -> bool {
                                raw_x >= cx - w * 0.5
                                    && raw_x <= cx + w * 0.5
                                    && raw_y >= cy - h * 0.5
                                    && raw_y <= cy + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_MENU_ICON_HIT_W")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(72.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_MENU_ICON_HIT_H")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(72.0);

                            let action =
                                if menu_icon_hit(215.0, 370.0, hit_w, hit_h) {
                                    Some("materials")
                                } else if menu_icon_hit(215.0, 440.0, hit_w, hit_h) {
                                    Some("background")
                                } else if menu_icon_hit(135.0, 370.0, hit_w, hit_h) {
                                    Some("etc")
                                } else if menu_icon_hit(135.0, 440.0, hit_w, hit_h) {
                                    Some("photo")
                                } else {
                                    None
                                };

                            if let Some(action) = action {
                                std::env::set_var("MEGAHLE_BTC_MENU_LAST_ACTION", action);
                                log!("BTC VISUAL MENU TOUCH: {}", action);
                                return;
                            }
                        }


                        // BTC_REAL_MENU_ICON_IVAR_CLICKS
                        // Click the actual GameMenuMain CCMenuItem ivars after the real menu is open.
                        // Raw coords are swapped in landscape: raw_x ~= cocos_y, raw_y ~= cocos_x.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_CLICKS").is_ok()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                        {
                            let hit_menu_icon = |cy: f32, cx: f32, w: f32, h: f32| -> bool {
                                raw_x >= cy - w * 0.5
                                    && raw_x <= cy + w * 0.5
                                    && raw_y >= cx - h * 0.5
                                    && raw_y <= cx + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_HIT_W")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(100.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_HIT_H")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(100.0);

                            // Instead of hardcoded hit checks, query button positions
                            let menu_buttons = [
                                (236u32, "materialsButtonTapped:", "materials"),
                                (248u32, "backgroundButtonTapped:", "background"),
                                (244u32, "etcButtonTapped:", "etc"),
                                (240u32, "photoButtonTapped:", "photo"),
                            ];
                            
                            let mut action = None;
                            
                            if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                if let Ok(menu_bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                    let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];
                                    
                                    // Query actual button positions instead of hardcoding them
                                    for (ivar_off, sel_name, label) in menu_buttons.iter() {
                                        let button_ptr_bits: u32 = env.mem.read(
                                            crate::mem::ConstPtr::<u32>::from_bits(menu_bits + ivar_off)
                                        );
                                        
                                        if button_ptr_bits >= 0x10000000 {
                                            let button: id = crate::mem::MutPtr::from_bits(button_ptr_bits);
                                            
                                            // Get button's actual position
                                            let pos_sel = env.objc.register_host_selector("position".to_string(), &mut env.mem);
                                            let pos: crate::frameworks::core_graphics::CGPoint = msg_send_no_type_checking(env, (button, pos_sel));
                                            
                                            // Get button's content size
                                            let size_sel = env.objc.register_host_selector("contentSize".to_string(), &mut env.mem);
                                            let size: crate::frameworks::core_graphics::CGSize = msg_send_no_type_checking(env, (button, size_sel));
                                            
                                            // Check if touch is within button bounds
                                            let left = pos.x - size.width * 0.5;
                                            let right = pos.x + size.width * 0.5;
                                            let bottom = pos.y - size.height * 0.5;
                                            let top = pos.y + size.height * 0.5;
                                            
                                            if raw_x >= left && raw_x <= right && raw_y >= bottom && raw_y <= top {
                                                action = Some((*sel_name, *ivar_off, *label));
                                                {
                                                    let btc_log_pos_x = pos.x;
                                                    let btc_log_pos_y = pos.y;
                                                    let btc_log_size_w = size.width;
                                                    let btc_log_size_h = size.height;
                                                    log!("BTC BUTTON HIT: {} at pos=({:.1},{:.1}) size=({:.1}x{:.1}) touch=({:.1},{:.1})",
                                                        label, btc_log_pos_x, btc_log_pos_y, btc_log_size_w, btc_log_size_h, raw_x, raw_y);
                                                }
                                                break;
                                            }
                                        }
                                    }
                                    
                                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                }
                            }
                            
                            if let Some((sel_name, ivar_off, label)) = action {
                                if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                    if let Ok(menu_bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                        let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                        let sender_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + ivar_off));
                                        let sender: id = if sender_bits >= 0x10000000 {
                                            crate::mem::MutPtr::from_bits(sender_bits)
                                        } else {
                                            nil
                                        };
                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                                        
                                        if std::env::var("MEGAHLE_BTC_SUBMENU_FALLBACK").is_ok() {
                                            let submenu_class = match label {
                                                "materials" => Some("MaterialsSubMenu"),
                                                "background" => Some("BackgroundSubMenu"),
                                                "etc" => Some("EtcSubMenu"),
                                                "photo" => Some("PhotoSubMenu"),
                                                _ => None,
                                            };

                                            if let Some(class_name) = submenu_class {
                                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                                        let cls = env.objc.get_known_class(class_name, &mut env.mem);
                                                        let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                                        // removed setZOrder path; these BTC menu nodes do not respond to it
                                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                        let sub: id = msg_send_no_type_checking(env, (cls, node_sel));
                                                        if sub != nil {
                                                            let pos = crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 };
                                                            let _: () = msg_send_no_type_checking(env, (sub, set_pos_sel, pos));
                                                            let _: () = msg_send_no_type_checking(env, (sub, set_scale_sel, 1.0f32));
                                                            // removed setZOrder path; these BTC menu nodes do not respond to it
                                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, sub, 33000i32, 424800i32));
                                                            std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS", format!("{:08x}", sub.to_bits()));

                                                            log!("BTC SUBMENU FALLBACK: opened {} {:?}", class_name, sub);
                                                        } else {
                                                            log!("BTC SUBMENU FALLBACK: {} node returned nil", class_name);
                                                        }
                                                    }
                                                }
                                            }
                                        }

                                        log!("BTC REAL MENU ICON CLICK: {} sender=0x{:08x}", label, sender_bits);
                                        return;
                                    }
                                }

                                log!("BTC REAL MENU ICON CLICK: {} hit but no menu bits", label);
                                return;
                            }
                        }


                        // BTC_REAL_MENU_VERTICAL_ICON_CLICKS
                        // Click the real GameMenuMain button ivars even if their icon sprites are visually broken.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_CLICKS").is_ok()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                        {
                            let hit_menu_icon = |cy: f32, cx: f32, w: f32, h: f32| -> bool {
                                raw_x >= cy - w * 0.5
                                    && raw_x <= cy + w * 0.5
                                    && raw_y >= cx - h * 0.5
                                    && raw_y <= cx + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_HIT_W").ok().and_then(|v| v.parse().ok()).unwrap_or(130.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_HIT_H").ok().and_then(|v| v.parse().ok()).unwrap_or(130.0);

                            let action =
                                if hit_menu_icon(222.0, 365.0, hit_w, hit_h) {
                                    Some(("materialsButtonTapped:", 236u32, "materials"))
                                } else if hit_menu_icon(222.0, 445.0, hit_w, hit_h) {
                                    Some(("backgroundButtonTapped:", 248u32, "background"))
                                } else if hit_menu_icon(132.0, 365.0, hit_w, hit_h) {
                                    Some(("etcButtonTapped:", 244u32, "etc"))
                                } else if hit_menu_icon(132.0, 445.0, hit_w, hit_h) {
                                    Some(("photoButtonTapped:", 240u32, "photo"))
                                } else {
                                    None
                                };

                            if let Some((sel_name, ivar_off, label)) = action {
                                if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                    if let Ok(menu_bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                        let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                        let menu: id = crate::mem::MutPtr::from_bits(menu_bits);
                                        let sender_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + ivar_off));
                                        let sender: id = if sender_bits >= 0x10000000 {
                                            crate::mem::MutPtr::from_bits(sender_bits)
                                        } else {
                                            nil
                                        };

                                        let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                        let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                        let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);
                                        let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                        if engine != nil {
                                            let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "button.aiff".to_string());
                                            let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                        }

                                        let sel = env.objc.register_host_selector(sel_name.to_string(), &mut env.mem);
                                        let _: () = msg_send_no_type_checking(env, (menu, sel, sender));

                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                        log!("BTC REAL MENU ICON CLICK: {} sender=0x{:08x}", label, sender_bits);
                                        return;
                                    }
                                }

                                log!("BTC REAL MENU ICON CLICK: {} hit but no menu bits", label);
                                return;
                            }
                        }


                        // BTC_SUBMENU_CLICKS_ONLY
                        // Opens real submenu classes from real/open menu screen coordinates.
                        // This does not touch drag, skin, money, or menu animation.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_SUBMENU_CLICKS_ONLY").is_ok()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                        {
                            // Raw coords are swapped in landscape: raw_x ~= cocos_y, raw_y ~= cocos_x.
                            let hit_menu_icon = |cy: f32, cx: f32, w: f32, h: f32| -> bool {
                                raw_x >= cy - w * 0.5
                                    && raw_x <= cy + w * 0.5
                                    && raw_y >= cx - h * 0.5
                                    && raw_y <= cx + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_W")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(130.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_H")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(130.0);

                            let action =
                                if hit_menu_icon(222.0, 365.0, hit_w, hit_h) {
                                    Some(("MaterialsSubMenu", "materials", 424810i32))
                                } else if hit_menu_icon(222.0, 445.0, hit_w, hit_h) {
                                    Some(("BackgroundSubMenu", "background", 424811i32))
                                } else if hit_menu_icon(132.0, 365.0, hit_w, hit_h) {
                                    Some(("EtcSubMenu", "etc", 424812i32))
                                } else if hit_menu_icon(132.0, 445.0, hit_w, hit_h) {
                                    Some(("PhotoSubMenu", "photo", 424813i32))
                                } else {
                                    None
                                };

                            if let Some((class_name, label, tag)) = action {
                                let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                        let cls = env.objc.get_known_class(class_name, &mut env.mem);
                                        let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                        let sub: id = msg_send_no_type_checking(env, (cls, node_sel));

                                        if sub != nil {
                                            let pos = crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 };
                                            let _: () = msg_send_no_type_checking(env, (sub, set_pos_sel, pos));
                                            let _: () = msg_send_no_type_checking(env, (sub, set_scale_sel, 1.0f32));
                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, sub, 45000i32, tag));

                                            // MaterialsSubMenu and BackgroundSubMenu have loadBackground in the binary.
                                            if class_name == "MaterialsSubMenu" || class_name == "BackgroundSubMenu" {
                                                let load_bg_sel = env.objc.register_host_selector("loadBackground".to_string(), &mut env.mem);
                                                let _: () = msg_send_no_type_checking(env, (sub, load_bg_sel));
                                            }

                                            std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS", format!("{:08x}", sub.to_bits()));
                                            log!("BTC SUBMENU CLICKS ONLY: opened {} {} {:?}", label, class_name, sub);

                                            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                            return;
                                        } else {
                                            log!("BTC SUBMENU CLICKS ONLY: {} node returned nil", class_name);
                                        }
                                    }
                                }

                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                log!("BTC SUBMENU CLICKS ONLY: {} hit but no live GameLayer/submenu", label);
                                return;
                            }
                        }


                        // BTC_SUBMENU_HIGH_PRIORITY
                        // Must run before menu/cookie/gummy hit branches, because those can return first.
                        if btc_sel_name == "touchesEnded:withEvent:"
                            && std::env::var("MEGAHLE_BTC_SUBMENU_HIGH_PRIORITY").is_ok()
                            && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok()
                        {
                            // raw_x ~= cocos Y, raw_y ~= cocos X in this landscape setup.
                            let hit_menu_icon = |cy: f32, cx: f32, w: f32, h: f32| -> bool {
                                raw_x >= cy - w * 0.5
                                    && raw_x <= cy + w * 0.5
                                    && raw_y >= cx - h * 0.5
                                    && raw_y <= cx + h * 0.5
                            };

                            let hit_w: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_W")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(170.0);
                            let hit_h: f32 = std::env::var("MEGAHLE_BTC_SUBMENU_HIT_H")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(170.0);

                            let action =
                                if hit_menu_icon(222.0, 365.0, hit_w, hit_h) {
                                    Some(("MaterialsSubMenu", "materials", 424810i32))
                                } else if hit_menu_icon(222.0, 445.0, hit_w, hit_h) {
                                    Some(("BackgroundSubMenu", "background", 424811i32))
                                } else if hit_menu_icon(132.0, 365.0, hit_w, hit_h) {
                                    Some(("EtcSubMenu", "etc", 424812i32))
                                } else if hit_menu_icon(132.0, 445.0, hit_w, hit_h) {
                                    Some(("PhotoSubMenu", "photo", 424813i32))
                                } else {
                                    None
                                };

                            if let Some((class_name, label, tag)) = action {
                                let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);
                                let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                if engine != nil {
                                    let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "button.aiff".to_string());
                                    let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                }

                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                        let cls = env.objc.get_known_class(class_name, &mut env.mem);
                                        let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                        let sub: id = msg_send_no_type_checking(env, (cls, node_sel));

                                        if sub != nil {
                                            let pos = crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 };
                                            let _: () = msg_send_no_type_checking(env, (sub, set_pos_sel, pos));
                                            let _: () = msg_send_no_type_checking(env, (sub, set_scale_sel, 1.0f32));
                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, sub, 45000i32, tag));

                                            if class_name == "MaterialsSubMenu" || class_name == "BackgroundSubMenu" {
                                                let load_bg_sel = env.objc.register_host_selector("loadBackground".to_string(), &mut env.mem);
                                                let _: () = msg_send_no_type_checking(env, (sub, load_bg_sel));
                                            }

                                            std::env::set_var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS", format!("{:08x}", sub.to_bits()));
                                            log!("BTC SUBMENU HIGH PRIORITY: opened {} {} {:?}", label, class_name, sub);

                                            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                            return;
                                        } else {
                                            log!("BTC SUBMENU HIGH PRIORITY: {} node returned nil", class_name);
                                        }
                                    }
                                }

                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                log!("BTC SUBMENU HIGH PRIORITY: {} hit but failed to open", label);
                                return;
                            }
                        }

                        if btc_sel_name == "touchesEnded:withEvent:" {
                            if hit(menu_x, menu_y, bw, bh) {
                                // BTC_REAL_MENU_VERTICAL_TOGGLE
                                // Use real GameMenuMain ivars, but force the missing vertical animation result.
                                if std::env::var("MEGAHLE_BTC_REAL_MENU_VERTICAL").is_ok() {
                                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                    let mut menu: id = nil;

                                    if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                        if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                            let menu_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(gl_bits + 232));
                                            if menu_bits >= 0x10000000 {
                                                menu = crate::mem::MutPtr::from_bits(menu_bits);
                                            }
                                        }
                                    }

                                    if menu != nil {
                                        let menu_button_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 232));
                                        let sender: id = if menu_button_bits >= 0x10000000 {
                                            crate::mem::MutPtr::from_bits(menu_button_bits)
                                        } else {
                                            nil
                                        };

                                        let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                        let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                        let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);

                                        let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                        if engine != nil {
                                            let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "button.aiff".to_string());
                                            let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                            log!("BTC REAL MENU VERTICAL: played button.aiff");
                                        }

                                        let tapped_sel = env.objc.register_host_selector("menuButtonTapped:".to_string(), &mut env.mem);
                                        let _: () = msg_send_no_type_checking(env, (menu, tapped_sel, sender));

                                        std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", menu.to_bits()));
                                        std::env::set_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME", "0");

                                        if std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok() {
                                            std::env::set_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR", "close");
                                            log!("BTC REAL MENU VERTICAL: queued close {:?}", menu);
                                        } else {
                                            std::env::set_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR", "open");
                                            log!("BTC REAL MENU VERTICAL: queued open {:?}", menu);
                                        }

                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                        return;
                                    } else {
                                        log!("BTC REAL MENU VERTICAL: menu hit but GameLayer.gameMenuMain is nil");
                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                        return;
                                    }
                                }
                                // BTC_REAL_MENU_IVAR_SENDER
                                // Binary-derived menu call:
                                // GameLayer +232 = gameMenuMain
                                // GameMenuMain +232 = menuButton
                                // Call menuButtonTapped: with the real menuButton sender.
                                if std::env::var("MEGAHLE_BTC_USE_REAL_MENU_IVAR_SENDER").is_ok() {
                                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                    let mut menu: id = nil;

                                    if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                        if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                            // GameLayer +232 = gameMenuMain
                                            let existing_menu_bits: u32 = env.mem.read(
                                                crate::mem::ConstPtr::<u32>::from_bits(gl_bits + 232)
                                            );

                                            if existing_menu_bits >= 0x10000000 {
                                                menu = crate::mem::MutPtr::from_bits(existing_menu_bits);
                                                log!("BTC REAL MENU IVAR: using GameLayer.gameMenuMain {:?}", menu);
                                            }

                                            if menu == nil {
                                                let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                                                let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                                let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                                let new_menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                                                if new_menu != nil {
                                                    let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                                    let _: () = msg_send_no_type_checking(env, (gl, add_sel, new_menu, 30000i32, 424500i32));

                                                    // Store it where the binary expects it.
                                                    env.mem.write(
                                                        crate::mem::MutPtr::<u32>::from_bits(gl_bits + 232),
                                                        new_menu.to_bits()
                                                    );

                                                    menu = new_menu;
                                                    log!("BTC REAL MENU IVAR: created/stored GameLayer.gameMenuMain {:?}", menu);
                                                }
                                            }
                                        }
                                    }

                                    if menu != nil {
                                        // GameMenuMain ivars from binary:
                                        // +228 background, +232 menuButton, +236 materialsButton,
                                        // +240 photoButton, +244 etcButton, +248 backgroundButton.
                                        let bg_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 228));
                                        let menu_button_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 232));
                                        let materials_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 236));
                                        let photo_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 240));
                                        let etc_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 244));
                                        let background_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu.to_bits() + 248));

                                        log!(
                                            "BTC REAL MENU IVAR: menu={:?} bg=0x{:08x} menuButton=0x{:08x} materials=0x{:08x} photo=0x{:08x} etc=0x{:08x} background=0x{:08x}",
                                            menu,
                                            bg_bits,
                                            menu_button_bits,
                                            materials_bits,
                                            photo_bits,
                                            etc_bits,
                                            background_bits
                                        );

                                        let sender: id = if menu_button_bits >= 0x10000000 {
                                            crate::mem::MutPtr::from_bits(menu_button_bits)
                                        } else {
                                            nil
                                        };

                                        let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                        let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                        let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);

                                        let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                        if engine != nil {
                                            let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "button.aiff".to_string());
                                            let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                            log!("BTC REAL MENU IVAR: played button.aiff");
                                        }

                                        let tapped_sel = env.objc.register_host_selector("menuButtonTapped:".to_string(), &mut env.mem);
                                        let _: () = msg_send_no_type_checking(env, (menu, tapped_sel, sender));

                                        
                                        if std::env::var("MEGAHLE_BTC_FORCE_REAL_MENU_IVAR_OPEN").is_ok() {
                                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                            let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                            let stop_actions_sel = env.objc.register_host_selector("stopAllActions".to_string(), &mut env.mem);

                                            let force_node = |env: &mut Environment, node_bits: u32, x: f32, y: f32, scale: f32, name: &str| {
                                                if node_bits >= 0x10000000 {
                                                    let node: id = crate::mem::MutPtr::from_bits(node_bits);
                                                    let _: () = msg_send_no_type_checking(env, (node, stop_actions_sel));
                                                    let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, pos));
                                                    let _: () = msg_send_no_type_checking(env, (node, set_scale_sel, scale));

                                                    log!("BTC REAL MENU FORCE OPEN: {} 0x{:08x} -> {},{} scale {}", name, node_bits, x, y, scale);
                                                } else {
                                                    log!("BTC REAL MENU FORCE OPEN: {} is nil/invalid 0x{:08x}", name, node_bits);
                                                }
                                            };

                                            let panel_x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(405.0);
                                            let panel_y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(170.0);
                                            let panel_scale: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                                            let menu_button_x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_BUTTON_OPEN_X").ok().and_then(|v| v.parse().ok()).unwrap_or(455.0);
                                            let menu_button_y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_BUTTON_OPEN_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(55.0);

                                            let icon_scale: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                                            force_node(env, bg_bits, panel_x, panel_y, panel_scale, "background/MenuPanel");
                                            force_node(env, menu_button_bits, menu_button_x, menu_button_y, 1.0, "menuButton");
                                            force_node(env, materials_bits, 365.0, 222.0, icon_scale, "materialsButton");
                                            force_node(env, background_bits, 445.0, 222.0, icon_scale, "backgroundButton");
                                            force_node(env, etc_bits, 365.0, 132.0, icon_scale, "etcButton");
                                            force_node(env, photo_bits, 445.0, 132.0, icon_scale, "photoButton");
                                        }

                                        
                                        if std::env::var("MEGAHLE_BTC_ANIMATE_REAL_MENU_IVARS").is_ok() {
                                            std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", menu.to_bits()));
                                            std::env::set_var("MEGAHLE_BTC_REAL_MENU_ANIM_FRAME", "0");
                                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                            log!("BTC REAL MENU ANIM: queued open animation for {:?}", menu);
                                        }

                                        log!("BTC UI ACTION: menu -> menuButtonTapped real sender={:?}", sender);
                                    } else {
                                        log!("BTC REAL MENU IVAR: failed, no GameMenuMain");
                                    }

                                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                    return;
                                }
                                // BTC_REAL_MENU_V2
                                // Use the original GameMenuMain behavior instead of the visual replica.
                                // It calls menuButtonTapped: and also plays button.aiff.
                                if std::env::var("MEGAHLE_BTC_USE_REAL_GAMEMENU_V2").is_ok() {
                                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                    let mut menu_opt: Option<id> = None;

                                    if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                        if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                            menu_opt = Some(crate::mem::MutPtr::from_bits(bits));
                                        }
                                    }

                                    if menu_opt.is_none() {
                                        let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                                        let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);
                                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);

                                        let menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                                        if menu != nil {
                                            if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                                if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                    let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                                    let x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                    let y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                    let scale: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                                                    let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                                    let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, pos));
                                                    let _: () = msg_send_no_type_checking(env, (menu, set_scale_sel, scale));
                                                    let _: () = msg_send_no_type_checking(env, (gl, add_sel, menu, 30000i32, 424500i32));

                                                    std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", menu.to_bits()));
                                                    menu_opt = Some(menu);

                                                    log!("BTC REAL MENU V2: created GameMenuMain {:?} at {},{} scale {}", menu, x, y, scale);
                                                }
                                            }
                                        }
                                    }

                                    if let Some(menu) = menu_opt {
                                        let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                        let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                        let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);

                                        let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                        if engine != nil {
                                            let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "button.aiff".to_string());
                                            let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                            log!("BTC REAL MENU V2: played button.aiff");
                                        }

                                        let tapped_sel = env.objc.register_host_selector("menuButtonTapped:".to_string(), &mut env.mem);
                                        let open_sel = env.objc.register_host_selector("openMenu".to_string(), &mut env.mem);

                                        let _: () = msg_send_no_type_checking(env, (menu, tapped_sel, nil));
                                        let _: () = msg_send_no_type_checking(env, (menu, open_sel));

                                        log!("BTC UI ACTION: menu -> REAL menuButtonTapped/openMenu {:?}", menu);
                                    } else {
                                        log!("BTC REAL MENU V2: menu hit but no menu object");
                                    }

                                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                    return;
                                }
                                if std::env::var("MEGAHLE_BTC_USE_REAL_GAMEMENU").is_ok() {
                                    if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS") {
                                        if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                            let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];
                                            let menu: id = crate::mem::MutPtr::from_bits(bits);
                                            let open_sel = env
                                                .objc
                                                .register_host_selector("openMenu".to_string(), &mut env.mem);
                                            let _: () = msg_send_no_type_checking(env, (menu, open_sel));
                                            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                            log!("BTC UI ACTION: menu -> REAL GameMenuMain openMenu {:?}", menu);
                                            return;
                                        }
                                    }

                                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                    let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                                    let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                    let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                    let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                    let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);
                                    let open_sel = env.objc.register_host_selector("openMenu".to_string(), &mut env.mem);

                                    let menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                                    if menu != nil {
                                        if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                            if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                                let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                                let x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                let y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                                                let scale: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                                                let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                                let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, pos));
                                                let _: () = msg_send_no_type_checking(env, (menu, set_scale_sel, scale));
                                                let _: () = msg_send_no_type_checking(env, (gl, add_sel, menu, 30000i32, 424500i32));
                                                let _: () = msg_send_no_type_checking(env, (menu, open_sel));

                                                std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", menu.to_bits()));

                                                log!("BTC UI ACTION: menu -> CREATED REAL GameMenuMain {:?} at {},{} scale {}", menu, x, y, scale);
                                            }
                                        }
                                    } else {
                                        log!("BTC UI ACTION: menu hit but GameMenuMain node returned nil");
                                    }

                                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                    return;
                                }
                                if std::env::var("MEGAHLE_BTC_MENU_VISUAL_ONLY").is_ok() {
                                    std::env::set_var("MEGAHLE_BTC_MENU_VISUAL_REQUEST", "1");
                                    log!("BTC UI ACTION: menu -> visual menu request");
                                    return;
                                }
                                let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                                let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                                let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
                                let open_sel = env.objc.register_host_selector("openMenu".to_string(), &mut env.mem);
                                let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                                let menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                                if menu != nil {
                                    if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                        if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                            let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                            let _: () = msg_send_no_type_checking(env, (gl, add_sel, menu, 30000i32, 424370i32));
                                        }
                                    }

                                    let _: () = msg_send_no_type_checking(env, (menu, open_sel));
                                    log!("BTC UI ACTION: menu -> GameMenuMain openMenu {:?}", menu);
                                } else {
                                    log!("BTC UI ACTION: menu hit but GameMenuMain node returned nil");
                                }

                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                                return;
                            }

                            if hit(cookie_x, cookie_y, bw, bh) || hit(gummy_x, gummy_y, bw, bh) {
                                let skin: i8 = if hit(gummy_x, gummy_y, bw, bh) { 1 } else { 0 };

                                if std::env::var("MEGAHLE_BTC_USE_ORIGINAL_SKIN_SYSTEM").is_err() {
                                let copy_skin_env = |src: &str, dst: &str| {
                                    if let Ok(v) = std::env::var(src) {
                                        if !v.trim().is_empty() {
                                            std::env::set_var(dst, v);
                                        }
                                    }
                                };

                                if skin == 1 {
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_HEAD_FRAME", "MEGAHLE_BTC_HEAD_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_TORSO_FRAME", "MEGAHLE_BTC_TORSO_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_LARM_FRAME", "MEGAHLE_BTC_LARM_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_RARM_FRAME", "MEGAHLE_BTC_RARM_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_LLEG_FRAME", "MEGAHLE_BTC_LLEG_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_GUMMY_RLEG_FRAME", "MEGAHLE_BTC_RLEG_FRAME");
                                } else {
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_HEAD_FRAME", "MEGAHLE_BTC_HEAD_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_TORSO_FRAME", "MEGAHLE_BTC_TORSO_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_LARM_FRAME", "MEGAHLE_BTC_LARM_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_RARM_FRAME", "MEGAHLE_BTC_RARM_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_LLEG_FRAME", "MEGAHLE_BTC_LLEG_FRAME");
                                    copy_skin_env("MEGAHLE_BTC_COOKIE_RLEG_FRAME", "MEGAHLE_BTC_RLEG_FRAME");
                                }
                                }

                                if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                                    if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                                        let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];
                                        let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                        let apply_sel = env.objc.register_host_selector("applyRagdollSkin:".to_string(), &mut env.mem);
                                        let set_head_sel = env.objc.register_host_selector("setHeadSkin".to_string(), &mut env.mem);
                                        let refresh_sel = env.objc.register_host_selector("refreshRagdoll".to_string(), &mut env.mem);

                                        let _: () = msg_send_no_type_checking(env, (gl, apply_sel, skin));
                                        let _: () = msg_send_no_type_checking(env, (gl, set_head_sel));
                                        let _: () = msg_send_no_type_checking(env, (gl, refresh_sel));

                                        log!("BTC UI ACTION: refreshRagdoll after skin {}", skin);
                                        std::env::set_var("MEGAHLE_BTC_PENDING_SKIN_REFRESH", skin.to_string());

                                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                                        std::env::set_var("MEGAHLE_BTC_CURRENT_SKIN", if skin == 1 { "gummy" } else { "cookie" });
                                        std::env::set_var("MEGAHLE_BTC_DIRECT_RAGDOLL_FRAMES_TICKS", "60");
                                        log!("BTC UI ACTION: skin button -> applyRagdollSkin {}", skin);
                                        return;
                                    }
                                }

                                log!("BTC UI ACTION: skin button hit but no live GameLayer");
                            }
                        }

                        if std::env::var("MEGAHLE_BTC_COOKIE_DRAG").is_ok() {
                            let drag_cx: f32 = std::env::var("MEGAHLE_BTC_DRAG_BOX_X").ok().and_then(|v| v.parse().ok()).unwrap_or(390.0);
                            let drag_cy: f32 = std::env::var("MEGAHLE_BTC_DRAG_BOX_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(150.0);
                            let drag_w: f32 = std::env::var("MEGAHLE_BTC_DRAG_BOX_W").ok().and_then(|v| v.parse().ok()).unwrap_or(180.0);
                            let drag_h: f32 = std::env::var("MEGAHLE_BTC_DRAG_BOX_H").ok().and_then(|v| v.parse().ok()).unwrap_or(220.0);

                            // BTC_FIXED_DRAG_COORDS
                            // Drag uses corrected gameplay coords, not raw screen coords.
                            let drag_game_x = btc_game_x;
                            let drag_game_y = btc_game_y;

                            if btc_sel_name == "touchesBegan:withEvent:" && hit(drag_cx, drag_cy, drag_w, drag_h) {
                                // BTC_RAW_GAMEPLAY_SPAWN_SELECTED_MATERIAL
                                // This is the raw gameplay touch path. The earlier spawn hook was in the UI/menu path,
                                // so arena taps never reached it after selecting a weapon.
                                if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                                    && false // MEGAHLE_BTC_SPAWN_SELECTED_MATERIAL_ON_GAMEPLAY_TAP disabled: softlocks
                                    && std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").is_ok()
                                    && std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_err()
                                    && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_err()
                                {
                                    let menu_x: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_X").ok().and_then(|v| v.parse().ok()).unwrap_or(455.0);
                                    let menu_y: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_CLOSED_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(300.0);
                                    let spawn_game_y = 320.0f32 - raw_y;

                                    let dx = raw_x - menu_x;
                                    let dy = spawn_game_y - menu_y;
                                    let near_menu_button = (dx * dx + dy * dy).sqrt() < 55.0;

                                    if !near_menu_button {
                                        if let (Ok(id_s), Ok(gl_s)) = (
                                            std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID"),
                                            std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER"),
                                        ) {
                                            if let (Ok(material_id), Ok(gl_bits)) = (
                                                id_s.parse::<i32>(),
                                                u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16),
                                            ) {
                                                if gl_bits >= 0x10000000 {
                                                    let gl: id = crate::mem::MutPtr::from_bits(gl_bits);

                                                    env.mem.write((gl + 356u32).cast(), material_id);

                                                    let create_sel = env.objc.register_host_selector("createMaterial:".to_string(), &mut env.mem);

                                                    // createMaterial: takes CGPoint, not material_id.
                                                    // selectedMaterialType is already stored on GameLayer +356.
                                                    let spawn_x = raw_x;
                                                    let spawn_y = spawn_game_y;
                                                    let spawn_pos = crate::frameworks::core_graphics::CGPoint { x: spawn_x, y: spawn_y };
                                                    let _: () = msg_send_no_type_checking(env, (gl, create_sel, spawn_pos));

                                                    log!(
                                                        "BTC RAW MATERIAL SPAWN TAP POINT: material_id={} item={} point=({}, {}) raw=({}, {}) GameLayer={:?}",
                                                        material_id,
                                                        std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                                                        spawn_x,
                                                        spawn_y,
                                                        raw_x,
                                                        raw_y,
                                                        gl
                                                    );

                                                    return;
                                                }
                                            }
                                        }
                                    }
                                }

                                std::env::set_var("MEGAHLE_BTC_DRAG_ACTIVE", "1");
                                std::env::set_var("MEGAHLE_BTC_DRAG_X", drag_game_x.to_string());
                                std::env::set_var("MEGAHLE_BTC_DRAG_Y", drag_game_y.to_string());
                                std::env::remove_var("MEGAHLE_BTC_THROW_FRAMES");
                                log!("BTC DRAG: began raw={},{} fixed={},{}", raw_x, raw_y, drag_game_x, drag_game_y);
                            }

                            if btc_sel_name == "touchesMoved:withEvent:" && std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok() {
                                std::env::set_var("MEGAHLE_BTC_DRAG_X", drag_game_x.to_string());
                                std::env::set_var("MEGAHLE_BTC_DRAG_Y", drag_game_y.to_string());
                                if std::env::var("MEGAHLE_BTC_UI_TOUCH_TRACE").is_ok() {
                                    log!("BTC DRAG: move target fixed={},{} raw={},{}", drag_game_x, drag_game_y, raw_x, raw_y);
                                }
                            }

                            if btc_sel_name == "touchesEnded:withEvent:" || btc_sel_name == "touchesCancelled:withEvent:" {
                                if std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok() {
                                    log!("BTC DRAG: ended");
                                }
                                if std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok() {
                                    std::env::set_var("MEGAHLE_BTC_THROW_FRAMES", "45");
                                }
                                std::env::remove_var("MEGAHLE_BTC_DRAG_ACTIVE");
                                std::env::remove_var("MEGAHLE_BTC_DRAG_X");
                                std::env::remove_var("MEGAHLE_BTC_DRAG_Y");
                            }
                        }
                    }
                }
            }


            // BTC_OPEN_REAL_GAMEMENU_COMPAT
            // UI only. Does not touch ragdoll/body/background.
            if std::env::var("MEGAHLE_BTC_OPEN_REAL_GAMEMENU").is_ok() {
                if btc_recv_class == "GameMenuMain"
                    && receiver != nil
                    && receiver.to_bits() >= 0x10000000
                {
                    std::env::set_var(
                        "MEGAHLE_BTC_REAL_GAMEMENU_PTR",
                        format!("{:08x}", receiver.to_bits()),
                    );
                }

                if btc_recv_class == "GameLayer"
                    && btc_sel_name == "update:"
                    && std::env::var("MEGAHLE_BTC_OPEN_REAL_GAMEMENU_DONE").is_err()
                {
                    let mut delay = std::env::var("MEGAHLE_BTC_OPEN_REAL_GAMEMENU_DELAY")
                        .ok()
                        .and_then(|v| v.parse::<i32>().ok())
                        .unwrap_or(15);

                    if delay > 0 {
                        delay -= 1;
                        std::env::set_var("MEGAHLE_BTC_OPEN_REAL_GAMEMENU_DELAY", delay.to_string());
                    } else if let Ok(ptr_s) = std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_PTR") {
                        let ptr_s = ptr_s.trim().trim_start_matches("0x");
                        if let Ok(ptr) = u32::from_str_radix(ptr_s, 16) {
                            std::env::set_var("MEGAHLE_BTC_OPEN_REAL_GAMEMENU_DONE", "1");

                            let saved_r0_r3 = [
                                env.cpu.regs()[0],
                                env.cpu.regs()[1],
                                env.cpu.regs()[2],
                                env.cpu.regs()[3],
                            ];

                            let menu = crate::objc::id::from_bits(ptr);
                            let open_sel = env
                                .objc
                                .register_host_selector("openMenu".to_string(), &mut env.mem);

                            let _: () = msg_send_no_type_checking(env, (menu, open_sel));

                            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                            log!("BTC UI ONLY: opened real GameMenuMain {:?}", menu);
                        }
                    }
                }
            }


            // BTC_BODY_MEMORY_FLOOR_COMPAT
            // Real collision is missing because the app's Box2D static floor is not being created.
            // There is no Box2D Rust bridge in MegaHLE, so clamp the guest b2Body directly.
            //
            // b2Body layout from ObjC type encoding:
            //   m_type i @ +0
            //   m_flags S @ +4
            //   padding
            //   m_islandIndex i @ +8
            //   m_xf.p.y @ +16
            //   m_sweep.c0.y @ +40
            //   m_sweep.c.y @ +48
            //   m_linearVelocity.y @ +68
            //   m_angularVelocity @ +72
            if std::env::var("MEGAHLE_BTC_BODY_MEMORY_FLOOR").is_ok()
                && btc_recv_class == "GameLayer"
                && btc_sel_name == "update:"
                && receiver != nil
                && std::env::var("MEGAHLE_BTC_BODY_MEMORY_FLOOR_IN_UPDATE").is_err()
            {
                std::env::set_var("MEGAHLE_BTC_BODY_MEMORY_FLOOR_IN_UPDATE", "1");

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let dt = f32::from_bits(env.cpu.regs()[2]);
                let update_sel = env
                    .objc
                    .register_host_selector("update:".to_string(), &mut env.mem);

                // Run the real update first, then clamp the body before the frame presents.
                let _: () = msg_send_no_type_checking(env, (receiver, update_sel, dt));

                let get_torso_body_sel = env
                    .objc
                    .register_host_selector("getTorsoBody".to_string(), &mut env.mem);

                let body_id: id = msg_send_no_type_checking(env, (receiver, get_torso_body_sel));
                let body = body_id.to_bits();

                let ptm: f32 = std::env::var("MEGAHLE_BTC_PTM_RATIO")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(32.0);

                let floor_px: f32 = std::env::var("MEGAHLE_BTC_BODY_FLOOR_Y")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(120.0);

                let floor_m: f32 = std::env::var("MEGAHLE_BTC_BODY_FLOOR_METERS")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(floor_px / ptm);

                if body >= 0x10000000 {

                    if std::env::var("MEGAHLE_BTC_COOKIE_DRAG").is_ok()
                        && std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok()
                    {
                        if let (Ok(dx_s), Ok(dy_s)) = (std::env::var("MEGAHLE_BTC_DRAG_X"), std::env::var("MEGAHLE_BTC_DRAG_Y")) {
                            if let (Ok(dx), Ok(dy)) = (dx_s.parse::<f32>(), dy_s.parse::<f32>()) {
                                let drag_x_m = dx / ptm;
                                let drag_y_m = dy / ptm;

                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 12), drag_x_m); // m_xf.p.x
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 16), drag_y_m); // m_xf.p.y
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 36), drag_x_m); // m_sweep.c0.x
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 40), drag_y_m); // m_sweep.c0.y
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 44), drag_x_m); // m_sweep.c.x
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 48), drag_y_m); // m_sweep.c.y
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 64), 0.0f32);   // velocity x
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 68), 0.0f32);   // velocity y
                                env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 72), 0.0f32);   // angular velocity

                                if std::env::var("MEGAHLE_BTC_UI_TOUCH_TRACE").is_ok() {
                                    log!(
                                        "BTC DRAG: body 0x{:08x} -> {},{} px / {},{} m",
                                        body,
                                        dx,
                                        dy,
                                        drag_x_m,
                                        drag_y_m
                                    );
                                }
                            }
                        }
                    }


                    // BTC_BODY_SPAWN_REPOSITION
                    // Move the already-created Box2D torso body to the desired start position.
                    // This is separate from the floor clamp and does not change floor height.
                    if std::env::var("MEGAHLE_BTC_BODY_SPAWN_REPOSITION").is_ok()
                        && std::env::var("MEGAHLE_BTC_BODY_SPAWN_REPOSITION_DONE").is_err()
                    {
                        std::env::set_var("MEGAHLE_BTC_BODY_SPAWN_REPOSITION_DONE", "1");

                        let spawn_x_px: f32 = std::env::var("MEGAHLE_BTC_BODY_SPAWN_X")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(240.0);

                        let spawn_y_px: f32 = std::env::var("MEGAHLE_BTC_BODY_SPAWN_Y")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(125.0);

                        let spawn_x_m = spawn_x_px / ptm;
                        let spawn_y_m = spawn_y_px / ptm;

                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 12), spawn_x_m); // m_xf.p.x
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 16), spawn_y_m); // m_xf.p.y

                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 36), spawn_x_m); // m_sweep.c0.x
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 40), spawn_y_m); // m_sweep.c0.y
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 44), spawn_x_m); // m_sweep.c.x
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 48), spawn_y_m); // m_sweep.c.y

                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 64), 0.0f32);
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 68), 0.0f32);
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 72), 0.0f32);

                        log!(
                            "BTC BODY SPAWN: moved torso body 0x{:08x} to {},{} px / {},{} m",
                            body,
                            spawn_x_px,
                            spawn_y_px,
                            spawn_x_m,
                            spawn_y_m
                        );
                    }

                    let y_ptr = crate::mem::ConstPtr::<u8>::from_bits(body + 16);
                    let y_bytes = env.mem.bytes_at(y_ptr, 4);
                    let y = f32::from_le_bytes(y_bytes.try_into().unwrap());

                    // BTC_DRAG_PAIN_BARRIERS
                    // While dragging or during the short thrown window, touching the arena
                    // barriers triggers pain feedback. This is intentionally separate from
                    // refresh/health reset: it only plays pain, marks the ragdoll loose, and
                    // feeds collision impulse into tracked PhysicEntity pieces.
                    if false && std::env::var("MEGAHLE_BTC_DRAG_PAIN_AREAS").is_ok() {
                        let drag_active = std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok();
                        let throw_frames = std::env::var("MEGAHLE_BTC_THROW_FRAMES")
                            .ok()
                            .and_then(|v| v.parse::<i32>().ok())
                            .unwrap_or(0);

                        let cooldown = std::env::var("MEGAHLE_BTC_DRAG_PAIN_COOLDOWN")
                            .ok()
                            .and_then(|v| v.parse::<i32>().ok())
                            .unwrap_or(0);

                        if btc_sel_name == "update:" && cooldown > 0 {
                            std::env::set_var("MEGAHLE_BTC_DRAG_PAIN_COOLDOWN", (cooldown - 1).to_string());
                        }

                        if drag_active || throw_frames > 0 {
                            let x_ptr = crate::mem::ConstPtr::<u8>::from_bits(body + 12);
                            let x_bytes = env.mem.bytes_at(x_ptr, 4);
                            let x_m = f32::from_le_bytes(x_bytes.try_into().unwrap());
                            let y_m = y;

                            let x_px = x_m * ptm;
                            let y_px = y_m * ptm;

                            let left_px: f32 = std::env::var("MEGAHLE_BTC_PAIN_LEFT_X")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(25.0);
                            let right_px: f32 = std::env::var("MEGAHLE_BTC_PAIN_RIGHT_X")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(455.0);
                            let floor_pain_px: f32 = std::env::var("MEGAHLE_BTC_PAIN_FLOOR_Y")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(floor_px);
                            let ceiling_px: f32 = std::env::var("MEGAHLE_BTC_PAIN_CEILING_Y")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(300.0);

                            let area = if x_px <= left_px {
                                Some("left")
                            } else if x_px >= right_px {
                                Some("right")
                            } else if y_px <= floor_pain_px {
                                Some("floor")
                            } else if y_px >= ceiling_px {
                                Some("ceiling")
                            } else {
                                None
                            };

                            if let Some(area_name) = area {
                                if cooldown <= 0 {
                                    let cd: i32 = std::env::var("MEGAHLE_BTC_PAIN_COOLDOWN_FRAMES")
                                        .ok()
                                        .and_then(|v| v.parse().ok())
                                        .unwrap_or(18);
                                    let impulse: f32 = std::env::var("MEGAHLE_BTC_PAIN_IMPULSE")
                                        .ok()
                                        .and_then(|v| v.parse().ok())
                                        .unwrap_or(8.0);

                                    std::env::set_var("MEGAHLE_BTC_DRAG_PAIN_COOLDOWN", cd.to_string());
                                    std::env::set_var("MEGAHLE_BTC_DAMAGE_VISUAL_FRAMES", "45");
                                    std::env::set_var("MEGAHLE_BTC_THROW_FRAMES", "20");

                                    let saved_pain_r0_r3 = [
                                        env.cpu.regs()[0],
                                        env.cpu.regs()[1],
                                        env.cpu.regs()[2],
                                        env.cpu.regs()[3],
                                    ];

                                    let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                                    let shared_sel = env.objc.register_host_selector("sharedEngine".to_string(), &mut env.mem);
                                    let play_sel = env.objc.register_host_selector("playEffect:".to_string(), &mut env.mem);
                                    let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                                    if engine != nil {
                                        let pain_file = std::env::var("MEGAHLE_BTC_PAIN_SOUND")
                                            .unwrap_or_else(|_| "pain1.aiff".to_string());
                                        let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, pain_file.clone());
                                        let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                                    }

                                    let impulse_sel = env.objc.register_host_selector("setCollisionImpulse:".to_string(), &mut env.mem);
                                    let slots = [
                                        &BTC_PHYSIC_ENTITY_0,
                                        &BTC_PHYSIC_ENTITY_1,
                                        &BTC_PHYSIC_ENTITY_2,
                                        &BTC_PHYSIC_ENTITY_3,
                                        &BTC_PHYSIC_ENTITY_4,
                                        &BTC_PHYSIC_ENTITY_5,
                                        &BTC_PHYSIC_ENTITY_6,
                                        &BTC_PHYSIC_ENTITY_7,
                                    ];

                                    for slot in slots {
                                        let bits = slot.load(std::sync::atomic::Ordering::Relaxed);
                                        if bits >= 0x10000000 {
                                            let ent: id = crate::mem::MutPtr::from_bits(bits);
                                            let _: () = msg_send_no_type_checking(env, (ent, impulse_sel, impulse));
                                        }
                                    }

                                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_pain_r0_r3);

                                    log!(
                                        "BTC DRAG PAIN AREA: {} hit at px=({}, {}) impulse={} cooldown={}",
                                        area_name,
                                        x_px,
                                        y_px,
                                        impulse,
                                        cd
                                    );
                                }
                            }
                        }
                    }

                    if std::env::var("MEGAHLE_BTC_COOKIE_DRAG").is_ok()
                        && std::env::var("MEGAHLE_BTC_DRAG_ACTIVE").is_ok()
                    {
                        // Cursor drag owns the body this frame. Do not floor-clamp it out
                        // from under the cursor.
                    } else if y < floor_m {
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 16), floor_m); // m_xf.p.y
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 40), floor_m); // m_sweep.c0.y
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 48), floor_m); // m_sweep.c.y
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 68), 0.0f32);   // m_linearVelocity.y
                        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(body + 72), 0.0f32);   // m_angularVelocity

                        log!(
                            "BTC BODY FLOOR: clamped torso body 0x{:08x} y {} -> {} meters / {} px",
                            body,
                            y,
                            floor_m,
                            floor_px
                        );
                    } else if std::env::var("MEGAHLE_BTC_BODY_FLOOR_TRACE").is_ok() {
                        log!(
                            "BTC BODY FLOOR: torso body 0x{:08x} y {} above floor {}",
                            body,
                            y,
                            floor_m
                        );
                    }
                } else {
                    log!("BTC BODY FLOOR: getTorsoBody returned bad body 0x{:08x}", body);
                }


                // BTC_VISUAL_BG_AND_MENU_IN_BODY_FLOOR
                // Body-floor update hook returns early, so visual BG/menu setup must happen here.
                // Visual only: no loadBackground, no material calls, no ragdoll mutation.
                if std::env::var("MEGAHLE_BTC_FORCE_BG_OVERLAY").is_ok()
                    && std::env::var("MEGAHLE_BTC_FORCE_BG_OVERLAY_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_FORCE_BG_OVERLAY_DONE", "1");

                    let bg_file = std::env::var("MEGAHLE_BTC_BG_OVERLAY_FILE")
                        .unwrap_or_else(|_| "BG_box.png".to_string());
                    let bg_x: f32 = std::env::var("MEGAHLE_BTC_BG_OVERLAY_X")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(240.0);
                    let bg_y: f32 = std::env::var("MEGAHLE_BTC_BG_OVERLAY_Y")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(160.0);
                    let bg_scale: f32 = std::env::var("MEGAHLE_BTC_BG_OVERLAY_SCALE")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(1.0);

                    let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                    let sprite_file_sel = env
                        .objc
                        .register_host_selector("spriteWithFile:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let set_scale_sel = env
                        .objc
                        .register_host_selector("setScale:".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                    let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, bg_file.clone());
                    let bg: id = msg_send_no_type_checking(env, (sprite_cls, sprite_file_sel, ns_file));

                    if bg != nil {
                        let pos = crate::frameworks::core_graphics::CGPoint { x: bg_x, y: bg_y };
                        let _: () = msg_send_no_type_checking(env, (bg, set_pos_sel, pos));
                        let _: () = msg_send_no_type_checking(env, (bg, set_scale_sel, bg_scale));
                        let _: () = msg_send_no_type_checking(env, (receiver, add_sel, bg, -1000i32, 424244i32));

                        log!(
                            "BTC VISUAL BG: added {} at {},{} scale {} sprite={:?}",
                            bg_file,
                            bg_x,
                            bg_y,
                            bg_scale,
                            bg
                        );
                    } else {
                        log!("BTC VISUAL BG: failed to create {}", bg_file);
                    }
                }

                if std::env::var("MEGAHLE_BTC_FORCE_GAMEMENU_NODE").is_ok()
                    && std::env::var("MEGAHLE_BTC_FORCE_GAMEMENU_NODE_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_FORCE_GAMEMENU_NODE_DONE", "1");

                    let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                    let node_sel = env
                        .objc
                        .register_host_selector("node".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);
                    let open_sel = env
                        .objc
                        .register_host_selector("openMenu".to_string(), &mut env.mem);

                    let menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                    if menu != nil {
                        let _: () = msg_send_no_type_checking(env, (receiver, add_sel, menu, 10000i32, 424245i32));
                        let _: () = msg_send_no_type_checking(env, (menu, open_sel));

                        log!("BTC VISUAL UI: added/opened GameMenuMain {:?}", menu);
                    } else {
                        log!("BTC VISUAL UI: GameMenuMain node returned nil");
                    }
                }



                // BTC_REAL_BUTTON_FRAMES_VISUAL
                // Binary-derived UI frames. These are atlas frame names, not loose files.
                // Uses GameMenuAtlas.plist + spriteWithSpriteFrameName:.
                if std::env::var("MEGAHLE_BTC_REAL_BUTTON_FRAMES").is_ok()
                    && std::env::var("MEGAHLE_BTC_REAL_BUTTON_FRAMES_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_REAL_BUTTON_FRAMES_DONE", "1");

                    let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                    let shared_cache_sel = env
                        .objc
                        .register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                    let add_frames_sel = env
                        .objc
                        .register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                    let atlas_name = std::env::var("MEGAHLE_BTC_BUTTON_ATLAS")
                        .unwrap_or_else(|_| "GameMenuAtlas.plist".to_string());
                    let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, atlas_name.clone());

                    let frame_cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                    if frame_cache != nil {
                        let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns_atlas));
                        log!("BTC REAL BUTTON FRAMES: loaded atlas {}", atlas_name);
                    } else {
                        log!("BTC REAL BUTTON FRAMES: CCSpriteFrameCache sharedSpriteFrameCache returned nil");
                    }

                    let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                    let sprite_frame_sel = env
                        .objc
                        .register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let set_scale_sel = env
                        .objc
                        .register_host_selector("setScale:".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                    let menu_x: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_X").ok().and_then(|v| v.parse().ok()).unwrap_or(38.0);
                    let menu_y: f32 = std::env::var("MEGAHLE_BTC_MENU_BUTTON_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(260.0);
                    let cookie_x: f32 = std::env::var("MEGAHLE_BTC_COOKIE_BUTTON_X").ok().and_then(|v| v.parse().ok()).unwrap_or(420.0);
                    let cookie_y: f32 = std::env::var("MEGAHLE_BTC_COOKIE_BUTTON_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(90.0);
                    let gummy_x: f32 = std::env::var("MEGAHLE_BTC_GUMMY_BUTTON_X").ok().and_then(|v| v.parse().ok()).unwrap_or(420.0);
                    let gummy_y: f32 = std::env::var("MEGAHLE_BTC_GUMMY_BUTTON_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(145.0);
                    let scale: f32 = std::env::var("MEGAHLE_BTC_REAL_BUTTON_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                    let buttons: [(&str, f32, f32, i32); 3] = [
                        ("menuButton.png", menu_x, menu_y, 424350),
                        ("cookieButton.png", cookie_x, cookie_y, 424351),
                        ("gummyButton.png", gummy_x, gummy_y, 424352),
                    ];

                    for (frame_name, x, y, tag) in buttons {
                        let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, frame_name.to_string());
                        let spr: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                        if spr != nil {
                            let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                            let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel, pos));
                            let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel, scale));
                            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, spr, 25000i32, tag));

                            log!(
                                "BTC REAL BUTTON FRAMES: added {} at {},{} scale {} sprite={:?}",
                                frame_name,
                                x,
                                y,
                                scale,
                                spr
                            );
                        } else {
                            log!("BTC REAL BUTTON FRAMES: failed spriteWithSpriteFrameName {}", frame_name);
                        }
                    }
                }



                // BTC_MONEY_HUD_VISUAL
                // Visual money HUD only. Uses atlas frame + CCLabelTTF counter.
                // Does not touch physics, clicks, background, or ragdoll state.
                if std::env::var("MEGAHLE_BTC_FORCE_MONEY_HUD").is_ok()
                    && std::env::var("MEGAHLE_BTC_FORCE_MONEY_HUD_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_FORCE_MONEY_HUD_DONE", "1");

                    let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                    let shared_cache_sel = env
                        .objc
                        .register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                    let add_frames_sel = env
                        .objc
                        .register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                    let atlas_name = std::env::var("MEGAHLE_BTC_MONEY_ATLAS")
                        .unwrap_or_else(|_| "GameMenuAtlas.plist".to_string());
                    let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, atlas_name.clone());

                    let frame_cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                    if frame_cache != nil {
                        let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns_atlas));
                        log!("BTC MONEY HUD: loaded atlas {}", atlas_name);
                    }

                    let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                    let sprite_frame_sel = env
                        .objc
                        .register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let set_scale_sel = env
                        .objc
                        .register_host_selector("setScale:".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                    let money_frame = std::env::var("MEGAHLE_BTC_MONEY_FRAME")
                        .unwrap_or_else(|_| "extraMoneyButton.png".to_string());

                    let money_x: f32 = std::env::var("MEGAHLE_BTC_MONEY_X")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(78.0);
                    let money_y: f32 = std::env::var("MEGAHLE_BTC_MONEY_Y")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(300.0);
                    let money_scale: f32 = std::env::var("MEGAHLE_BTC_MONEY_SCALE")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(1.0);

                    let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, money_frame.clone());
                    let money_sprite: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                    if money_sprite != nil {
                        let pos = crate::frameworks::core_graphics::CGPoint { x: money_x, y: money_y };
                        let _: () = msg_send_no_type_checking(env, (money_sprite, set_pos_sel, pos));
                        let _: () = msg_send_no_type_checking(env, (money_sprite, set_scale_sel, money_scale));
                        let _: () = msg_send_no_type_checking(env, (receiver, add_sel, money_sprite, 26000i32, 424360i32));

                        log!(
                            "BTC MONEY HUD: added money sprite {} at {},{} scale {} sprite={:?}",
                            money_frame,
                            money_x,
                            money_y,
                            money_scale,
                            money_sprite
                        );
                    } else {
                        log!("BTC MONEY HUD: failed money sprite frame {}", money_frame);
                    }

                    let label_cls = env.objc.get_known_class("CCLabelTTF", &mut env.mem);
                    let label_sel = env
                        .objc
                        .register_host_selector("labelWithString:fontName:fontSize:".to_string(), &mut env.mem);

                    let text_s = std::env::var("MEGAHLE_BTC_MONEY_TEXT")
                        .unwrap_or_else(|_| "50,076".to_string());
                    let font_s = std::env::var("MEGAHLE_BTC_MONEY_FONT")
                        .unwrap_or_else(|_| "Helvetica-Bold".to_string());
                    let font_size: f32 = std::env::var("MEGAHLE_BTC_MONEY_FONT_SIZE")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(22.0);

                    let ns_text: id = crate::frameworks::foundation::ns_string::from_rust_string(env, text_s.clone());
                    let ns_font: id = crate::frameworks::foundation::ns_string::from_rust_string(env, font_s.clone());

                    let label: id = msg_send_no_type_checking(env, (label_cls, label_sel, ns_text, ns_font, font_size));

                    if label != nil {
                        let label_x: f32 = std::env::var("MEGAHLE_BTC_MONEY_LABEL_X")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(82.0);
                        let label_y: f32 = std::env::var("MEGAHLE_BTC_MONEY_LABEL_Y")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(303.0);
                        let label_scale: f32 = std::env::var("MEGAHLE_BTC_MONEY_LABEL_SCALE")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(1.0);

                        let pos = crate::frameworks::core_graphics::CGPoint { x: label_x, y: label_y };
                        let _: () = msg_send_no_type_checking(env, (label, set_pos_sel, pos));
                        let _: () = msg_send_no_type_checking(env, (label, set_scale_sel, label_scale));
                        let _: () = msg_send_no_type_checking(env, (receiver, add_sel, label, 26001i32, 424361i32));

                        log!(
                            "BTC MONEY HUD: added counter '{}' at {},{} font {} size {}",
                            text_s,
                            label_x,
                            label_y,
                            font_s,
                            font_size
                        );
                    } else {
                        log!("BTC MONEY HUD: CCLabelTTF labelWithString failed");
                    }
                }



                if std::env::var("MEGAHLE_BTC_ORIGINAL_MONEY_COUNTER").is_ok()
                    && std::env::var("MEGAHLE_BTC_ORIGINAL_MONEY_COUNTER_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_ORIGINAL_MONEY_COUNTER_DONE", "1");

                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                    let display_money_sel = env
                        .objc
                        .register_host_selector("displayCurrentMoney".to_string(), &mut env.mem);
                    let persist_money_sel = env
                        .objc
                        .register_host_selector("persistCurrentMoney".to_string(), &mut env.mem);

                    let _: () = msg_send_no_type_checking(env, (receiver, persist_money_sel));
                    let _: () = msg_send_no_type_checking(env, (receiver, display_money_sel));

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                    log!("BTC ORIGINAL MONEY: called GameLayer persistCurrentMoney/displayCurrentMoney");
                }



                // BTC_VISUAL_MENU_PANEL
                // Real atlas-frame menu panel. This replaces invisible/spammy GameMenuMain openMenu.
                if std::env::var("MEGAHLE_BTC_MENU_VISUAL_ONLY").is_ok()
                    && std::env::var("MEGAHLE_BTC_MENU_VISUAL_REQUEST").is_ok()
                    && std::env::var("MEGAHLE_BTC_MENU_VISUAL_OPEN").is_err()
                {
                    std::env::remove_var("MEGAHLE_BTC_MENU_VISUAL_REQUEST");
                    std::env::set_var("MEGAHLE_BTC_MENU_VISUAL_OPEN", "1");

                    let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                    let shared_cache_sel = env
                        .objc
                        .register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                    let add_frames_sel = env
                        .objc
                        .register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                    let atlas_name = std::env::var("MEGAHLE_BTC_BUTTON_ATLAS")
                        .unwrap_or_else(|_| "GameMenuAtlas.plist".to_string());
                    let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, atlas_name.clone());

                    let frame_cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                    if frame_cache != nil {
                        let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns_atlas));
                    }

                    let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                    let sprite_frame_sel = env
                        .objc
                        .register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let set_scale_sel = env
                        .objc
                        .register_host_selector("setScale:".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                    let menu_items: [(&str, f32, f32, f32, i32); 5] = [
                        // Bigger normal Cookie Menu panel, closer to the video/reference.
                        ("MenuBackground.png", 405.0, 170.0, 0.82, 424380),
                        ("Icon_materials.png", 365.0, 222.0, 0.68, 424381),
                        ("Icon_backgrounds.png", 445.0, 222.0, 0.68, 424382),
                        ("Icon_etc.png", 365.0, 132.0, 0.68, 424383),
                        ("Icon_photo.png", 445.0, 132.0, 0.68, 424384),
                    ];

                    for (frame_name, x, y, scale, tag) in menu_items {
                        let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, frame_name.to_string());
                        let spr: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                        if spr != nil {
                            let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                            let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel, pos));
                            let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel, scale));
                            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, spr, 27000i32, tag));

                            log!("BTC VISUAL MENU: added {} at {},{}", frame_name, x, y);
                        } else {
                            log!("BTC VISUAL MENU: failed {}", frame_name);
                        }
                    }
                }



                // BTC_PRELOAD_SKIN_MENU_ATLASES
                // Required for gummy arms/legs and menu atlas frames.
                if std::env::var("MEGAHLE_BTC_PRELOAD_SKIN_MENU_ATLASES").is_ok()
                    && std::env::var("MEGAHLE_BTC_PRELOAD_SKIN_MENU_ATLASES_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_PRELOAD_SKIN_MENU_ATLASES_DONE", "1");

                    let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                    let shared_cache_sel = env
                        .objc
                        .register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                    let add_frames_sel = env
                        .objc
                        .register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                    let frame_cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));

                    if frame_cache != nil {
                        let atlases: &[&str] = if std::env::var("MEGAHLE_BTC_PRELOAD_HD_ATLASES").is_ok() {
                            &[
                                "SpriteAtlas.plist",
                                "SpriteAtlas-hd.plist",
                                "SpriteAtlas2.plist",
                                "SpriteAtlas2-hd.plist",
                                "GummyBearAtlas.plist",
                                "GummyBearAtlas-hd.plist",
                                "GameMenuAtlas.plist",
                                "GameMenuAtlas-hd.plist",
                            ]
                        } else {
                            &[
                                "SpriteAtlas.plist",
                                "SpriteAtlas2.plist",
                                "GummyBearAtlas.plist",
                                "GameMenuAtlas.plist",
                            ]
                        };

                        for atlas in atlases {
                            let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, atlas.to_string());
                            let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns_atlas));
                            log!("BTC PRELOAD ATLASES: {}", atlas);
                        }
                    }
                }



                // BTC_VISUAL_MENU_LABELS
                if std::env::var("MEGAHLE_BTC_MENU_VISUAL_ONLY").is_ok()
                    && std::env::var("MEGAHLE_BTC_MENU_VISUAL_OPEN").is_ok()
                    && std::env::var("MEGAHLE_BTC_MENU_LABELS_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_MENU_LABELS_DONE", "1");

                    let label_cls = env.objc.get_known_class("CCLabelTTF", &mut env.mem);
                    let label_sel = env
                        .objc
                        .register_host_selector("labelWithString:fontName:fontSize:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                    let font: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "Helvetica-Bold".to_string());

                    let labels: [(&str, f32, f32, i32); 5] = [
                        ("COOKIE MENU", 405.0, 270.0, 424390),
                        ("MATERIALS", 365.0, 184.0, 424391),
                        ("BACKGROUND", 445.0, 184.0, 424392),
                        ("ETC...", 365.0, 92.0, 424393),
                        ("PHOTO", 445.0, 92.0, 424394),
                    ];

                    for (s, x, y, tag) in labels {
                        let ns_s: id = crate::frameworks::foundation::ns_string::from_rust_string(env, s.to_string());
                        let size: f32 = if s == "COOKIE MENU" { 17.0 } else { 10.0 };
                        let label: id = msg_send_no_type_checking(env, (label_cls, label_sel, ns_s, font, size));

                        if label != nil {
                            let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                            let _: () = msg_send_no_type_checking(env, (label, set_pos_sel, pos));
                            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, label, 27001i32, tag));
                            log!("BTC VISUAL MENU LABEL: {} at {},{}", s, x, y);
                        }
                    }
                }



                // BTC_PLAY_PAIN_ON_GAME_UI_INIT
                if std::env::var("MEGAHLE_BTC_PLAY_PAIN_ON_GAME_UI_INIT").is_ok()
                    && std::env::var("MEGAHLE_BTC_PLAY_PAIN_ON_GAME_UI_INIT_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_PLAY_PAIN_ON_GAME_UI_INIT_DONE", "1");

                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                    let audio_cls = env.objc.get_known_class("SimpleAudioEngine", &mut env.mem);
                    let shared_sel = env
                        .objc
                        .register_host_selector("sharedEngine".to_string(), &mut env.mem);
                    let play_sel = env
                        .objc
                        .register_host_selector("playEffect:".to_string(), &mut env.mem);

                    let engine: id = msg_send_no_type_checking(env, (audio_cls, shared_sel));
                    if engine != nil {
                        let ns_file: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "pain1.aiff".to_string());
                        let _: u32 = msg_send_no_type_checking(env, (engine, play_sel, ns_file));
                        log!("BTC UI INIT SOUND: played pain1.aiff");
                    } else {
                        log!("BTC UI INIT SOUND: SimpleAudioEngine sharedEngine returned nil");
                    }

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                }

                // BTC_PENDING_SKIN_REFRESH
                // Runs after the touch handler, during real GameLayer update, so the ragdoll gets rebuilt
                // after all frame env vars have been swapped.
                if let Ok(pending_skin) = std::env::var("MEGAHLE_BTC_PENDING_SKIN_REFRESH") {
                    std::env::remove_var("MEGAHLE_BTC_PENDING_SKIN_REFRESH");

                    if let Ok(skin) = pending_skin.parse::<i8>() {
                        let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                        let apply_sel = env
                            .objc
                            .register_host_selector("applyRagdollSkin:".to_string(), &mut env.mem);
                        let set_head_sel = env
                            .objc
                            .register_host_selector("setHeadSkin".to_string(), &mut env.mem);
                        let refresh_sel = env
                            .objc
                            .register_host_selector("refreshRagdoll".to_string(), &mut env.mem);

                        let _: () = msg_send_no_type_checking(env, (receiver, apply_sel, skin));
                        let _: () = msg_send_no_type_checking(env, (receiver, set_head_sel));
                        let _: () = msg_send_no_type_checking(env, (receiver, refresh_sel));

                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                        log!("BTC PENDING SKIN REFRESH: apply/setHead/refresh skin {}", skin);
                    }
                }



                // BTC_REAL_GAMEMENU_NODE
                // Create the original GameMenuMain once and keep it. No fake replica sprites.
                if std::env::var("MEGAHLE_BTC_PRECREATE_REAL_GAMEMENU").is_ok()
                    && std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS").is_err()
                {
                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                    let menu_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                    let node_sel = env
                        .objc
                        .register_host_selector("node".to_string(), &mut env.mem);
                    let add_sel = env
                        .objc
                        .register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);
                    let set_pos_sel = env
                        .objc
                        .register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let set_scale_sel = env
                        .objc
                        .register_host_selector("setScale:".to_string(), &mut env.mem);

                    let menu: id = msg_send_no_type_checking(env, (menu_cls, node_sel));

                    if menu != nil {
                        let x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                        let y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                        let scale: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1.0);

                        let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                        let _: () = msg_send_no_type_checking(env, (menu, set_pos_sel, pos));
                        let _: () = msg_send_no_type_checking(env, (menu, set_scale_sel, scale));
                        let _: () = msg_send_no_type_checking(env, (receiver, add_sel, menu, 30000i32, 424500i32));

                        // Keep it in its own closed state until the actual menu button is pressed.
                                    // BTC disabled: removed dangling closeMenu/close_sel material-select call.

                        std::env::set_var("MEGAHLE_BTC_REAL_GAMEMENU_BITS", format!("{:08x}", menu.to_bits()));
                        log!("BTC REAL MENU: created persistent GameMenuMain {:?} at {},{} scale {}", menu, x, y, scale);
                    } else {
                        log!("BTC REAL MENU: GameMenuMain node returned nil");
                    }

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                }



                // BTC_BOOT_ORIGINAL_GAMELAYER_UI
                // Create the game's own UI instead of HLE fake menu/buttons.
                // This should create the real GameMenuMain/menuButton/cookie/gummy UI path.
                if std::env::var("MEGAHLE_BTC_BOOT_ORIGINAL_GAMELAYER_UI").is_ok()
                    && std::env::var("MEGAHLE_BTC_BOOT_ORIGINAL_GAMELAYER_UI_DONE").is_err()
                {
                    std::env::set_var("MEGAHLE_BTC_BOOT_ORIGINAL_GAMELAYER_UI_DONE", "1");

                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                    let display_sel = env
                        .objc
                        .register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                    let activate_refresh_sel = env
                        .objc
                        .register_host_selector("activateRefreshButton".to_string(), &mut env.mem);
                    let set_head_sel = env
                        .objc
                        .register_host_selector("setHeadSkin".to_string(), &mut env.mem);

                    let _: () = msg_send_no_type_checking(env, (receiver, display_sel));
                    let _: () = msg_send_no_type_checking(env, (receiver, set_head_sel));
                    let _: () = msg_send_no_type_checking(env, (receiver, activate_refresh_sel));

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                    log!("BTC ORIGINAL GAME UI: displaySelectedMaterial/setHeadSkin/activateRefreshButton");
                }



                // BTC_REAL_MENU_IVAR_ANIMATION
                // Use the real GameMenuMain ivars, but force the missing Cocos action result over frames.
                if std::env::var("MEGAHLE_BTC_ANIMATE_REAL_MENU_IVARS").is_ok() {
                    if let (Ok(bits_s), Ok(frame_s)) = (
                        std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS"),
                        std::env::var("MEGAHLE_BTC_REAL_MENU_ANIM_FRAME"),
                    ) {
                        if let (Ok(menu_bits), Ok(frame)) = (
                            u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16),
                            frame_s.parse::<i32>(),
                        ) {
                            let max_frame: i32 = std::env::var("MEGAHLE_BTC_REAL_MENU_ANIM_FRAMES")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(14);

                            if frame <= max_frame {
                                let t = (frame as f32 / max_frame as f32).clamp(0.0, 1.0);
                                let ease = t * t * (3.0 - 2.0 * t);

                                let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                // removed setZOrder path; these BTC menu nodes do not respond to it

                                let lerp = |a: f32, b: f32| -> f32 { a + (b - a) * ease };

                                let move_node = |env: &mut Environment, bits: u32, sx: f32, sy: f32, ex: f32, ey: f32, scale: f32, z: i32, name: &str| {
                                    if bits >= 0x10000000 {
                                        let node: id = crate::mem::MutPtr::from_bits(bits);
                                        let px = lerp(sx, ex);
                                        let py = lerp(sy, ey);

                                        let pos = crate::frameworks::core_graphics::CGPoint {
                                            x: px,
                                            y: py,
                                        };

                                        let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, pos));
                                        let _: () = msg_send_no_type_checking(env, (node, set_scale_sel, scale));
                                        let _ = z;

                                        if frame == 0 || frame == max_frame {
                                            log!("BTC REAL MENU ANIM: {} 0x{:08x} frame {} -> {},{} z {}", name, bits, frame, px, py, z);
                                        }
                                    }
                                };

                                let bg_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 228));
                                let menu_button_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 232));
                                let materials_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 236));
                                let photo_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 240));
                                let etc_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 244));
                                let background_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 248));

                                let panel_x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(405.0);
                                let panel_y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(170.0);

                                // Slide panel from right side into view. Button drops down.
                                move_node(env, bg_bits, 610.0, panel_y, panel_x, panel_y, 1.0, -10, "background/MenuPanel");
                                move_node(env, menu_button_bits, 455.0, 300.0, 455.0, 55.0, 1.0, 50, "menuButton");
                                move_node(env, materials_bits, 610.0, 222.0, 365.0, 222.0, 1.0, 60, "materialsButton");
                                move_node(env, background_bits, 690.0, 222.0, 445.0, 222.0, 1.0, 60, "backgroundButton");
                                move_node(env, etc_bits, 610.0, 132.0, 365.0, 132.0, 1.0, 60, "etcButton");
                                move_node(env, photo_bits, 690.0, 132.0, 445.0, 132.0, 1.0, 60, "photoButton");

                                if frame >= max_frame {
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_ANIM_FRAME");
                                    std::env::set_var("MEGAHLE_BTC_REAL_MENU_OPEN", "1");
                                    log!("BTC REAL MENU ANIM: open complete");
                                } else {
                                    std::env::set_var("MEGAHLE_BTC_REAL_MENU_ANIM_FRAME", (frame + 1).to_string());
                                }
                            }
                        }
                    }
                }



                // BTC_REAL_MENU_VERTICAL_ANIMATION
                // Correct direction: menu panel drops down from top, menu button drops underneath it.
                if std::env::var("MEGAHLE_BTC_REAL_MENU_VERTICAL").is_ok() {
                    if let (Ok(bits_s), Ok(frame_s), Ok(dir)) = (
                        std::env::var("MEGAHLE_BTC_REAL_GAMEMENU_BITS"),
                        std::env::var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME"),
                        std::env::var("MEGAHLE_BTC_REAL_MENU_VERTICAL_DIR"),
                    ) {
                        if let (Ok(menu_bits), Ok(frame)) = (
                            u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16),
                            frame_s.parse::<i32>(),
                        ) {
                            let max_frame: i32 = std::env::var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAMES").ok().and_then(|v| v.parse().ok()).unwrap_or(14);
                            if frame <= max_frame {
                                let t = (frame as f32 / max_frame as f32).clamp(0.0, 1.0);
                                let ease = t * t * (3.0 - 2.0 * t);
                                let p = if dir == "close" { 1.0 - ease } else { ease };

                                let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                                let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                                // removed setZOrder path; these BTC menu nodes do not respond to it
                                let set_visible_sel = env.objc.register_host_selector("setVisible:".to_string(), &mut env.mem);

                                let lerp = |a: f32, b: f32| -> f32 { a + (b - a) * p };

                                let move_node = |env: &mut Environment, bits: u32, closed_x: f32, closed_y: f32, open_x: f32, open_y: f32, scale: f32, z: i32, visible: bool, name: &str| {
                                    if bits >= 0x10000000 {
                                        let node: id = crate::mem::MutPtr::from_bits(bits);
                                        let x = lerp(closed_x, open_x);
                                        let y = lerp(closed_y, open_y);
                                        let pos = crate::frameworks::core_graphics::CGPoint { x, y };

                                        let _: () = msg_send_no_type_checking(env, (node, set_visible_sel, visible));
                                        let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, pos));
                                        let _: () = msg_send_no_type_checking(env, (node, set_scale_sel, scale));
                                        let _ = z;

                                        if frame == 0 || frame == max_frame {
                                            log!("BTC REAL MENU VERTICAL ANIM: {} 0x{:08x} frame {} dir={} -> {},{} z {}", name, bits, frame, dir, x, y, z);
                                        }
                                    }
                                };

                                let bg_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 228));
                                let menu_button_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 232));
                                let materials_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 236));
                                let photo_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 240));
                                let etc_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 244));
                                let background_bits: u32 = env.mem.read(crate::mem::ConstPtr::<u32>::from_bits(menu_bits + 248));

                                let panel_x: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(405.0);
                                let panel_y: f32 = std::env::var("MEGAHLE_BTC_REAL_MENU_PANEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(170.0);

                                // Closed = above the screen; open = video-like panel position.
                                move_node(env, bg_bits, panel_x, 520.0, panel_x, panel_y, 1.0, 80, true, "background/MenuPanel");

                                // Menu button falls under the panel.
                                move_node(env, menu_button_bits, 455.0, 300.0, 455.0, 28.0, 1.0, 140, true, "menuButton");

                                // Real icon ivars. Put above panel.
                                move_node(env, materials_bits, 365.0, 570.0, 365.0, 222.0, 1.0, 150, true, "materialsButton");
                                move_node(env, background_bits, 445.0, 570.0, 445.0, 222.0, 1.0, 150, true, "backgroundButton");
                                move_node(env, etc_bits, 365.0, 480.0, 365.0, 132.0, 1.0, 150, true, "etcButton");
                                move_node(env, photo_bits, 445.0, 480.0, 445.0, 132.0, 1.0, 150, true, "photoButton");

                                if frame >= max_frame {
                                    std::env::remove_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME");

                                    if dir == "close" {
                                        std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                                        log!("BTC REAL MENU VERTICAL ANIM: close complete");
                                    } else {
                                        std::env::set_var("MEGAHLE_BTC_REAL_MENU_OPEN", "1");
                                        log!("BTC REAL MENU VERTICAL ANIM: open complete");
                                    }
                                } else {
                                    std::env::set_var("MEGAHLE_BTC_REAL_MENU_VERTICAL_FRAME", (frame + 1).to_string());
                                }
                            }
                        }
                    }
                }

                // BTC_DYNAMIC_MONEY_HUD
                // Visible fallback for money counter, but uses the original formatted money string.
                if std::env::var("MEGAHLE_BTC_DYNAMIC_MONEY_HUD").is_ok() {
                    let saved_r0_r3 = [env.cpu.regs()[0], env.cpu.regs()[1], env.cpu.regs()[2], env.cpu.regs()[3]];

                    let gm_cls = env.objc.get_known_class("GameManager", &mut env.mem);
                    let shared_gm_sel = env.objc.register_host_selector("sharedGameManager".to_string(), &mut env.mem);
                    let formatted_sel = env.objc.register_host_selector("getCurrentMoneyFormatted".to_string(), &mut env.mem);

                    let gm: id = msg_send_no_type_checking(env, (gm_cls, shared_gm_sel));
                    let mut formatted: id = nil;
                    if gm != nil {
                        formatted = msg_send_no_type_checking(env, (gm, formatted_sel));
                    }
                    if formatted == nil {
                        formatted = crate::frameworks::foundation::ns_string::from_rust_string(env, "0".to_string());
                    }

                    if std::env::var("MEGAHLE_BTC_DYNAMIC_MONEY_HUD_DONE").is_err() {
                        std::env::set_var("MEGAHLE_BTC_DYNAMIC_MONEY_HUD_DONE", "1");

                        let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                        let shared_cache_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                        let add_frames_sel = env.objc.register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);
                        let cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                        if cache != nil {
                            let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "GameMenuAtlas.plist".to_string());
                            let _: () = msg_send_no_type_checking(env, (cache, add_frames_sel, ns_atlas));
                        }

                        let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                        let sprite_frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                        let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "moneycountericon.png".to_string());
                        let icon: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                        if icon != nil {
                            let pos = crate::frameworks::core_graphics::CGPoint {
                                x: std::env::var("MEGAHLE_BTC_MONEY_X").ok().and_then(|v| v.parse().ok()).unwrap_or(80.0),
                                y: std::env::var("MEGAHLE_BTC_MONEY_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(300.0),
                            };
                            let _: () = msg_send_no_type_checking(env, (icon, set_pos_sel, pos));
                            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, icon, 28000i32, 424610i32));
                            log!("BTC MONEY HUD: added moneycountericon.png");
                        } else {
                            log!("BTC MONEY HUD: failed moneycountericon.png");
                        }

                        let label_cls = env.objc.get_known_class("CCLabelTTF", &mut env.mem);
                        let label_sel = env.objc.register_host_selector("labelWithString:fontName:fontSize:".to_string(), &mut env.mem);

                        let ns_font: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "Helvetica-Bold".to_string());
                        let label: id = msg_send_no_type_checking(env, (label_cls, label_sel, formatted, ns_font, 22.0f32));

                        if label != nil {
                            let pos = crate::frameworks::core_graphics::CGPoint {
                                x: std::env::var("MEGAHLE_BTC_MONEY_LABEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(82.0),
                                y: std::env::var("MEGAHLE_BTC_MONEY_LABEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(303.0),
                            };
                            let _: () = msg_send_no_type_checking(env, (label, set_pos_sel, pos));
                            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, label, 28001i32, 424611i32));
                            std::env::set_var("MEGAHLE_BTC_MONEY_LABEL_BITS", format!("{:08x}", label.to_bits()));
                            log!("BTC MONEY HUD: added dynamic money label {:?}", label);
                        } else {
                            log!("BTC MONEY HUD: failed dynamic money label");
                        }
                    } else if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_MONEY_LABEL_BITS") {
                        if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                            if bits >= 0x10000000 {
                                let label: id = crate::mem::MutPtr::from_bits(bits);
                                let set_string_sel = env.objc.register_host_selector("setString:".to_string(), &mut env.mem);
                                let _: () = msg_send_no_type_checking(env, (label, set_string_sel, formatted));
                            }
                        }
                    }

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                }

                // BTC_DIRECT_RAGDOLL_FRAMES
                // Repair visible body-piece frames directly on tracked PhysicEntity sprites.
                if std::env::var("MEGAHLE_BTC_DIRECT_RAGDOLL_FRAMES").is_ok() {
                    let ticks: i32 = std::env::var("MEGAHLE_BTC_DIRECT_RAGDOLL_FRAMES_TICKS")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(0);

                    if ticks > 0 {
                        std::env::set_var("MEGAHLE_BTC_DIRECT_RAGDOLL_FRAMES_TICKS", (ticks - 1).to_string());

                        let skin = std::env::var("MEGAHLE_BTC_CURRENT_SKIN").unwrap_or_else(|_| "cookie".to_string());

                        let frames: [&str; 6] = if skin == "gummy" {
                            [
                                "gummy_normal_head.png",
                                "gummy_normal_torso.png",
                                "gummy_normal_left_arm.png",
                                "gummy_normal_right_arm.png",
                                "gummy_normal_left_shoe.png",
                                "gummy_normal_right_shoe.png",
                            ]
                        } else {
                            [
                                "head.png",
                                "cookie_olympic_torso.png",
                                "lArm.png",
                                "rArm.png",
                                "lLeg.png",
                                "rLeg.png",
                            ]
                        };

                        let cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                        let shared_cache_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                        let frame_by_name_sel = env.objc.register_host_selector("spriteFrameByName:".to_string(), &mut env.mem);
                        let set_frame_sel = env.objc.register_host_selector("setDisplayFrame:".to_string(), &mut env.mem);
                        let set_visible_sel = env.objc.register_host_selector("setVisible:".to_string(), &mut env.mem);

                        let cache: id = msg_send_no_type_checking(env, (cache_cls, shared_cache_sel));

                        if cache != nil {
                            let map: Vec<String> = std::env::var("MEGAHLE_BTC_RAGDOLL_ENTITY_MAP")
                                .unwrap_or_default()
                                .split(',')
                                .filter(|v| !v.trim().is_empty())
                                .map(|v| v.trim().to_string())
                                .collect();

                            for (idx, frame_name) in frames.iter().enumerate() {
                                if idx >= map.len() {
                                    continue;
                                }

                                if let Ok(bits) = u32::from_str_radix(map[idx].trim().trim_start_matches("0x"), 16) {
                                    if bits >= 0x10000000 {
                                        let node: id = crate::mem::MutPtr::from_bits(bits);
                                        let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, (*frame_name).to_string());
                                        let frame_obj: id = msg_send_no_type_checking(env, (cache, frame_by_name_sel, ns_frame));

                                        if frame_obj != nil {
                                            let _: () = msg_send_no_type_checking(env, (node, set_visible_sel, true));
                                            let _: () = msg_send_no_type_checking(env, (node, set_frame_sel, frame_obj));

                                            if ticks == 60 || ticks == 1 {
                                                log!("BTC DIRECT RAGDOLL FRAME: skin={} idx={} node=0x{:08x} frame={}", skin, idx, bits, frame_name);
                                            }
                                        } else if ticks == 60 || ticks == 1 {
                                            log!("BTC DIRECT RAGDOLL FRAME: missing frame {}", frame_name);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }



                // BTC_REAL_MENU_ICON_OVERLAY
                // Real menu panel stays real. These are only missing icon visuals on top of the real CCMenuItem ivars.
                if std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_OVERLAY").is_ok() {
                    let menu_open = std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok();
                    let have_icons = std::env::var("MEGAHLE_BTC_REAL_MENU_ICON_OVERLAY_DONE").is_ok();

                    if menu_open && !have_icons {
                        std::env::set_var("MEGAHLE_BTC_REAL_MENU_ICON_OVERLAY_DONE", "1");

                        let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                        let shared_cache_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                        let add_frames_sel = env.objc.register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                        let cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                        if cache != nil {
                            let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "GameMenuAtlas.plist".to_string());
                            let _: () = msg_send_no_type_checking(env, (cache, add_frames_sel, ns_atlas));
                        }

                        let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                        let sprite_frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                        // removed setZOrder path; these BTC menu nodes do not respond to it
                        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                        let icons: [(&str, f32, f32, i32); 4] = [
                            ("Icon_materials.png", 365.0, 222.0, 424701),
                            ("Icon_backgrounds.png", 445.0, 222.0, 424702),
                            ("Icon_etc.png", 365.0, 132.0, 424703),
                            ("Icon_photo.png", 445.0, 132.0, 424704),
                        ];

                        for (frame_name, x, y, tag) in icons {
                            let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, frame_name.to_string());
                            let spr: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                            if spr != nil {
                                let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel, pos));
                                let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel, 1.0f32));
                                // removed setZOrder path; these BTC menu nodes do not respond to it
                                let _: () = msg_send_no_type_checking(env, (receiver, add_sel, spr, 32000i32, tag));

                                std::env::set_var(format!("MEGAHLE_BTC_MENU_OVERLAY_TAG_{}", tag), format!("{:08x}", spr.to_bits()));
                                log!("BTC MENU ICON OVERLAY: added {} at {},{}", frame_name, x, y);
                            } else {
                                log!("BTC MENU ICON OVERLAY: failed {}", frame_name);
                            }
                        }
                    }

                    if !menu_open && have_icons {
                        // Next open should recreate fresh overlay icons at the animated open position.
                        std::env::remove_var("MEGAHLE_BTC_REAL_MENU_ICON_OVERLAY_DONE");
                    }
                }



                // BTC_SUPPRESS_MENU_ICON_OVERLAY_WHILE_SUBMENU_ACTIVE
                // The menu icon sprites already exist before the submenu opens.
                // Suppressing redraw is not enough; move existing overlay sprites offscreen every frame.
                if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                    && std::env::var("MEGAHLE_BTC_MENU_ICONS_ONLY_OVERLAY").is_ok()
                    && (
                        std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
                        || std::env::var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY").is_ok()
                    )
                {
                    let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                    let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };
                    let mut hid_count = 0;

                    for (key, bits_s) in std::env::vars() {
                        if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                            || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                            || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                        {
                            if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                if bits >= 0x10000000 {
                                    let node: id = crate::mem::MutPtr::from_bits(bits);
                                    let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, off));
                                    hid_count += 1;
                                }
                            }
                        }
                    }

                    // Let the main overlay recreate only after submenu state is cleared.
                    std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");

                    if hid_count > 0 && std::env::var("MEGAHLE_BTC_MENU_ICON_OVERLAY_SUPPRESS_LOGGED").is_err() {
                        std::env::set_var("MEGAHLE_BTC_MENU_ICON_OVERLAY_SUPPRESS_LOGGED", "1");
                        log!("BTC SUBMENU SUPPRESS: moved {} menu overlay sprites offscreen", hid_count);
                    }
                }

                // BTC_FORCE_CLOSED_MENU_GUARD
                if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
                    if let Ok(t_s) = std::env::var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS") {
                        if let Ok(mut ticks) = t_s.parse::<i32>() {
                            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
                            let off = crate::frameworks::core_graphics::CGPoint { x: 1600.0, y: 1600.0 };

                            for (key, bits_s) in std::env::vars() {
                                if key.starts_with("MEGAHLE_BTC_MENU_ICON_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_OVERLAY_TAG_")
                                    || key.starts_with("MEGAHLE_BTC_REAL_MENU_ICON_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_LABEL_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_LABEL_TAG_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_TEXT_BITS_")
                                    || key.starts_with("MEGAHLE_BTC_MENU_TEXT_TAG_")
                                {
                                    if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                        if bits >= 0x10000000 {
                                            let node: id = crate::mem::MutPtr::from_bits(bits);
                                            let _: () = msg_send_no_type_checking(env, (node, set_pos_sel, off));
                                        }
                                    }
                                }
                            }

                            std::env::remove_var("MEGAHLE_BTC_REAL_MENU_OPEN");
                            std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");
                            std::env::remove_var("MEGAHLE_BTC_MENU_LABELS_DONE");

                            ticks -= 1;
                            if ticks > 0 {
                                std::env::set_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS", ticks.to_string());
                            } else {
                                std::env::remove_var("MEGAHLE_BTC_MENU_FORCE_CLOSED_TICKS");
                            }
                        }
                    }
                }

                // BTC_MENU_ICONS_ONLY_OVERLAY
                // Visual-only fix for missing real GameMenuMain icon art.
                // Does not touch submenu logic, drag, skin, or refresh.
                if std::env::var("MEGAHLE_BTC_MENU_ICONS_ONLY_OVERLAY").is_ok()
                    && std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_err()
                {
                    let menu_open = std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok();

                    let set_visible_sel = env.objc.register_host_selector("setVisible:".to_string(), &mut env.mem);
                    let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);

                    let icons: [(&str, f32, f32, i32); 4] = [
                        ("Icon_materials.png", 365.0, 222.0, 424701),
                        ("Icon_backgrounds.png", 445.0, 222.0, 424702),
                        ("Icon_etc.png", 365.0, 132.0, 424703),
                        ("Icon_photo.png", 445.0, 132.0, 424704),
                    ];

                    if std::env::var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE").is_err() {
                        if menu_open {
                            std::env::set_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE", "1");

                            let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
                            let shared_cache_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
                            let add_frames_sel = env.objc.register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);

                            let cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_cache_sel));
                            if cache != nil {
                                let ns_atlas: id = crate::frameworks::foundation::ns_string::from_rust_string(env, "GameMenuAtlas.plist".to_string());
                                let _: () = msg_send_no_type_checking(env, (cache, add_frames_sel, ns_atlas));
                            }

                            let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);
                            let sprite_frame_sel = env.objc.register_host_selector("spriteWithSpriteFrameName:".to_string(), &mut env.mem);
                            let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                            let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

                            for (frame_name, x, y, tag) in icons {
                                let ns_frame: id = crate::frameworks::foundation::ns_string::from_rust_string(env, frame_name.to_string());
                                let spr: id = msg_send_no_type_checking(env, (sprite_cls, sprite_frame_sel, ns_frame));

                                if spr != nil {
                                    let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                    let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel, pos));
                                    let _: () = msg_send_no_type_checking(env, (spr, set_scale_sel, 1.0f32));
                                    let _: () = msg_send_no_type_checking(env, (spr, set_visible_sel, true));
                                    let _: () = msg_send_no_type_checking(env, (receiver, add_sel, spr, 40000i32, tag));

                                    std::env::set_var(format!("MEGAHLE_BTC_MENU_ICON_BITS_{}", tag), format!("{:08x}", spr.to_bits()));
                                    log!("BTC MENU ICONS ONLY: added {} at {},{}", frame_name, x, y);
                                } else {
                                    log!("BTC MENU ICONS ONLY: failed {}", frame_name);
                                }
                            }
                        }
                    } else {
                        for (_frame_name, x, y, tag) in icons {
                            let key = format!("MEGAHLE_BTC_MENU_ICON_BITS_{}", tag);
                            if let Ok(bits_s) = std::env::var(&key) {
                                if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                                    if bits >= 0x10000000 {
                                        let spr: id = crate::mem::MutPtr::from_bits(bits);
                                        let pos = crate::frameworks::core_graphics::CGPoint { x, y };
                                        let _: () = msg_send_no_type_checking(env, (spr, set_pos_sel, pos));
                                        let _: () = msg_send_no_type_checking(env, (spr, set_visible_sel, menu_open));
                                    }
                                }
                            }
                        }

                        if !menu_open {
                            std::env::remove_var("MEGAHLE_BTC_MENU_ICONS_ONLY_DONE");
                        }
                    }
                }


                std::env::remove_var("MEGAHLE_BTC_BODY_MEMORY_FLOOR_IN_UPDATE");

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                return;
            }


            // BTC_FLOOR_BEFORE_RAGDOLL_COMPAT
            // Floor-only repair. No UI/material calls. No mid-fall sprite mutation.
            // Run GameLayer loadBackground once BEFORE createRagdoll: so the static
            // floor/background body exists before the ragdoll body is created.
            if std::env::var("MEGAHLE_BTC_FLOOR_BEFORE_RAGDOLL_COMPAT").is_ok()
                && btc_recv_class == "GameLayer"
                && btc_sel_name == "createRagdoll:"
                && receiver != nil
                && std::env::var("MEGAHLE_BTC_FLOOR_PRELOAD_DONE").is_err()
            {
                std::env::set_var("MEGAHLE_BTC_FLOOR_PRELOAD_DONE", "1");

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let load_bg_sel = env
                    .objc
                    .register_host_selector("loadBackground".to_string(), &mut env.mem);

                let _: () = msg_send_no_type_checking(env, (receiver, load_bg_sel));

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                log!("BTC FLOOR ONLY: forced GameLayer loadBackground before createRagdoll");
            }

            // Keep spawn fix separate from floor creation.
            if std::env::var("MEGAHLE_BTC_FLOOR_BEFORE_RAGDOLL_COMPAT").is_ok()
                && btc_recv_class == "GameLayer"
                && btc_sel_name == "createRagdoll:"
            {
                let x: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_X")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(300.0);
                let y: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_Y")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(260.0);

                env.cpu.regs_mut()[2] = x.to_bits();
                env.cpu.regs_mut()[3] = y.to_bits();

                log!("BTC FLOOR ONLY: createRagdoll spawn -> {},{}", x, y);
            }



            // BTC_DIRECT_CLICK_START_COMPAT
            // Start the game from a real EAGLView click immediately.
            // This replaces the fragile MainScreen-update pending-start path.
            if std::env::var("MEGAHLE_BTC_DIRECT_CLICK_START_COMPAT").is_ok()
                && std::env::var("MEGAHLE_BTC_DIRECT_CLICK_START_DONE").is_err()
                && btc_recv_class == "EAGLView"
                && btc_sel_name == "touchesBegan:withEvent:"
            {
                std::env::set_var("MEGAHLE_BTC_DIRECT_CLICK_START_DONE", "1");
                std::env::remove_var("MEGAHLE_BTC_MAINSCREEN_CLICK_START_PENDING");

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let director_cls = env.objc.get_known_class("CCDirector", &mut env.mem);
                let shared_director_sel = env
                    .objc
                    .register_host_selector("sharedDirector".to_string(), &mut env.mem);
                let replace_scene_sel = env
                    .objc
                    .register_host_selector("replaceScene:".to_string(), &mut env.mem);

                let game_layer_cls = env.objc.get_known_class("GameLayer", &mut env.mem);
                let node_with_scene_sel = env
                    .objc
                    .register_host_selector("nodeWithScene".to_string(), &mut env.mem);

                let director: id = msg_send_no_type_checking(env, (director_cls, shared_director_sel));
                let scene: id = msg_send_no_type_checking(env, (game_layer_cls, node_with_scene_sel));

                log!(
                    "BTC DIRECT CLICK START: EAGLView click -> GameLayer scene={:?} director={:?}",
                    scene,
                    director
                );

                if director != nil && scene != nil {
                    let _: () = msg_send_no_type_checking(env, (director, replace_scene_sel, scene));
                    log!("BTC DIRECT CLICK START: replaceScene sent");
                } else {
                    log!("BTC DIRECT CLICK START: failed director={:?} scene={:?}", director, scene);
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }


            // BTC_GAMELAYER_GROUND_SPAWN_COMPAT
            // Fixes two binary-level symptoms:
            // - createRagdoll: spawn point is wrong under forced HLE orientation/view frame.
            // - backgroundStaticItem/floor can be skipped unless loadBackground runs again
            //   after the forced GameManager background state is live.
            if std::env::var("MEGAHLE_BTC_GAMELAYER_GROUND_SPAWN_COMPAT").is_ok() {
                if btc_recv_class == "GameLayer"
                    && btc_sel_name == "createRagdoll:"
                {
                    let x: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_X")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(300.0);
                    let y: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_Y")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(250.0);

                    env.cpu.regs_mut()[2] = x.to_bits();
                    env.cpu.regs_mut()[3] = y.to_bits();

                    log!("BTC GROUND/SPAWN: createRagdoll -> {},{}", x, y);
                }

                if btc_recv_class == "GameLayer"
                    && btc_sel_name == "update:"
                    && receiver != nil
                    && std::env::var("MEGAHLE_BTC_LOADBG_ONCE_DONE").is_err()
                {
                    let mut delay = std::env::var("MEGAHLE_BTC_LOADBG_ONCE_DELAY")
                        .ok()
                        .and_then(|v| v.parse::<i32>().ok())
                        .unwrap_or(8);

                    if delay > 0 {
                        delay -= 1;
                        std::env::set_var("MEGAHLE_BTC_LOADBG_ONCE_DELAY", delay.to_string());
                    } else {
                        std::env::set_var("MEGAHLE_BTC_LOADBG_ONCE_DONE", "1");

                        let load_bg_sel = env
                            .objc
                            .register_host_selector("loadBackground".to_string(), &mut env.mem);
                        let display_mat_sel = env
                            .objc
                            .register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);
                        let activate_refresh_sel = env
                            .objc
                            .register_host_selector("activateRefreshButton".to_string(), &mut env.mem);

                        let _: () = msg_send_no_type_checking(env, (receiver, load_bg_sel));
                        let _: () = msg_send_no_type_checking(env, (receiver, display_mat_sel));
                        let _: () = msg_send_no_type_checking(env, (receiver, activate_refresh_sel));

                        log!(
                            "BTC GROUND/SPAWN: forced GameLayer loadBackground/displaySelectedMaterial/activateRefreshButton on {:?}",
                            receiver
                        );
                    }
                }
            }


            // BTC_CREATE_RAGDOLL_SPAWN_FIX
            // Binary method: -[GameLayer createRagdoll:] takes CGPoint in r2/r3.
            // Fix bad HLE/orientation spawn without touching body sprites later.
            if std::env::var("MEGAHLE_BTC_CREATE_RAGDOLL_SPAWN_FIX").is_ok()
                && btc_recv_class == "GameLayer"
                && btc_sel_name == "createRagdoll:"
            {
                let x: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_X")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(512.0);
                let y: f32 = std::env::var("MEGAHLE_BTC_RAGDOLL_SPAWN_Y")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(384.0);

                env.cpu.regs_mut()[2] = x.to_bits();
                env.cpu.regs_mut()[3] = y.to_bits();

                log!("BTC CREATE RAGDOLL SPAWN FIX: createRagdoll -> {},{}", x, y);
            }


            // BTC_UI_TRACE
            if std::env::var("MEGAHLE_BTC_UI_TRACE").is_ok() {
                if btc_recv_class == "GameMenuMain"
                    || btc_recv_class == "MenuPanel"
                    || btc_recv_class == "CCMenu"
                    || btc_recv_class == "CCMenuItemSprite"
                    || btc_recv_class == "CCSprite"
                {
                    if btc_sel_name == "setPosition:" {
                        let x = f32::from_bits(env.cpu.regs()[2]);
                        let y = f32::from_bits(env.cpu.regs()[3]);
                        log!("BTC UI TRACE: {} {:?} setPosition {},{}", btc_recv_class, receiver, x, y);
                    }

                    if btc_sel_name == "setScale:" || btc_sel_name == "setScaleX:" || btc_sel_name == "setScaleY:" {
                        let s = f32::from_bits(env.cpu.regs()[2]);
                        log!("BTC UI TRACE: {} {:?} {} {}", btc_recv_class, receiver, btc_sel_name, s);
                    }

                    if btc_sel_name == "setVisible:" {
                        log!("BTC UI TRACE: {} {:?} setVisible {}", btc_recv_class, receiver, env.cpu.regs()[2]);
                    }

                    if btc_sel_name == "addChild:"
                        || btc_sel_name == "addChild:z:"
                        || btc_sel_name == "addChild:z:tag:"
                        || btc_sel_name == "insertChild:z:"
                    {
                        let child = crate::objc::id::from_bits(env.cpu.regs()[2]);

                        log!(
                            "BTC UI TRACE: {} {:?} {} child={:?}",
                            "<unknown>",
                            receiver,
                            btc_sel_name,
                            child
                        );
                    }
                }

                // BTC_FORWARD_SET_SELECTED_MATERIAL_TO_GAMELAYER
                // Some material submenu methods send setSelectedMaterial: to the wrong scene object.
                // Forward the exact material id argument to the live GameLayer, where the method really exists.
                if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                    && std::env::var("MEGAHLE_BTC_FORWARD_SET_SELECTED_MATERIAL").is_ok()
                    && btc_sel_name == "setSelectedMaterial:"
                {
                    if let Ok(gl_s) = std::env::var("MEGAHLE_BTC_LIVE_GAMELAYER") {
                        if let Ok(gl_bits) = u32::from_str_radix(gl_s.trim().trim_start_matches("0x"), 16) {
                            if gl_bits >= 0x10000000 {
                                let gl: id = crate::mem::MutPtr::from_bits(gl_bits);
                                if gl != receiver {
                                    let material_id = env.cpu.regs()[2] as i32;
                                    let set_sel = env.objc.register_host_selector("setSelectedMaterial:".to_string(), &mut env.mem);
                                    let display_sel = env.objc.register_host_selector("displaySelectedMaterial".to_string(), &mut env.mem);

                                    let _: () = msg_send_no_type_checking(env, (gl, set_sel, material_id));
                                    let _: () = msg_send_no_type_checking(env, (gl, display_sel));

                                    log!(
                                        "BTC MATERIAL SELECT FORWARD: receiver={:?} -> GameLayer {:?} material_id={}",
                                        receiver,
                                        gl,
                                        material_id
                                    );
                                }
                            }
                        }
                    }
                }

                if btc_recv_class == "GameLayer"
                    && (
                        btc_sel_name == "activateRefreshButton"
                        || btc_sel_name == "deactivateRefreshButton"
                        || btc_sel_name == "refreshButtonTapped"
                        
|| btc_sel_name == "displaySelectedMaterial"
                    )
                {
                    log!("BTC UI TRACE: GameLayer {:?} {}", receiver, btc_sel_name);
                }

                if btc_recv_class == "GameMenuMain"
                    && (
                        btc_sel_name == "init"
                        || btc_sel_name == "openMenu"
                        || btc_sel_name == "closeMenu"
                        || btc_sel_name == "backgroundButtonTapped:"
                        || btc_sel_name == "materialsButtonTapped:"
                        || btc_sel_name == "etcButtonTapped:"
                        || btc_sel_name == "menuButtonTapped:"
                    )
                {
                    log!("BTC UI TRACE: GameMenuMain {:?} {}", receiver, btc_sel_name);
                }
            }





            // BTC_BINARY_BACKGROUND_SPRITE_POSITION_FIX
            if std::env::var("MEGAHLE_BTC_PENDING_BINARY_BG_SPRITE").is_ok()
                && btc_recv_class == "CCSprite"
                && btc_sel_name == "initWithFile:"
                && receiver != nil
                && receiver.to_bits() >= 0x10000000
            {
                std::env::set_var(
                    "MEGAHLE_BTC_BINARY_BG_SPRITE_PTR",
                    format!("{:08x}", receiver.to_bits()),
                );
                std::env::remove_var("MEGAHLE_BTC_PENDING_BINARY_BG_SPRITE");

                if let Ok(scale_s) = std::env::var("MEGAHLE_BTC_BG_SCALE") {
                    if let Ok(scale) = scale_s.parse::<f32>() {
                        let saved_r0_r3 = [
                            env.cpu.regs()[0],
                            env.cpu.regs()[1],
                            env.cpu.regs()[2],
                            env.cpu.regs()[3],
                        ];

                        let scale_sel = env
                            .objc
                            .register_host_selector("setScale:".to_string(), &mut env.mem);
                        let _: () = msg_send_no_type_checking(env, (receiver, scale_sel, scale));

                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                        log!("BTC BINARY BG FIX: forced bg scale {}", scale);
                    }
                }
                log!("BTC BINARY BG FIX: remembered bg sprite 0x{:08x}", receiver.to_bits());
            }

            if let Ok(ptr_s) = std::env::var("MEGAHLE_BTC_BINARY_BG_SPRITE_PTR") {
                let ptr_s = ptr_s.trim().trim_start_matches("0x");
                if let Ok(ptr) = u32::from_str_radix(ptr_s, 16) {
                    if receiver != nil
                        && receiver.to_bits() == ptr
                        && btc_sel_name == "setPosition:"
                    {
                        let x: f32 = std::env::var("MEGAHLE_BTC_BG_POS_X")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(512.0);
                        let y: f32 = std::env::var("MEGAHLE_BTC_BG_POS_Y")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(384.0);

                        env.cpu.regs_mut()[2] = x.to_bits();
                        env.cpu.regs_mut()[3] = y.to_bits();

                        log!("BTC BINARY BG FIX: bg setPosition -> {},{}", x, y);
                    }
                }
            }


            // BTC_LOADBACKGROUND_BOX_COMPAT
            // GameLayer has a real loadBackground method. Under HLE its selected
            // background filename can still become nil, producing black gameplay.
            // Only while loadBackground is running, replace nil +[CCSprite spriteWithFile:]
            // with the default box background.
            if std::env::var("MEGAHLE_BTC_LOADBACKGROUND_BOX_COMPAT").is_ok() {
                if btc_recv_class == "GameLayer" && btc_sel_name == "loadBackground" {
                    std::env::set_var("MEGAHLE_BTC_IN_GAMELAYER_LOADBACKGROUND_TICKS", "60");
                    log!("BTC LOADBACKGROUND BOX: armed for GameLayer loadBackground");
                }

                let ticks = std::env::var("MEGAHLE_BTC_IN_GAMELAYER_LOADBACKGROUND_TICKS")
                    .ok()
                    .and_then(|v| v.parse::<i32>().ok())
                    .unwrap_or(0);

                if ticks > 0 {
                    std::env::set_var(
                        "MEGAHLE_BTC_IN_GAMELAYER_LOADBACKGROUND_TICKS",
                        (ticks - 1).to_string(),
                    );
                }

                if ticks > 0
                    && btc_recv_class == "CCSprite"
                    && btc_sel_name == "spriteWithFile:"
                    && env.cpu.regs()[2] == 0
                {
                    let bg = std::env::var("MEGAHLE_BTC_GM_BACKGROUND_FILE")
                        .unwrap_or_else(|_| "iPad_BG_box.png".to_string());

                    let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, bg.clone());
                    if ns != nil {
                        env.cpu.regs_mut()[2] = ns.to_bits();
                        std::env::set_var("MEGAHLE_BTC_PENDING_BOX_BG_SPRITE", "1");
                        log!("BTC LOADBACKGROUND BOX: CCSprite spriteWithFile:nil -> {}", bg);
                    }
                }

                if std::env::var("MEGAHLE_BTC_PENDING_BOX_BG_SPRITE").is_ok()
                    && btc_recv_class == "CCSprite"
                    && btc_sel_name == "initWithFile:"
                    && receiver != nil
                    && receiver.to_bits() >= 0x10000000
                {
                    std::env::set_var(
                        "MEGAHLE_BTC_BOX_BG_SPRITE_PTR",
                        format!("{:08x}", receiver.to_bits()),
                    );
                    std::env::remove_var("MEGAHLE_BTC_PENDING_BOX_BG_SPRITE");
                    log!("BTC LOADBACKGROUND BOX: remembered bg sprite 0x{:08x}", receiver.to_bits());
                }

                if let Ok(ptr_s) = std::env::var("MEGAHLE_BTC_BOX_BG_SPRITE_PTR") {
                    let ptr_s = ptr_s.trim().trim_start_matches("0x");
                    if let Ok(ptr) = u32::from_str_radix(ptr_s, 16) {
                        if receiver != nil && receiver.to_bits() == ptr && btc_sel_name == "setPosition:" {
                            let x: f32 = std::env::var("MEGAHLE_BTC_BG_POS_X")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(512.0);
                            let y: f32 = std::env::var("MEGAHLE_BTC_BG_POS_Y")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(384.0);

                            env.cpu.regs_mut()[2] = x.to_bits();
                            env.cpu.regs_mut()[3] = y.to_bits();

                            log!("BTC LOADBACKGROUND BOX: bg setPosition -> {},{}", x, y);
                        }
                    }
                }
            }


            // BTC_MAINSCREEN_CLICK_START_COMPAT
            // MainScreen has only init/loadBG/update:. The binary starts from update:
            // after KKInput sees a touch. Since KKInputTouch receives UIKit touches but
            // MainScreen still fails to consume them under HLE, bridge a real EAGLView
            // touch into the real GameLayer scene transition. This is click-driven,
            // not autoload.
            if std::env::var("MEGAHLE_BTC_MAINSCREEN_CLICK_START_COMPAT").is_ok() {
                if btc_recv_class == "EAGLView" && btc_sel_name == "touchesBegan:withEvent:" {
                    std::env::set_var("MEGAHLE_BTC_MAINSCREEN_CLICK_START_PENDING", "1");
                    log!("BTC MAINSCREEN CLICK START: real EAGLView touch armed start");
                }

                if btc_recv_class == "MainScreen" && btc_sel_name == "update:" {
                    if std::env::var("MEGAHLE_BTC_MAINSCREEN_CLICK_START_PENDING").ok().as_deref() == Some("1") {
                        std::env::remove_var("MEGAHLE_BTC_MAINSCREEN_CLICK_START_PENDING");

                        let director_cls = env.objc.get_known_class("CCDirector", &mut env.mem);
                        let shared_director_sel = env
                            .objc
                            .register_host_selector("sharedDirector".to_string(), &mut env.mem);
                        let replace_scene_sel = env
                            .objc
                            .register_host_selector("replaceScene:".to_string(), &mut env.mem);

                        let game_layer_cls = env.objc.get_known_class("GameLayer", &mut env.mem);
                        let node_with_scene_sel = env
                            .objc
                            .register_host_selector("nodeWithScene".to_string(), &mut env.mem);

                        let director: id = msg_send_no_type_checking(env, (director_cls, shared_director_sel));
                        let scene: id = msg_send_no_type_checking(env, (game_layer_cls, node_with_scene_sel));

                        log!(
                            "BTC MAINSCREEN CLICK START: MainScreen update -> GameLayer nodeWithScene {:?}, director {:?}",
                            scene,
                            director
                        );

                        if director != nil && scene != nil {
                            let _: () = msg_send_no_type_checking(env, (director, replace_scene_sel, scene));
                            log!("BTC MAINSCREEN CLICK START: replaceScene sent");
                        } else {
                            log!("BTC MAINSCREEN CLICK START: failed director={:?} scene={:?}", director, scene);
                        }

                        return;
                    }
                }
            }


            // BTC_KKINPUT_TOUCH_POLL_COMPAT
            // UIKit touch forwarding alone is not enough on this app: MainScreen/GameLayer
            // poll KKInput/KKInputTouch "this frame" selectors. Provide frame-latched
            // answers based on the real EAGLView touches.
            if std::env::var("MEGAHLE_BTC_KKINPUT_TOUCH_POLL_COMPAT").is_ok() {
                if btc_recv_class == "EAGLView"
                    && (
                        btc_sel_name == "touchesBegan:withEvent:"
                        || btc_sel_name == "touchesMoved:withEvent:"
                        || btc_sel_name == "touchesEnded:withEvent:"
                        || btc_sel_name == "touchesCancelled:withEvent:"
                    )
                {
                    match btc_sel_name.as_str() {
                        "touchesBegan:withEvent:" => {
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_DOWN", "1");
                            // BTC_COPY_LAST_TOUCH_TO_KK_TOUCH_VARS
                            // ui_touch.rs saves LAST_TOUCH_X/Y; KKInput polling hook reads KK_TOUCH_X/Y.
                            // Keep them synced on began/moved so weapons can follow the current pointer.
                            if let (Ok(x), Ok(y)) = (
                                std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"),
                                std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"),
                            ) {
                                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_X", x);
                                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_Y", y);
                            }
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_BEGAN_TICKS", "10");
                            log!("BTC KKINPUT POLL COMPAT: touch began -> down=1 began_ticks=10");
                        }
                        "touchesMoved:withEvent:" => {
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_DOWN", "1");
                            // BTC_COPY_LAST_TOUCH_TO_KK_TOUCH_VARS
                            // ui_touch.rs saves LAST_TOUCH_X/Y; KKInput polling hook reads KK_TOUCH_X/Y.
                            // Keep them synced on began/moved so weapons can follow the current pointer.
                            if let (Ok(x), Ok(y)) = (
                                std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"),
                                std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"),
                            ) {
                                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_X", x);
                                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_Y", y);
                            }
                        }
                        "touchesEnded:withEvent:" | "touchesCancelled:withEvent:" => {
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_DOWN", "0");
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_ENDED_TICKS", "10");
                            log!("BTC KKINPUT POLL COMPAT: touch ended -> down=0 ended_ticks=10");
                        }
                        _ => {}
                    }
                }

                if btc_recv_class == "KKInput" || btc_recv_class == "KKInputTouch" {
                    if btc_sel_name == "touchesAvailable" {
                        env.cpu.regs_mut()[0] = 1;
                        return;
                    }

                    if btc_sel_name == "anyTouchBeganThisFrame" {
                        let ticks = std::env::var("MEGAHLE_BTC_KK_TOUCH_BEGAN_TICKS")
                            .ok()
                            .and_then(|v| v.parse::<i32>().ok())
                            .unwrap_or(0);
                        if ticks > 0 {
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_BEGAN_TICKS", (ticks - 1).to_string());
                            env.cpu.regs_mut()[0] = 1;
                            log!("BTC KKINPUT POLL COMPAT: {} anyTouchBeganThisFrame -> true ticks={}", btc_recv_class, ticks);
                        } else {
                            env.cpu.regs_mut()[0] = 0;
                        }
                        return;
                    }

                    if btc_sel_name == "anyTouchEndedThisFrame" {
                        let ticks = std::env::var("MEGAHLE_BTC_KK_TOUCH_ENDED_TICKS")
                            .ok()
                            .and_then(|v| v.parse::<i32>().ok())
                            .unwrap_or(0);
                        if ticks > 0 {
                            std::env::set_var("MEGAHLE_BTC_KK_TOUCH_ENDED_TICKS", (ticks - 1).to_string());
                            env.cpu.regs_mut()[0] = 1;
                            log!("BTC KKINPUT POLL COMPAT: {} anyTouchEndedThisFrame -> true ticks={}", btc_recv_class, ticks);
                        } else {
                            env.cpu.regs_mut()[0] = 0;
                        }
                        return;
                    }

                    if btc_sel_name == "anyTouchLocation" || btc_sel_name == "locationOfAnyTouchInPhase:" {
                        let x: f32 = std::env::var("MEGAHLE_BTC_KK_TOUCH_X")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(512.0);
                        let y: f32 = std::env::var("MEGAHLE_BTC_KK_TOUCH_Y")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(384.0);

                        env.cpu.regs_mut()[0] = x.to_bits();
                        env.cpu.regs_mut()[1] = y.to_bits();

                        log!("BTC KKINPUT POLL COMPAT: {} {} -> {},{}", btc_recv_class, btc_sel_name, x, y);
                        return;
                    }

                    if btc_sel_name == "isAnyTouchOnNode:touchPhase:" {
                        let down = std::env::var("MEGAHLE_BTC_KK_TOUCH_DOWN").ok().as_deref() == Some("1");
                        let began = std::env::var("MEGAHLE_BTC_KK_TOUCH_BEGAN_TICKS")
                            .ok()
                            .and_then(|v| v.parse::<i32>().ok())
                            .unwrap_or(0) > 0;
                        let hit = down || began;

                        env.cpu.regs_mut()[0] = if hit { 1 } else { 0 };

                        log!(
                            "BTC KKINPUT POLL COMPAT: {} isAnyTouchOnNode node={:?} phase={} -> {}",
                            "<unknown>",
                            crate::objc::id::from_bits(env.cpu.regs()[2]),
                            env.cpu.regs()[3],
                            hit
                        );
                        return;
                    }
                }
            }


            if btc_recv_class == "KKInputTouch" && receiver != nil && receiver.to_bits() >= 0x10000000 {
                std::env::set_var(
                    "MEGAHLE_BTC_REAL_KKINPUTTOUCH_PTR",
                    format!("{:08x}", receiver.to_bits()),
                );
                log!(
                    "BTC BINARY FIX: remembered real KKInputTouch 0x{:08x}",
                    receiver.to_bits()
                );
            }
            // Fix GameLayer loadBackground without rescuing random CCSprite nil calls.
            // The game asks GameManager backgroundSpriteName, then feeds that to CCSprite.
            // If the game state is uninitialized, force a real background filename here.
            if btc_recv_class == "GameManager" && btc_sel_name == "backgroundSpriteName" {
                let bg = std::env::var("MEGAHLE_BTC_GM_BACKGROUND_FILE")
                    .unwrap_or_else(|_| "iPad_BG_runningtrack.png".to_string());
                let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, bg.clone());

                log!(
                    "BTC BINARY FIX: GameManager backgroundSpriteName -> {} ({:?})",
                    bg,
                    ns
                );

                env.cpu.regs_mut()[0] = ns.to_bits();
                env.cpu.regs_mut()[1] = 0;
                return;
            }

            // Route real UIKit/EAGLView touches into the real KKInputTouch object.
            // This is what MainScreen update: and GameLayer mouseDrag actually poll.
            if false && std::env::var("MEGAHLE_BTC_FORWARD_EAGLVIEW_TOUCHES_TO_KKINPUTTOUCH").is_ok()
                && btc_recv_class == "EAGLView"
                && (
                    btc_sel_name == "touchesBegan:withEvent:"
                    || btc_sel_name == "touchesMoved:withEvent:"
                    || btc_sel_name == "touchesEnded:withEvent:"
                    || btc_sel_name == "touchesCancelled:withEvent:"
                )
            {
                let touches = crate::objc::id::from_bits(env.cpu.regs()[2]);
                let event = crate::objc::id::from_bits(env.cpu.regs()[3]);

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let kk = nil;
                let kk_touch: id = if let Ok(ptr_s) = std::env::var("MEGAHLE_BTC_REAL_KKINPUTTOUCH_PTR") {
                    let ptr_s = ptr_s.trim().trim_start_matches("0x");
                    match u32::from_str_radix(ptr_s, 16) {
                        Ok(ptr) if ptr != 0 => crate::objc::id::from_bits(ptr),
                        _ => nil,
                    }
                } else {
                    nil
                };

                let cc_sel_name = match btc_sel_name.as_str() {
                    "touchesBegan:withEvent:" => "ccTouchesBegan:withEvent:",
                    "touchesMoved:withEvent:" => "ccTouchesMoved:withEvent:",
                    "touchesEnded:withEvent:" => "ccTouchesEnded:withEvent:",
                    "touchesCancelled:withEvent:" => "ccTouchesCancelled:withEvent:",
                    _ => "",
                };

                // BTC_SKIP_MOVED_KKINPUTTOUCH_FORWARDER
                // BTC's KKInputTouch does not implement ccTouchesMoved:withEvent:.
                // Began/ended are forwarded. Moved is handled by the polling/latch path.
                if btc_sel_name == "touchesMoved:withEvent:" {
                    log!(
                        "BTC BINARY FIX: EAGLView {} not forwarded to KKInputTouch; game has no ccTouchesMoved selector",
                        btc_sel_name
                    );
                } else if kk_touch != nil && !cc_sel_name.is_empty() {
                    let cc_sel = env
                        .objc
                        .register_host_selector(cc_sel_name.to_string(), &mut env.mem);

                    let _: () = msg_send_no_type_checking(env, (kk_touch, cc_sel, touches, event));

                    log!(
                        "BTC BINARY FIX: EAGLView {} -> KKInputTouch {:?} {} touches={:?} event={:?}",
                        btc_sel_name,
                        kk_touch,
                        cc_sel_name,
                        touches,
                        event
                    );
                } else {
                    log!(
                        "BTC BINARY FIX: EAGLView {} could not forward; kk={:?} kk_touch={:?}",
                        btc_sel_name,
                        kk,
                        kk_touch
                    );
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }
        }

        // BTC_FORCE_SUPPORTS_PVRTC

        // BTC_RESCUED_BACKGROUND_SPRITE_TRANSFORM
        // Remember the CCSprite created from the rescued background filename, then
        // override only its position/optional scale. This fixes the background
        // without touching the cookie/body/head sprites.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_RESCUE_NIL_BACKGROUND_SPRITE_FILE").is_ok()
            && std::env::var("MEGAHLE_BTC_RESCUE_PENDING_BG_SPRITE").is_ok()
            && btc_recv_class == "CCSprite"
            && btc_sel_name == "initWithFile:"
            && receiver != nil
        {
            let ptr = receiver.to_bits();
            std::env::set_var("MEGAHLE_BTC_RESCUE_BACKGROUND_SPRITE_PTR", format!("{:08x}", ptr));
            std::env::remove_var("MEGAHLE_BTC_RESCUE_PENDING_BG_SPRITE");
            log!("BTC BG SPRITE REMEMBER: rescued background sprite 0x{:08x}", ptr);
        }

        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_RESCUE_NIL_BACKGROUND_SPRITE_FILE").is_ok()
            && receiver != nil
        {
            if let Ok(ptr_s) = std::env::var("MEGAHLE_BTC_RESCUE_BACKGROUND_SPRITE_PTR") {
                let ptr_s = ptr_s.trim().trim_start_matches("0x");
                if let Ok(ptr) = u32::from_str_radix(ptr_s, 16) {
                    if receiver.to_bits() == ptr {
                        if btc_sel_name == "setPosition:" {
                            let x: f32 = std::env::var("MEGAHLE_BTC_RESCUE_BG_POS_X")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(512.0);
                            let y: f32 = std::env::var("MEGAHLE_BTC_RESCUE_BG_POS_Y")
                                .ok()
                                .and_then(|v| v.parse().ok())
                                .unwrap_or(384.0);

                            env.cpu.regs_mut()[2] = x.to_bits();
                            env.cpu.regs_mut()[3] = y.to_bits();

                            log!(
                                "BTC BG SPRITE POS FIX: bg=0x{:08x} setPosition -> {},{}",
                                ptr,
                                x,
                                y
                            );
                        }

                        if btc_sel_name == "setScale:" {
                            if let Ok(scale_s) = std::env::var("MEGAHLE_BTC_RESCUE_BG_SCALE") {
                                if let Ok(scale) = scale_s.parse::<f32>() {
                                    env.cpu.regs_mut()[2] = scale.to_bits();
                                    log!(
                                        "BTC BG SPRITE SCALE FIX: bg=0x{:08x} setScale -> {}",
                                        ptr,
                                        scale
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && btc_recv_class == "CCConfiguration"
            && btc_sel_name == "supportsPVRTC"
        {
            env.cpu.regs_mut()[0] = 1;
            log!("BTC FORCE PVRTC: CCConfiguration supportsPVRTC -> YES");
            return;
        }

        // MEGAHLE_BTC_AUTOSTART_FROM_MAINSCREEN_UPDATE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_AUTOSTART_MAINSCREEN").is_ok()
        && btc_recv_class == "MainScreen"
        && btc_sel_name == "update:"
        && std::env::var("MEGAHLE_BTC_AUTOSTART_DONE").is_err()
    {
        let frame: u32 = std::env::var("MEGAHLE_BTC_AUTOSTART_FRAME")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0)
            + 1;
        std::env::set_var("MEGAHLE_BTC_AUTOSTART_FRAME", frame.to_string());

        let delay: u32 = std::env::var("MEGAHLE_BTC_AUTOSTART_DELAY")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(45);

        if frame >= delay {
            std::env::set_var("MEGAHLE_BTC_AUTOSTART_DONE", "1");

            let director_cls = env.objc.get_known_class("CCDirector", &mut env.mem);
            let game_cls = env.objc.get_known_class("GameLayer", &mut env.mem);

            let shared_sel = env.objc.register_host_selector("sharedDirector".to_string(), &mut env.mem);
            let node_sel = env.objc.register_host_selector("node".to_string(), &mut env.mem);
            let replace_sel = env.objc.register_host_selector("replaceScene:".to_string(), &mut env.mem);

            let director: id = msg_send_no_type_checking(env, (director_cls, shared_sel));
            let scene: id = msg_send_no_type_checking(env, (game_cls, node_sel));

            log!(
                "BTC AUTOSTART: MainScreen update frame {} -> replaceScene GameLayer scene={:?} director={:?}",
                frame,
                scene,
                director
            );

            if director != nil && scene != nil {
                let _: () = msg_send_no_type_checking(env, (director, replace_sel, scene));
            } else {
                log!("BTC AUTOSTART: failed because director or scene was nil");
            }
        }
    }

    // MEGAHLE_BTC_FORCE_ROOM_BACKGROUND_ON_GAMELAYER
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_BG_SPRITE").is_ok()
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "onEnter" || btc_sel_name == "update:")
        && std::env::var("MEGAHLE_BTC_FORCED_BG_DONE").is_err()
    {
        std::env::set_var("MEGAHLE_BTC_FORCED_BG_DONE", "1");

        let file_name = std::env::var("MEGAHLE_BTC_BACKGROUND")
            .unwrap_or_else(|_| "iPad_BG_box.png".to_string());
        let x: f32 = std::env::var("MEGAHLE_BTC_BG_X").ok().and_then(|v| v.parse().ok()).unwrap_or(320.0);
        let y: f32 = std::env::var("MEGAHLE_BTC_BG_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(240.0);
        let scale: f32 = std::env::var("MEGAHLE_BTC_BG_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(0.625);

        let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
        let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);

        let string_sel = env.objc.register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);
        let sprite_file_sel = env.objc.register_host_selector("spriteWithFile:".to_string(), &mut env.mem);
        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

        let cstr = env.mem.alloc_and_write_cstr(file_name.as_bytes()).cast_const();
        let ns_file: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
        let bg: id = msg_send_no_type_checking(env, (sprite_cls, sprite_file_sel, ns_file));

        log!("BTC FORCE BG: file={} sprite={:?} layer={:?}", file_name, bg, receiver);

        if bg != nil {
            let _: () = msg_send_no_type_checking(env, (bg, set_pos_sel, x, y));
            let _: () = msg_send_no_type_checking(env, (bg, set_scale_sel, scale));
            let bg_z: i32 = std::env::var("MEGAHLE_BTC_BG_Z")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, bg, bg_z, 424242i32));
        }
    }

    // MEGAHLE_BTC_REAL_ROUND_SETUP_TOP
    // Direct GameLayer creation skips the normal menu/start flow. This lives near the
    // top of msg_send so it actually sees every GameLayer update.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_TOP").is_ok()
        && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_TOP_DONE").is_err()
        && receiver != nil
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "onEnter" || btc_sel_name == "update:")
    {
        let delay = std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_TOP_DELAY")
            .ok()
            .and_then(|v| v.parse::<i32>().ok())
            .unwrap_or(3);

        if delay > 0 {
            std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_TOP_DELAY", format!("{}", delay - 1));
            log!("BTC REAL ROUND SETUP TOP: waiting, delay now {}", delay - 1);
        } else {
            std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_TOP_DONE", "1");

            let saved_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let seq = std::env::var("MEGAHLE_BTC_ROUND_SETUP_SELECTORS")
                .unwrap_or_else(|_| "restart".to_string());

            log!("BTC REAL ROUND SETUP TOP: GameLayer {:?} running {}", receiver, seq);

            for raw_name in seq.split(',') {
                let name = raw_name.trim();
                if name.is_empty() {
                    continue;
                }

                let setup_sel = env.objc.register_host_selector(name.to_string(), &mut env.mem);

                log!("BTC REAL ROUND SETUP TOP: calling {} on {:?}", name, receiver);
                let _: () = msg_send_no_type_checking(env, (receiver, setup_sel));
            }

            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            log!("BTC REAL ROUND SETUP TOP: done");
        }
    }

    // MEGAHLE_BTC_MAINENTITY_SETUP
    // Direct GameLayer creation leaves the cookie/ragdoll in a bad pose.
    // GameLayer has a mainEntity PhysicEntity; run setup on that object instead.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_MAINENTITY_SETUP").is_ok()
        && std::env::var("MEGAHLE_BTC_MAINENTITY_SETUP_DONE").is_err()
        && receiver != nil
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "onEnter" || btc_sel_name == "update:")
    {
        let delay = std::env::var("MEGAHLE_BTC_MAINENTITY_SETUP_DELAY")
            .ok()
            .and_then(|v| v.parse::<i32>().ok())
            .unwrap_or(3);

        if delay > 0 {
            std::env::set_var("MEGAHLE_BTC_MAINENTITY_SETUP_DELAY", format!("{}", delay - 1));
            log!("BTC MAINENTITY SETUP: waiting, delay now {}", delay - 1);
        } else {
            std::env::set_var("MEGAHLE_BTC_MAINENTITY_SETUP_DONE", "1");

            let saved_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let main_entity_sel =
                env.objc.register_host_selector("mainEntity".to_string(), &mut env.mem);
            let entity: id = msg_send_no_type_checking(env, (receiver, main_entity_sel));

            let seq = std::env::var("MEGAHLE_BTC_MAINENTITY_SETUP_SELECTORS")
                .unwrap_or_else(|_| "initPosition".to_string());

            log!(
                "BTC MAINENTITY SETUP: GameLayer {:?} mainEntity {:?} running {}",
                receiver,
                entity,
                seq
            );

            if entity != nil {
                for raw_name in seq.split(',') {
                    let name = raw_name.trim();
                    if name.is_empty() {
                        continue;
                    }

                    let setup_sel = env.objc.register_host_selector(name.to_string(), &mut env.mem);

                    log!("BTC MAINENTITY SETUP: calling {} on {:?}", name, entity);
                    let _: () = msg_send_no_type_checking(env, (entity, setup_sel));
                }
            } else {
                log!("BTC MAINENTITY SETUP: mainEntity returned nil");
            }

            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            log!("BTC MAINENTITY SETUP: done");
        }
    }

    // MEGAHLE_BTC_FORCE_RAGDOLL_POSE
    // BTC Sports compatibility preset:
    // Direct GameLayer works, but the ragdoll starts in a broken pose because the title/menu
    // setup path is bad. Force the first PhysicEntity setPosition calls into a native-like pose.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_RAGDOLL_POSE").is_ok()
        && receiver != nil
        && btc_recv_class == "PhysicEntity"
        && btc_sel_name == "setPosition:"
    {
        let addr = format!("{:08x}", receiver.to_bits());

        let mut map: Vec<String> = std::env::var("MEGAHLE_BTC_RAGDOLL_POSE_MAP")
            .unwrap_or_default()
            .split(',')
            .filter(|v| !v.trim().is_empty())
            .map(|v| v.trim().to_string())
            .collect();

        let idx = if let Some(i) = map.iter().position(|v| v == &addr) {
            i
        } else {
            map.push(addr.clone());
            std::env::set_var("MEGAHLE_BTC_RAGDOLL_POSE_MAP", map.join(","));
            map.len() - 1
        };

        // Defaults are a right-side, upright-ish iPad 4:3 pose.
        // Tune with MEGAHLE_BTC_POSE_X0/Y0 etc if a body part maps wrong.
        let defaults: [(f32, f32); 6] = [
            (785.0, 265.0), // piece 0
            (770.0, 370.0), // piece 1
            (705.0, 255.0), // piece 2
            (875.0, 255.0), // piece 3
            (735.0, 120.0), // piece 4
            (825.0, 120.0), // piece 5
        ];

        if idx < defaults.len() {
            let (dx, dy) = defaults[idx];

            let x = std::env::var(format!("MEGAHLE_BTC_POSE_X{}", idx))
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(dx);

            let y = std::env::var(format!("MEGAHLE_BTC_POSE_Y{}", idx))
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(dy);

            env.cpu.regs_mut()[2] = x.to_bits();
            env.cpu.regs_mut()[3] = y.to_bits();

            if std::env::var("MEGAHLE_BTC_RAGDOLL_POSE_LOG").is_ok() {
                log!(
                    "BTC RAGDOLL POSE: idx={} entity=0x{} -> ({}, {})",
                    idx,
                    addr,
                    x,
                    y
                );
            }
        }
    }

    // MEGAHLE_BTC_SKIP_TITLE_TO_GAMELAYER
    // BTC Sports: actually skip the title screen. No click required.
    // Once MainScreen is alive, replace it with GameLayer through CCDirector.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_SKIP_TITLE_TO_GAMELAYER").is_ok()
        && std::env::var("MEGAHLE_BTC_SKIP_TITLE_TO_GAMELAYER_DONE").is_err()
        && receiver != nil
        && btc_recv_class == "MainScreen"
        && (btc_sel_name == "onEnterTransitionDidFinish" || btc_sel_name == "update:")
    {
        let delay = std::env::var("MEGAHLE_BTC_SKIP_TITLE_DELAY")
            .ok()
            .and_then(|v| v.parse::<i32>().ok())
            .unwrap_or(1);

        if delay > 0 {
            std::env::set_var("MEGAHLE_BTC_SKIP_TITLE_DELAY", format!("{}", delay - 1));
            log!("BTC SKIP TITLE: waiting, delay now {}", delay - 1);
        } else {
            std::env::set_var("MEGAHLE_BTC_SKIP_TITLE_TO_GAMELAYER_DONE", "1");

            let saved_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let scene_class_name = std::env::var("MEGAHLE_BTC_START_SCENE_CLASS")
                .unwrap_or_else(|_| "GameLayer".to_string());

            let scene_factory_name = std::env::var("MEGAHLE_BTC_START_SCENE_FACTORY")
                .unwrap_or_else(|_| "nodeWithScene".to_string());

            let director_action_name = std::env::var("MEGAHLE_BTC_DIRECTOR_ACTION")
                .unwrap_or_else(|_| "replaceScene:".to_string());

            // Seed the background before creating the gameplay scene.
            let gm: id = std::env::var("MEGAHLE_BTC_GAMEMANAGER")
                .ok()
                .and_then(|v| v.parse::<u32>().ok())
                .map(id::from_bits)
                .unwrap_or(nil);

            if gm != nil {
                let bg_index: i32 = std::env::var("MEGAHLE_BTC_SELECT_BACKGROUND_INDEX")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0);

                let select_bg_sel =
                    env.objc.register_host_selector("selectBackground:".to_string(), &mut env.mem);

                log!(
                    "BTC SKIP TITLE: preselect GameManager {:?} selectBackground:{}",
                    gm,
                    bg_index
                );

                let _: () = msg_send_no_type_checking(env, (gm, select_bg_sel, bg_index));
            }

            let scene_cls = env.objc.get_known_class(&scene_class_name, &mut env.mem);
            let scene_factory_sel =
                env.objc.register_host_selector(scene_factory_name.clone(), &mut env.mem);

            let director_cls = env.objc.get_known_class("CCDirector", &mut env.mem);
            let shared_director_sel =
                env.objc.register_host_selector("sharedDirector".to_string(), &mut env.mem);
            let director_action_sel =
                env.objc.register_host_selector(director_action_name.clone(), &mut env.mem);

            let scene: id = msg_send_no_type_checking(env, (scene_cls, scene_factory_sel));
            let director: id = msg_send_no_type_checking(env, (director_cls, shared_director_sel));

            log!(
                "BTC SKIP TITLE: replacing MainScreen {:?} with scene {:?} via {} {} ; director {:?} action {}",
                receiver,
                scene,
                scene_class_name,
                scene_factory_name,
                director,
                director_action_name
            );

            if scene != nil && director != nil {
                let _: () = msg_send_no_type_checking(env, (director, director_action_sel, scene));
            } else {
                log!(
                    "BTC SKIP TITLE: scene/director nil, scene={:?} director={:?}",
                    scene,
                    director
                );
            }

            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            log!("BTC SKIP TITLE: done");
            return;
        }
    }

    // MEGAHLE_BTC_NATIVE_VISUAL_PRESET
    // BTC Sports native-look preset:
    // - remember the real background sprite and stretch ONLY that sprite
    // - scale/move UI buttons
    // - scale and clamp PhysicEntity ragdoll parts inside the box
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_NATIVE_VISUAL_PRESET").is_ok()
    {
        // The background sprite is usually created right after GameManager reports its background name.
        if btc_recv_class == "GameManager"
            && (btc_sel_name == "backgroundSpriteName" || btc_sel_name == "currentBackground")
        {
            std::env::set_var("MEGAHLE_BTC_EXPECT_BG_SPRITE", "1");
            if std::env::var("MEGAHLE_BTC_NATIVE_VISUAL_LOG").is_ok() {
                log!("BTC NATIVE VISUAL: expecting next CCSprite as BG after {}", btc_sel_name);
            }
        }

        if receiver != nil
            && btc_recv_class == "CCSprite"
            && btc_sel_name == "initWithFile:"
            && std::env::var("MEGAHLE_BTC_EXPECT_BG_SPRITE").is_ok()
        {
            std::env::remove_var("MEGAHLE_BTC_EXPECT_BG_SPRITE");
            std::env::set_var("MEGAHLE_BTC_BG_SPRITE", format!("{}", receiver.to_bits()));
            log!("BTC NATIVE VISUAL: remembered BG sprite {:?}", receiver);
        }

        let bg_bits = std::env::var("MEGAHLE_BTC_BG_SPRITE")
            .ok()
            .and_then(|v| v.parse::<u32>().ok())
            .unwrap_or(0);

        let is_bg_sprite = receiver != nil && bg_bits != 0 && receiver.to_bits() == bg_bits;

        // BG ONLY: stretch and center the cardboard box background.
        if is_bg_sprite {
            if btc_sel_name == "setScale:" {
                let sx = std::env::var("MEGAHLE_BTC_BG_SCALE_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.22);
                env.cpu.regs_mut()[2] = sx.to_bits();
                log!("BTC NATIVE VISUAL: BG setScale -> {}", sx);
            }

            if btc_sel_name == "setScaleX:" {
                let sx = std::env::var("MEGAHLE_BTC_BG_SCALE_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.22);
                env.cpu.regs_mut()[2] = sx.to_bits();
                log!("BTC NATIVE VISUAL: BG setScaleX -> {}", sx);
            }

            if btc_sel_name == "setScaleY:" {
                let sy = std::env::var("MEGAHLE_BTC_BG_SCALE_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.16);
                env.cpu.regs_mut()[2] = sy.to_bits();
                log!("BTC NATIVE VISUAL: BG setScaleY -> {}", sy);
            }

            if btc_sel_name == "setPosition:" {
                let x = std::env::var("MEGAHLE_BTC_BG_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(512.0);
                let y = std::env::var("MEGAHLE_BTC_BG_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(384.0);
                env.cpu.regs_mut()[2] = x.to_bits();
                env.cpu.regs_mut()[3] = y.to_bits();
                log!("BTC NATIVE VISUAL: BG setPosition -> ({}, {})", x, y);
            }
        }

        // UI: make CCMenu/CCMenuItem things bigger and push them downward a bit.
        if receiver != nil
            && (btc_recv_class.contains("CCMenu")
                || btc_recv_class.contains("MenuItem")
                || btc_recv_class.contains("Button"))
        {
            if btc_sel_name == "setScale:"
                || btc_sel_name == "setScaleX:"
                || btc_sel_name == "setScaleY:"
            {
                let ui_scale = std::env::var("MEGAHLE_BTC_UI_SCALE")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.16);
                env.cpu.regs_mut()[2] = ui_scale.to_bits();

                if std::env::var("MEGAHLE_BTC_NATIVE_VISUAL_LOG").is_ok() {
                    log!("BTC NATIVE VISUAL: UI {} {:?} -> {}", btc_sel_name, receiver, ui_scale);
                }
            }

            if btc_sel_name == "setPosition:" {
                let dy = std::env::var("MEGAHLE_BTC_UI_Y_OFFSET")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(-28.0);

                let old_y = f32::from_bits(env.cpu.regs()[3]);
                env.cpu.regs_mut()[3] = (old_y + dy).to_bits();

                if std::env::var("MEGAHLE_BTC_NATIVE_VISUAL_LOG").is_ok() {
                    log!("BTC NATIVE VISUAL: UI move {:?} y {} -> {}", receiver, old_y, old_y + dy);
                }
            }
        }

        // Cookie/ragdoll: remember the PhysicEntity pieces, enlarge them, and clamp them inside the box.
        if receiver != nil
            && btc_recv_class == "PhysicEntity"
            && btc_sel_name == "setPosition:"
        {
            let addr = format!("{:08x}", receiver.to_bits());

            let mut map: Vec<String> = std::env::var("MEGAHLE_BTC_RAGDOLL_ENTITY_MAP")
                .unwrap_or_default()
                .split(',')
                .filter(|v| !v.trim().is_empty())
                .map(|v| v.trim().to_string())
                .collect();

            let new_entity;
            let idx = if let Some(i) = map.iter().position(|v| v == &addr) {
                new_entity = false;
                i
            } else {
                new_entity = true;
                map.push(addr.clone());
                std::env::set_var("MEGAHLE_BTC_RAGDOLL_ENTITY_MAP", map.join(","));
                map.len() - 1
            };

            // Scale each ragdoll entity once.
            if new_entity && idx < 8 {
                let cookie_scale = std::env::var("MEGAHLE_BTC_COOKIE_SCALE")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.18);

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                log!("BTC NATIVE VISUAL: scale ragdoll idx={} entity={} -> {}", idx, addr, cookie_scale);
                let _: () = msg_send_no_type_checking(env, (receiver, scale_sel, cookie_scale));

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }

            // Clamp all ragdoll pieces into the visual cardboard box bounds.
            if idx < 8 {
                let min_x = std::env::var("MEGAHLE_BTC_COOKIE_MIN_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(185.0);
                let max_x = std::env::var("MEGAHLE_BTC_COOKIE_MAX_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(980.0);
                let min_y = std::env::var("MEGAHLE_BTC_COOKIE_MIN_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(105.0);
                let max_y = std::env::var("MEGAHLE_BTC_COOKIE_MAX_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(650.0);

                let x = f32::from_bits(env.cpu.regs()[2]);
                let y = f32::from_bits(env.cpu.regs()[3]);

                let nx = x.clamp(min_x, max_x);
                let ny = y.clamp(min_y, max_y);

                env.cpu.regs_mut()[2] = nx.to_bits();
                env.cpu.regs_mut()[3] = ny.to_bits();

                if std::env::var("MEGAHLE_BTC_NATIVE_VISUAL_LOG").is_ok() && (x != nx || y != ny) {
                    log!(
                        "BTC NATIVE VISUAL: clamp ragdoll idx={} entity={} ({}, {}) -> ({}, {})",
                        idx,
                        addr,
                        x,
                        y,
                        nx,
                        ny
                    );
                }
            }
        }
    }

    // MEGAHLE_BTC_FAST_NATIVE_TARGET
    // BTC Sports: title-skip visual compatibility preset.
    // Hard target: native-looking gameplay screen, not selector archaeology.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FAST_NATIVE_TARGET").is_ok()
    {
        // Remember likely BG sprite after GameManager background query.
        if btc_recv_class == "GameManager"
            && (btc_sel_name == "backgroundSpriteName" || btc_sel_name == "currentBackground")
        {
            std::env::set_var("MEGAHLE_BTC_FAST_EXPECT_BG", "1");
        }

        if receiver != nil
            && btc_recv_class == "CCSprite"
            && btc_sel_name == "initWithFile:"
            && std::env::var("MEGAHLE_BTC_FAST_EXPECT_BG").is_ok()
        {
            std::env::remove_var("MEGAHLE_BTC_FAST_EXPECT_BG");
            std::env::set_var("MEGAHLE_BTC_FAST_BG_SPRITE", format!("{}", receiver.to_bits()));
            log!("BTC FAST TARGET: remembered BG sprite {:?}", receiver);
        }

        let bg_bits = std::env::var("MEGAHLE_BTC_FAST_BG_SPRITE")
            .ok()
            .and_then(|v| v.parse::<u32>().ok())
            .unwrap_or(0);

        let is_bg = receiver != nil && bg_bits != 0 && receiver.to_bits() == bg_bits;

        // Stretch ONLY background.
        if is_bg {
            if btc_sel_name == "setScale:" || btc_sel_name == "setScaleX:" {
                let sx = std::env::var("MEGAHLE_BTC_FAST_BG_SCALE_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.46);
                env.cpu.regs_mut()[2] = sx.to_bits();
                log!("BTC FAST TARGET: BG scale X -> {}", sx);
            }

            if btc_sel_name == "setScaleY:" {
                let sy = std::env::var("MEGAHLE_BTC_FAST_BG_SCALE_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(1.24);
                env.cpu.regs_mut()[2] = sy.to_bits();
                log!("BTC FAST TARGET: BG scale Y -> {}", sy);
            }

            if btc_sel_name == "setPosition:" {
                let x = std::env::var("MEGAHLE_BTC_FAST_BG_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(512.0);
                let y = std::env::var("MEGAHLE_BTC_FAST_BG_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(350.0);
                env.cpu.regs_mut()[2] = x.to_bits();
                env.cpu.regs_mut()[3] = y.to_bits();
            }
        }

        // Scale and lower UI-looking sprites: money, menu, top buttons, reset tag.
        if receiver != nil
            && btc_recv_class == "CCSprite"
            && !is_bg
            && btc_sel_name == "setPosition:"
        {
            let x = f32::from_bits(env.cpu.regs()[2]);
            let y = f32::from_bits(env.cpu.regs()[3]);

            let looks_like_ui = y > 650.0 || x < 120.0 || x > 900.0;

            if looks_like_ui {
                let dy = std::env::var("MEGAHLE_BTC_FAST_UI_Y_OFFSET")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(-42.0);

                env.cpu.regs_mut()[3] = (y + dy).to_bits();

                let addr = format!("{:08x}", receiver.to_bits());
                let key = format!("MEGAHLE_BTC_FAST_UI_SCALED_{}", addr);

                if std::env::var(&key).is_err() {
                    std::env::set_var(&key, "1");

                    let saved_r0_r3 = [
                        env.cpu.regs()[0],
                        env.cpu.regs()[1],
                        env.cpu.regs()[2],
                        env.cpu.regs()[3],
                    ];

                    let sc = std::env::var("MEGAHLE_BTC_FAST_UI_SCALE")
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(1.22);

                    let scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                    let _: () = msg_send_no_type_checking(env, (receiver, scale_sel, sc));

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                    log!("BTC FAST TARGET: scaled UI sprite 0x{} -> {}", addr, sc);
                }
            }
        }

        // Hard-lock ragdoll pieces into a contained native-ish right-side pose.
        if receiver != nil
            && btc_recv_class == "PhysicEntity"
        {
            let addr = format!("{:08x}", receiver.to_bits());

            let mut map: Vec<String> = std::env::var("MEGAHLE_BTC_FAST_RAGDOLL_MAP")
                .unwrap_or_default()
                .split(',')
                .filter(|v| !v.trim().is_empty())
                .map(|v| v.trim().to_string())
                .collect();

            let idx = if let Some(i) = map.iter().position(|v| v == &addr) {
                i
            } else {
                map.push(addr.clone());
                std::env::set_var("MEGAHLE_BTC_FAST_RAGDOLL_MAP", map.join(","));
                map.len() - 1
            };

            if btc_sel_name == "update:" {
                // Freeze ragdoll physics after creation so it stays contained.
                return;
            }

            if btc_sel_name == "setRotation:" {
                let rot = std::env::var(format!("MEGAHLE_BTC_FAST_ROT{}", idx))
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(0.0);
                env.cpu.regs_mut()[2] = rot.to_bits();
            }

            if btc_sel_name == "setPosition:" {
                // Cocos bottom-left coordinate system, iPad 1024x768 target.
                // First six PhysicEntity objects are the cookie/ragdoll pieces.
                let defaults: [(f32, f32); 8] = [
                    (790.0, 385.0), // head-ish
                    (790.0, 270.0), // body-ish
                    (710.0, 285.0), // left hand
                    (880.0, 285.0), // right hand
                    (745.0, 130.0), // left shoe
                    (845.0, 130.0), // right shoe
                    (790.0, 270.0),
                    (790.0, 270.0),
                ];

                if idx < defaults.len() {
                    let (dx, dy) = defaults[idx];

                    let x = std::env::var(format!("MEGAHLE_BTC_FAST_X{}", idx))
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(dx);

                    let y = std::env::var(format!("MEGAHLE_BTC_FAST_Y{}", idx))
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(dy);

                    env.cpu.regs_mut()[2] = x.to_bits();
                    env.cpu.regs_mut()[3] = y.to_bits();

                    let key = format!("MEGAHLE_BTC_FAST_RAGDOLL_SCALED_{}", addr);
                    if std::env::var(&key).is_err() {
                        std::env::set_var(&key, "1");

                        let saved_r0_r3 = [
                            env.cpu.regs()[0],
                            env.cpu.regs()[1],
                            env.cpu.regs()[2],
                            env.cpu.regs()[3],
                        ];

                        let sc = std::env::var("MEGAHLE_BTC_FAST_COOKIE_SCALE")
                            .ok()
                            .and_then(|v| v.parse::<f32>().ok())
                            .unwrap_or(1.28);

                        let scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
                        let _: () = msg_send_no_type_checking(env, (receiver, scale_sel, sc));

                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                        log!("BTC FAST TARGET: ragdoll idx={} entity=0x{} pos=({}, {}) scale={}", idx, addr, x, y, sc);
                    }
                }
            }
        }
    }

    // MEGAHLE_BTC_FORCE_GAMEMANAGER_BACKGROUND_GETTER
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_GAMEMANAGER_BG").is_ok()
        && btc_recv_class == "GameManager"
        && (btc_sel_name == "backgroundSpriteName" || btc_sel_name == "BackgroundSpriteName")
    {
        let forced = std::env::var("MEGAHLE_BTC_BACKGROUND_STATE")
            .unwrap_or_else(|_| "BG_box.png".to_string());
        let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, forced.clone());
        log!("BTC GAMEMANAGER FORCE: backgroundSpriteName -> {}", forced);
        env.cpu.regs_mut()[0] = ns.to_bits();
        return;
    }

    // MEGAHLE_BTC_INSERT_BG_BEFORE_GAMEMENU
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_INSERT_BG_BEFORE_MENU").is_ok()
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "addChild:z:" || btc_sel_name == "addChild:z:tag:" || btc_sel_name == "insertChild:z:")
        && env.cpu.regs()[2] != 0
        && env.cpu.regs()[3] == 0x00000065
        && std::env::var("MEGAHLE_BTC_PREMENU_BG_DONE").is_err()
    {
        std::env::set_var("MEGAHLE_BTC_PREMENU_BG_DONE", "1");

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let file_name = std::env::var("MEGAHLE_BTC_BACKGROUND")
            .unwrap_or_else(|_| "iPad_BG_box.png".to_string());
        let x: f32 = std::env::var("MEGAHLE_BTC_BG_X").ok().and_then(|v| v.parse().ok()).unwrap_or(320.0);
        let y: f32 = std::env::var("MEGAHLE_BTC_BG_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(240.0);
        let scale: f32 = std::env::var("MEGAHLE_BTC_BG_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(0.625);
        let bg_z: i32 = std::env::var("MEGAHLE_BTC_BG_Z").ok().and_then(|v| v.parse().ok()).unwrap_or(0);

        let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
        let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);

        let string_sel = env.objc.register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);
        let alloc_sel = env.objc.register_host_selector("alloc".to_string(), &mut env.mem);
        let init_file_sel = env.objc.register_host_selector("initWithFile:".to_string(), &mut env.mem);
        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);
        let add_sel = env.objc.register_host_selector("addChild:z:tag:".to_string(), &mut env.mem);

        let cstr = env.mem.alloc_and_write_cstr(file_name.as_bytes()).cast_const();
        let ns_file: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));

        let bg_alloc: id = msg_send_no_type_checking(env, (sprite_cls, alloc_sel));
        let bg: id = msg_send_no_type_checking(env, (bg_alloc, init_file_sel, ns_file));

        log!(
            "BTC PREMENU BG: inserting {} sprite={:?} z={} before GameMenuMain add",
            file_name,
            bg,
            bg_z
        );

        if bg != nil {
            let _: () = msg_send_no_type_checking(env, (bg, set_pos_sel, x, y));
            let _: () = msg_send_no_type_checking(env, (bg, set_scale_sel, scale));
            let _: () = msg_send_no_type_checking(env, (receiver, add_sel, bg, bg_z, 424243i32));
        }

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
    }

    // MEGAHLE_BTC_FORCE_SETGRAVITY_ARG
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_BOX2D_GRAVITY").is_ok()
        && btc_sel_name == "setGravity:"
    {
        let gx: f32 = std::env::var("MEGAHLE_BTC_GRAVITY_X")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0.0);
        let gy: f32 = std::env::var("MEGAHLE_BTC_GRAVITY_Y")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(-25.0);

        log!("BTC FORCE Box2D setGravity: -> ({}, {})", gx, gy);
        env.cpu.regs_mut()[2] = gx.to_bits();
        env.cpu.regs_mut()[3] = gy.to_bits();
    }

    // MEGAHLE_BTC_CALL_SELECTBACKGROUND_BEFORE_GAMELAYER
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_SELECT_BACKGROUND").is_ok()
        && btc_recv_class == "GameLayer"
        && btc_sel_name == "init"
        && std::env::var("MEGAHLE_BTC_SELECT_BACKGROUND_DONE").is_err()
    {
        std::env::set_var("MEGAHLE_BTC_SELECT_BACKGROUND_DONE", "1");

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let gm_cls = env.objc.get_known_class("GameManager", &mut env.mem);
        let shared_sel = env.objc.register_host_selector("sharedGameManager".to_string(), &mut env.mem);
        let select_sel = env.objc.register_host_selector("selectBackground:".to_string(), &mut env.mem);

        let bg_index: i32 = std::env::var("MEGAHLE_BTC_SELECT_BACKGROUND_INDEX")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);

        let gm: id = msg_send_no_type_checking(env, (gm_cls, shared_sel));
        log!("BTC FORCE SELECTBACKGROUND: gm={:?} selectBackground:{}", gm, bg_index);

        if gm != nil {
            let _: () = msg_send_no_type_checking(env, (gm, select_sel, bg_index));
        }

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
    }

    // MEGAHLE_BTC_ANY_TOUCHEND_ACTION_KEY
    // Debug/proof path: call a remembered BTC NSInvocation action with the REAL sender.
    // This is different from the old nil-sender call.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && btc_recv_class == "EAGLView"
        && btc_sel_name == "touchesEnded:withEvent:"
    {
        if let Ok(key) = std::env::var("MEGAHLE_BTC_ANY_TOUCHEND_ACTION_KEY") {
            fn btc_env_id(name: &str) -> Option<id> {
                let s = std::env::var(name).ok()?;
                let s = s.trim().trim_start_matches("0x");
                let bits = u32::from_str_radix(s, 16).ok()?;
                Some(crate::mem::MutPtr::from_bits(bits))
            }

            let selector_name = std::env::var(format!("MEGAHLE_BTC_ACTION_SELECTOR_{}", key)).ok();
            let target = btc_env_id(&format!("MEGAHLE_BTC_ACTION_TARGET_{}", key));
            let sender = btc_env_id(&format!("MEGAHLE_BTC_ACTION_SENDER_{}", key)).unwrap_or(nil);

            if let (Some(selector_name), Some(target)) = (selector_name, target) {
                let sel = env.objc.register_host_selector(selector_name.clone(), &mut env.mem);
                log!(
                    "BTC REAL SENDER ACTION: key={} selector={} target={:?} sender={:?}",
                    key,
                    selector_name,
                    target,
                    sender
                );
                let _: () = msg_send_no_type_checking(env, (target, sel, sender));
            } else {
                log!("BTC REAL SENDER ACTION: missing action info for key={}", key);
            }
        }
    }

    // MEGAHLE_BTC_ANY_TOUCHEND_ACTION_TEST
    // Debug path: prove touchesEnded can call a remembered BTC menu action.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && btc_recv_class == "EAGLView"
        && btc_sel_name == "touchesEnded:withEvent:"
    {
        if let Ok(action) = std::env::var("MEGAHLE_BTC_ANY_TOUCHEND_ACTION") {
            if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_ACTION_TARGET") {
                if let Ok(bits) = u32::from_str_radix(bits_s.trim(), 16) {
                    let target: id = crate::mem::MutPtr::from_bits(bits);
                    let sel = env.objc.register_host_selector(action.clone(), &mut env.mem);

                    log!("BTC ANY TOUCHEND ACTION: calling {} on target={:?}", action, target);

                    if target != nil {
                        if action.ends_with(':') {
                            let _: () = msg_send_no_type_checking(env, (target, sel, nil));
                        } else {
                            let _: () = msg_send_no_type_checking(env, (target, sel));
                        }
                    }
                }
            } else {
                log!("BTC ANY TOUCHEND ACTION: missing MEGAHLE_BTC_ACTION_TARGET");
            }
        }
    }

        // BTC_QUEUE_CREATE_MATERIAL_ON_TOUCHEND
    // Queue weapon spawn from gameplay tap. Do NOT call createMaterial inside the touch handler
    // and do NOT return; we let normal input continue.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_QUEUE_CREATE_MATERIAL_ON_TOUCHEND").is_ok()
        && btc_sel_name == "touchesEnded:withEvent:"
        && std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").is_ok()
        && std::env::var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY").is_err()
        && std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_err()
        && std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_err()
    {
        let raw_x_opt = std::env::var("MEGAHLE_BTC_LAST_TOUCH_X").ok().and_then(|v| v.parse::<f32>().ok());
        let raw_y_opt = std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y").ok().and_then(|v| v.parse::<f32>().ok());

        if let (Some(raw_x), Some(raw_y)) = (raw_x_opt, raw_y_opt) {
            // Skip the menu button zone. Previous logs show menu-button taps around x 270-300, y 450-ish.
            let near_menu_button = raw_x >= 240.0 && raw_x <= 350.0 && raw_y >= 400.0 && raw_y <= 490.0;

            if !near_menu_button {
                let game_h: f32 = std::env::var("MEGAHLE_BTC_GAME_TOUCH_HEIGHT")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(320.0);

                let mode = std::env::var("MEGAHLE_BTC_CREATE_MATERIAL_COORD_MODE").unwrap_or_else(|_| "flipped320".to_string());

                let (spawn_x, spawn_y) = match mode.as_str() {
                    // Current mode: y = 320 - raw_y
                    "flipped320" => (raw_x, game_h - raw_y),

                    // iOS/Cocos style may already be bottom-left after touchHLE conversion.
                    "raw" => (raw_x, raw_y),

                    // Some paths are landscape-swapped.
                    "swap" => (raw_y, raw_x),

                    // Swapped + flipped.
                    "swapflipped" => (raw_y, 480.0 - raw_x),

                    // Force center-ish spawn to prove createMaterial works independent of touch coords.
                    "center" => (240.0, 160.0),

                    _ => (raw_x, game_h - raw_y),
                };

                let spawn_x = spawn_x.clamp(0.0, 480.0);
                let spawn_y = spawn_y.clamp(0.0, 320.0);

                std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_X", spawn_x.to_string());
                std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_Y", spawn_y.to_string());
                std::env::set_var("MEGAHLE_BTC_PENDING_CREATE_MATERIAL_DELAY", "1");

                log!(
                    "BTC CREATE MATERIAL QUEUED: item={} id={} point=({}, {}) raw=({}, {})",
                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ITEM").unwrap_or_default(),
                    std::env::var("MEGAHLE_BTC_SELECTED_MATERIAL_ID").unwrap_or_default(),
                    spawn_x,
                    spawn_y,
                    raw_x,
                    raw_y
                );
            } else {
                log!("BTC CREATE MATERIAL SKIP: menu button zone raw=({}, {})", raw_x, raw_y);
            }
        }
    }

// MEGAHLE_BTC_REGION_ACTIONS_AND_COOKIE_HIT
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
        fn btc_env_f32(name: &str, default: f32) -> f32 {
            std::env::var(name).ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(default)
        }

        fn btc_last_touch_xy() -> Option<(f32, f32)> {
            let x = std::env::var("MEGAHLE_BTC_LAST_TOUCH_X").ok()?.parse::<f32>().ok()?;
            let y = std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y").ok()?.parse::<f32>().ok()?;
            Some((x, y))
        }

        fn btc_in_box(x: f32, y: f32, prefix: &str, default: (f32, f32, f32, f32)) -> bool {
            let x1 = btc_env_f32(&format!("{}_X1", prefix), default.0);
            let y1 = btc_env_f32(&format!("{}_Y1", prefix), default.1);
            let x2 = btc_env_f32(&format!("{}_X2", prefix), default.2);
            let y2 = btc_env_f32(&format!("{}_Y2", prefix), default.3);
            x >= x1 && x <= x2 && y >= y1 && y <= y2
        }

        // Direct region buttons. This bypasses broken KKInput node hit-testing only for known UI areas.
        if std::env::var("MEGAHLE_BTC_REGION_ACTIONS_OLD_DISABLED").is_ok()
            && btc_recv_class == "EAGLView"
            && btc_sel_name == "touchesEnded:withEvent:"
        {
            if let Some((x, y)) = btc_last_touch_xy() {
                log!("BTC OLD REGION TAP: ended at x={} y={}", x, y);

                let target_opt = std::env::var("MEGAHLE_BTC_ACTION_TARGET")
                    .ok()
                    .and_then(|s| u32::from_str_radix(s.trim(), 16).ok())
                    .map(crate::mem::MutPtr::from_bits);

                // Tune these boxes with env vars if needed.
                // Defaults are for 640x480 logical space.
                if btc_in_box(x, y, "MEGAHLE_BTC_MENU_BOX", (555.0, 380.0, 640.0, 480.0)) {
                    if let Some(target) = target_opt {
                        let sel = env.objc.register_host_selector("menuButtonTapped:".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION: menuButtonTapped: target={:?}", target);
                        let _: () = msg_send_no_type_checking(env, (target, sel, nil));
                    }
                }

                if btc_in_box(x, y, "MEGAHLE_BTC_GUMMY_BOX", (470.0, 70.0, 590.0, 190.0)) {
                    std::env::set_var("MEGAHLE_BTC_GUMMY_SKIN_ACTIVE", "1");
                    log!("BTC REGION ACTION: gummy skin active");

                    if let Some(target) = target_opt {
                        // setHeadSkin is present in the binary and is safer than guessing applyRagdollSkin: args.
                        let sel = env.objc.register_host_selector("setHeadSkin".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION: trying setHeadSkin target={:?}", target);
                        let _: () = msg_send_no_type_checking(env, (target, sel));
                    }
                }
            }
        }


        // MEGAHLE_BTC_FORCE_TOUCHES_TO_EAGLVIEW
        // Real input fix: for BTC, touchesMoved/touchesEnded are sometimes routed
        // to UIWindow/UIApplication instead of the GL view. Re-dispatch those exact
        // UITouch/UIEvent objects to the remembered EAGLView so CCTouchDispatcher
        // and KKInputTouch see a complete began/moved/ended stream.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
            if btc_recv_class == "EAGLView" && receiver != nil {
                let ptr_s = format!("{:?}", receiver);
                std::env::set_var("MEGAHLE_BTC_EAGLVIEW", ptr_s.trim_start_matches("0x"));
            }

            if std::env::var("MEGAHLE_BTC_FORCE_TOUCHES_TO_EAGLVIEW").is_ok()
                && btc_recv_class == "UIWindow"
                && (
                    btc_sel_name == "touchesBegan:withEvent:" ||
                    btc_sel_name == "touchesMoved:withEvent:" ||
                    btc_sel_name == "touchesEnded:withEvent:" ||
                    btc_sel_name == "touchesCancelled:withEvent:"
                )
            {
                if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_EAGLVIEW") {
                    if let Ok(bits) = u32::from_str_radix(bits_s.trim().trim_start_matches("0x"), 16) {
                        let eagl: id = crate::mem::MutPtr::from_bits(bits);
                        if eagl != nil {
                            let touches: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                            let event: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[3]);
                            let sel = env.objc.register_host_selector(btc_sel_name.clone(), &mut env.mem);

                            log!(
                                "BTC TOUCH REDISPATCH: {} UIWindow {:?} -> EAGLView {:?}",
                                btc_sel_name,
                                receiver,
                                eagl
                            );

                            let _: () = msg_send_no_type_checking(env, (eagl, sel, touches, event));
                            env.cpu.regs_mut()[0] = 0;
                            return;
                        }
                    }
                }

                log!("BTC TOUCH REDISPATCH: missing remembered EAGLView for {}", btc_sel_name);
            }
        }

        // BTC remember the real GameMenuMain too.
        if btc_recv_class == "GameMenuMain" && receiver != nil {
            let ptr_s = format!("{:?}", receiver).trim_start_matches("0x").to_string();
            std::env::set_var("MEGAHLE_BTC_GAMEMENU", ptr_s.clone());
            if std::env::var("MEGAHLE_BTC_ACTION_TARGET").is_err() {
                std::env::set_var("MEGAHLE_BTC_ACTION_TARGET", ptr_s);
            }
        }

        // MEGAHLE_BTC_REGION_ACTIONS_V2
        // Remember the real GameLayer so gummy skin can hit the object that owns setHeadSkin/refreshRagdoll.
        if btc_recv_class == "GameLayer" && receiver != nil {
            let ptr_s = format!("{:?}", receiver);
            let ptr_s = ptr_s.trim_start_matches("0x").to_string();
            std::env::set_var("MEGAHLE_BTC_GAMELAYER", ptr_s.clone());
            if std::env::var("MEGAHLE_BTC_ACTION_TARGET").is_err() {
                std::env::set_var("MEGAHLE_BTC_ACTION_TARGET", ptr_s);
                log!("BTC REGION ACTION: default target = GameLayer {}", std::env::var("MEGAHLE_BTC_ACTION_TARGET").unwrap_or_default());
            }
        }

        fn btc_id_from_env(name: &str) -> Option<id> {
            let s = std::env::var(name).ok()?;
            let s = s.trim().trim_start_matches("0x");
            let bits = u32::from_str_radix(s, 16).ok()?;
            Some(crate::mem::MutPtr::from_bits(bits))
        }

        // MEGAHLE_BTC_MJ_FORCE_BUTTONS
        // MJ-style BTC force path: ignore broken node hit-tests and call the real remembered
        // menu/cookie/gummy callbacks from raw tap regions.
        if std::env::var("MEGAHLE_BTC_MJ_FORCE_BUTTONS").is_ok()
            && btc_recv_class == "EAGLView"
            && btc_sel_name == "touchesEnded:withEvent:"
        {
            fn btc_call_remembered_action(
                env: &mut crate::Environment,
                key: &str,
                fallback_selector: &str,
                fallback_target_envs: &[&str],
            ) -> bool {
                let selector_name = std::env::var(format!("MEGAHLE_BTC_ACTION_SELECTOR_{}", key))
                    .unwrap_or_else(|_| fallback_selector.to_string());

                let target = btc_id_from_env(&format!("MEGAHLE_BTC_ACTION_TARGET_{}", key))
                    .or_else(|| {
                        for name in fallback_target_envs {
                            if let Some(v) = btc_id_from_env(name) {
                                return Some(v);
                            }
                        }
                        None
                    });

                let sender = btc_id_from_env(&format!("MEGAHLE_BTC_ACTION_SENDER_{}", key))
                    .unwrap_or(nil);

                if let Some(target) = target {
                    let sel = env.objc.register_host_selector(selector_name.clone(), &mut env.mem);
                    log!(
                        "BTC MJ FORCE BUTTON: key={} selector={} target={:?} sender={:?}",
                        key,
                        selector_name,
                        target,
                        sender
                    );

                    if selector_name.ends_with(':') {
                        let _: () = msg_send_no_type_checking(env, (target, sel, sender));
                    } else {
                        let _: () = msg_send_no_type_checking(env, (target, sel));
                    }
                    return true;
                }

                log!(
                    "BTC MJ FORCE BUTTON: key={} missing target for selector={}",
                    key,
                    selector_name
                );
                false
            }

            if let Some((x, y)) = btc_last_touch_xy() {
                log!("BTC MJ FORCE TAP: x={} y={} menu={} cookie={} gummy={} refresh={}",
                    x,
                    y,
                    btc_in_box(x, y, "MEGAHLE_BTC_MENU_BOX", (690.0, 430.0, 880.0, 560.0)),
                    btc_in_box(x, y, "MEGAHLE_BTC_COOKIE_BUTTON_BOX", (360.0, 410.0, 515.0, 560.0)),
                    btc_in_box(x, y, "MEGAHLE_BTC_GUMMY_BOX", (500.0, 410.0, 675.0, 560.0)),
                    btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX", (0.0, 0.0, 160.0, 170.0))
                        || btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX_ALT", (0.0, 590.0, 190.0, 768.0))
                );

                // These are raw 1024x768-ish coords from the current clean orientation.
                if btc_in_box(x, y, "MEGAHLE_BTC_MENU_BOX", (690.0, 430.0, 880.0, 560.0)) {
                    if btc_call_remembered_action(env, "MENU", "menuButtonTapped:", &["MEGAHLE_BTC_GAMEMENU", "MEGAHLE_BTC_ACTION_TARGET"]) {
                        env.cpu.regs_mut()[0] = 0;
                        return;
                    }
                }

                if btc_in_box(x, y, "MEGAHLE_BTC_COOKIE_BUTTON_BOX", (360.0, 410.0, 515.0, 560.0)) {
                    if btc_call_remembered_action(env, "COOKIE", "cookieButtonTapped:", &["MEGAHLE_BTC_GAMEMENU", "MEGAHLE_BTC_ACTION_TARGET"]) {
                        env.cpu.regs_mut()[0] = 0;
                        return;
                    }
                }

                if btc_in_box(x, y, "MEGAHLE_BTC_GUMMY_BOX", (500.0, 410.0, 675.0, 560.0)) {
                    if btc_call_remembered_action(env, "GUMMY", "gummyButtonTapped:", &["MEGAHLE_BTC_GAMEMENU", "MEGAHLE_BTC_ACTION_TARGET"]) {
                        env.cpu.regs_mut()[0] = 0;
                        return;
                    }
                }

                let refresh_hit =
                    btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX", (0.0, 0.0, 160.0, 170.0))
                    || btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX_ALT", (0.0, 590.0, 190.0, 768.0));

                if refresh_hit && std::env::var("MEGAHLE_BTC_MJ_FORCE_REFRESH").is_ok() {
                    if let Some(gl) = btc_id_from_env("MEGAHLE_BTC_GAMELAYER") {
                        let sel = env.objc.register_host_selector("refreshRagdoll".to_string(), &mut env.mem);
                        log!("BTC MJ FORCE BUTTON: refreshRagdoll GameLayer={:?}", gl);
                        let _: () = msg_send_no_type_checking(env, (gl, sel));
                        env.cpu.regs_mut()[0] = 0;
                        return;
                    }
                }
            }
        }

        // Extra post-region actions. The old path still calls menuButtonTapped:,
        // but openMenu is the selector that should visibly open the panel.
        if std::env::var("MEGAHLE_BTC_REGION_ACTIONS").is_ok()
            && btc_recv_class == "EAGLView"
            && btc_sel_name == "touchesEnded:withEvent:"
        {
            if let Some((x, y)) = btc_last_touch_xy() {
                if btc_in_box(x, y, "MEGAHLE_BTC_MENU_BOX", (220.0, 330.0, 240.0, 360.0)) {
                    if let Some(menu) = btc_id_from_env("MEGAHLE_BTC_GAMEMENU")
                        .or_else(|| btc_id_from_env("MEGAHLE_BTC_ACTION_TARGET"))
                    {
                        let load_sel = env.objc.register_host_selector("loadMenu".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: loadMenu GameMenuMain={:?}", menu);
                        let _: () = msg_send_no_type_checking(env, (menu, load_sel));

                        let sender_sel = env.objc.register_host_selector("menuButton".to_string(), &mut env.mem);
                        let sender: id = msg_send_no_type_checking(env, (menu, sender_sel));

                        let tap_sel = env.objc.register_host_selector("menuButtonTapped:".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: menuButtonTapped GameMenuMain={:?} sender={:?}", menu, sender);
                        let _: () = msg_send_no_type_checking(env, (menu, tap_sel, sender));

                        let open_sel = env.objc.register_host_selector("openMenu".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: openMenu GameMenuMain={:?}", menu);
                        let _: () = msg_send_no_type_checking(env, (menu, open_sel));
                    } else {
                        log!("BTC REGION ACTION V2: menu hit but missing GameMenuMain target");
                    }
                }

                // Bottom-left refresh button. Two boxes cover both possible Y origins.
                let refresh_hit =
                    btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX", (0.0, 0.0, 130.0, 150.0))
                    || btc_in_box(x, y, "MEGAHLE_BTC_REFRESH_BOX_ALT", (0.0, 330.0, 130.0, 480.0));

                if refresh_hit {
                    if let Some(gl) = btc_id_from_env("MEGAHLE_BTC_GAMELAYER")
                        .or_else(|| btc_id_from_env("MEGAHLE_BTC_ACTION_TARGET"))
                    {
                        let sel = env.objc.register_host_selector("refreshRagdoll".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: refreshRagdoll GameLayer={:?}", gl);
                        let _: () = msg_send_no_type_checking(env, (gl, sel));
                    } else {
                        log!("BTC REGION ACTION V2: refresh hit but missing GameLayer target");
                    }
                }

                if btc_in_box(x, y, "MEGAHLE_BTC_COOKIE_BUTTON_BOX", (380.0, 430.0, 500.0, 540.0)) {
                    if let Some(menu) = btc_id_from_env("MEGAHLE_BTC_GAMEMENU")
                        .or_else(|| btc_id_from_env("MEGAHLE_BTC_ACTION_TARGET"))
                    {
                        let sender_sel = env.objc.register_host_selector("cookieButton".to_string(), &mut env.mem);
                        let sender: id = msg_send_no_type_checking(env, (menu, sender_sel));

                        let tap_sel = env.objc.register_host_selector("cookieButtonTapped:".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: cookieButtonTapped GameMenuMain={:?} sender={:?}", menu, sender);
                        let _: () = msg_send_no_type_checking(env, (menu, tap_sel, sender));
                    } else {
                        log!("BTC REGION ACTION V2: cookie hit but missing GameMenuMain target");
                    }
                }

                if btc_in_box(x, y, "MEGAHLE_BTC_GUMMY_BOX", (245.0, 330.0, 270.0, 360.0)) {
                    if let Some(menu) = btc_id_from_env("MEGAHLE_BTC_GAMEMENU")
                        .or_else(|| btc_id_from_env("MEGAHLE_BTC_ACTION_TARGET"))
                    {
                        let sender_sel = env.objc.register_host_selector("gummyButton".to_string(), &mut env.mem);
                        let sender: id = msg_send_no_type_checking(env, (menu, sender_sel));

                        let tap_sel = env.objc.register_host_selector("gummyButtonTapped:".to_string(), &mut env.mem);
                        log!("BTC REGION ACTION V2: gummyButtonTapped GameMenuMain={:?} sender={:?}", menu, sender);
                        let _: () = msg_send_no_type_checking(env, (menu, tap_sel, sender));
                    } else {
                        log!("BTC REGION ACTION V2: gummy hit but missing GameMenuMain target");
                    }
                }
            }
        }

        // Cookie drag fallback. Only return true for phase 3 and only inside a tunable cookie box.
        // This is intentionally much narrower than the old touch-active fallback.
        if std::env::var("MEGAHLE_BTC_COOKIE_HIT_FALLBACK").is_ok()
            && receiver == nil
            && btc_sel_name == "isAnyTouchOnNode:touchPhase:"
        {
            let phase = env.cpu.regs()[3];
            if phase == 3 {
                if let Some((x, y)) = btc_last_touch_xy() {
                    if btc_in_box(x, y, "MEGAHLE_BTC_COOKIE_BOX", (70.0, 30.0, 330.0, 230.0)) {
                        let node: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                        log!("BTC COOKIE HIT FALLBACK: node={:?} phase={} x={} y={} -> true", node, phase, x, y);
                        env.cpu.regs_mut()[0] = 1;
                        return;
                    }
                }
            }
        }
    }



    // MEGAHLE_BTC_FORCE_CCMENU_ITEMFORTOUCH_MENU
    // BTC fast fix: coordinates are now landing on the menu button area, but
    // CCMenu itemForTouch still returns nil. Return the real remembered
    // CCMenuItemSprite sender so Cocos runs selected/activate normally.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_CCMENU_ITEMFORTOUCH_MENU").is_ok()
        && btc_recv_class == "CCMenu"
        && btc_sel_name == "itemForTouch:"
    {
        if let Ok(sender_s) = std::env::var("MEGAHLE_BTC_ACTION_SENDER_MENU") {
            let sender = sender_s.trim_start_matches("0x");
            if let Ok(sender_u32) = u32::from_str_radix(sender, 16) {
                log!("BTC FORCE CCMenu itemForTouch -> menu sender 0x{:08x}", sender_u32);
                env.cpu.regs_mut()[0] = sender_u32;
                return;
            }
        }
    }



    // MEGAHLE_BTC_SCALE_MAINSCREEN_LAYER
    // BTC draws title content in 320x480 coordinates. Scale the MainScreen node
    // up for the forced 1024x768 iPad surface.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_SCALE_MAINSCREEN_LAYER").is_ok()
        && btc_recv_class == "MainScreen"
        && btc_sel_name == "onEnter"
    {
        let sx: f32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_SCALE_X")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(2.4);
        let sy: f32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_SCALE_Y")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(2.4);
        let x: f32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_X")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0.0);
        let y: f32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_Y")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0.0);

        log!("BTC SCALE MAINSCREEN: scale=({}, {}) pos=({}, {})", sx, sy, x, y);
        let recv: crate::objc::id = crate::objc::id::from_bits(env.cpu.regs()[0]);
        let _: () = msg![env; recv setScaleX:sx];
        let _: () = msg![env; recv setScaleY:sy];
        let pos = crate::frameworks::core_graphics::CGPoint { x, y };
        let _: () = msg![env; recv setPosition:pos];
    }

    // MEGAHLE_BTC_FORCE_IPAD_VIEW_FRAME_1024x768
    // BTC iPad: the app keeps getting a portrait 768x1024 drawable even with --landscape-left.
    // Force the UIKit/EAGLView frame/bounds to real landscape, but do NOT force GL viewport.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_IPAD_VIEW_FRAME_1024x768").is_ok()
        && (
            btc_recv_class == "UIWindow"
            || btc_recv_class == "UIView"
            || btc_recv_class == "EAGLView"
        )
        && (
            btc_sel_name == "setFrame:"
            || btc_sel_name == "setBounds:"
        )
    {
        let w: f32 = std::env::var("MEGAHLE_BTC_VIEW_W")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1024.0);
        let h: f32 = std::env::var("MEGAHLE_BTC_VIEW_H")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(768.0);

        log!(
            "BTC FORCE IPAD VIEW FRAME {} {} -> CGRect(0,0,{},{})",
            btc_recv_class,
            btc_sel_name,
            w,
            h
        );

        // CGRect argument layout on ARM:
        // r0=self, r1=_cmd, r2=x, r3=y, then width/height continue on stack.
        // Do NOT write r4/r5.
        env.cpu.regs_mut()[2] = (0.0f32).to_bits();
        env.cpu.regs_mut()[3] = (0.0f32).to_bits();

        let sp = env.cpu.regs()[13];
        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(sp), w);
        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(sp + 4), h);
    }

if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
    && std::env::var("MEGAHLE_BTC_FORCE_IPAD_VIEW_FRAME_1024x768").is_ok()
    && btc_recv_class == "CCDirector"
    && (btc_sel_name == "reshapeProjection:" || btc_sel_name == "setViewport")
{
    // Force the projection/reshape to use (0,0) as origin with full 1024x768.
    // CGSize argument is in r2 (width) and r3 (height).
    let w: f32 = 1024.0;
    let h: f32 = 768.0;
    env.cpu.regs_mut()[2] = w.to_bits();
    env.cpu.regs_mut()[3] = h.to_bits();
    log!("BTC FORCE GL ORIGIN: CCDirector {} -> size ({}, {})", btc_sel_name, w, h);
}
    // MEGAHLE_BTC_FORCE_KKSTARTUP_NO_INTERNAL_ROTATE
    // BTC iPad fix attempt:
    // The host/screen needs to be landscape, but Kobold2D's DeviceOrientation.LandscapeLeft
    // then rotates the Cocos scene inside that landscape surface. Force startup config to
    // not do the internal CCDirector rotation.
    // MEGAHLE_BTC_FORCE_KKSTARTUP_NO_INTERNAL_ROTATE
if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
    && std::env::var("MEGAHLE_BTC_FORCE_KKSTARTUP_NO_INTERNAL_ROTATE").is_ok()
    && (btc_recv_class == "KKStartupConfig" || btc_recv_class == "CCDirector")
{
    if btc_sel_name == "setDeviceOrientation:" {
        log!("BTC KKStartupConfig/CCDirector: force setDeviceOrientation: Portrait(1)");
        env.cpu.regs_mut()[2] = 1;
    }


        if btc_sel_name == "setAutorotationType:" {
            // Autorotation.None = 0.
            log!("BTC KKStartupConfig: force setAutorotationType: None(0)");
            env.cpu.regs_mut()[2] = 0;
        }

        if btc_sel_name == "setShouldAutorotateToLandscapeOrientations:" {
            log!("BTC KKStartupConfig: force landscape autorotate false");
            env.cpu.regs_mut()[2] = 0;
        }

        if btc_sel_name == "setShouldAutorotateToPortraitOrientations:" {
            log!("BTC KKStartupConfig: force portrait autorotate true");
            env.cpu.regs_mut()[2] = 1;
        }
    }


    // MEGAHLE_BTC_VISUAL_SCALE_FIX
    // BTC iPad visual tuning after orientation is mostly sane.
    // Scale the game scene/background a bit and make the UI/menu easier to see.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_VISUAL_SCALE_FIX").is_ok()
        && btc_sel_name == "onEnter"
    {
        if btc_recv_class == "GameLayer" {
            let sx = std::env::var("MEGAHLE_BTC_GAMELAYER_SCALE_X")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(1.08);
            let sy = std::env::var("MEGAHLE_BTC_GAMELAYER_SCALE_Y")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(1.14);

            log!("BTC VISUAL SCALE: GameLayer setScaleX={} setScaleY={}", sx, sy);
            let recv: crate::objc::id = crate::objc::id::from_bits(env.cpu.regs()[0]);
            let _: () = msg![env; recv setScaleX:sx];
            let _: () = msg![env; recv setScaleY:sy];
        }

        if btc_recv_class == "GameMenuMain" {
            let s = std::env::var("MEGAHLE_BTC_MENU_SCALE")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(1.28);

            log!("BTC VISUAL SCALE: GameMenuMain setScale={}", s);
            let recv: crate::objc::id = crate::objc::id::from_bits(env.cpu.regs()[0]);
            let _: () = msg![env; recv setScale:s];
        }

        // Scale menu buttons/items individually, not the whole GameMenuMain parent.
        // Scaling the parent shoves/crops the UI.
        if btc_recv_class == "CCMenuItemSprite" {
            let s = std::env::var("MEGAHLE_BTC_MENUITEM_SCALE")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(1.25);

            log!("BTC VISUAL SCALE: CCMenuItemSprite setScale={}", s);
            let recv: crate::objc::id = crate::objc::id::from_bits(env.cpu.regs()[0]);
            let _: () = msg![env; recv setScale:s];
        }

        // Try the likely physics/body-part classes. If these do not fire, we trace exact classes next.
        if btc_recv_class.contains("Physic")
            || btc_recv_class.contains("Physics")
            || btc_recv_class.contains("Entity")
            || btc_recv_class.contains("BodyPart")
        {
            let s = std::env::var("MEGAHLE_BTC_COOKIE_SCALE")
                .ok()
                .and_then(|v| v.parse::<f32>().ok())
                .unwrap_or(1.45);

            let ptr = env.cpu.regs()[0];
            let slots = [
                &BTC_PHYSIC_ENTITY_0,
                &BTC_PHYSIC_ENTITY_1,
                &BTC_PHYSIC_ENTITY_2,
                &BTC_PHYSIC_ENTITY_3,
                &BTC_PHYSIC_ENTITY_4,
                &BTC_PHYSIC_ENTITY_5,
                &BTC_PHYSIC_ENTITY_6,
                &BTC_PHYSIC_ENTITY_7,
            ];

            let mut known = false;
            for slot in slots {
                if slot.load(std::sync::atomic::Ordering::Relaxed) == ptr {
                    known = true;
                }
            }
            if !known {
                for slot in slots {
                    if slot.compare_exchange(
                        0,
                        ptr,
                        std::sync::atomic::Ordering::Relaxed,
                        std::sync::atomic::Ordering::Relaxed,
                    ).is_ok() {
                        log!("BTC PHYSIC REGISTER: {} node=0x{:08x}", btc_recv_class, ptr);
                        break;
                    }
                }
            }

            log!("BTC VISUAL SCALE: {} setScale={}", btc_recv_class, s);
            let recv: crate::objc::id = crate::objc::id::from_bits(ptr);
            let _: () = msg![env; recv setScale:s];
        }
    }


    // MEGAHLE_BTC_KKTOUCH_LATCH
    // BTC: KKInputTouch exists, but anyTouchBeganThisFrame/isAnyTouchOnNode stay false.
    // Latch real UIKit/EAGLView touch events and feed the KKInput polling API.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_KKTOUCH_LATCH").is_ok()
    {
        static BTC_TOUCH_DOWN: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        static BTC_TOUCH_BEGAN_TICKS: std::sync::atomic::AtomicU32 =
            std::sync::atomic::AtomicU32::new(0);
        static BTC_TOUCH_ENDED_TICKS: std::sync::atomic::AtomicU32 =
            std::sync::atomic::AtomicU32::new(0);

        if btc_recv_class == "EAGLView" && btc_sel_name == "touchesBegan:withEvent:" {
            BTC_TOUCH_DOWN.store(true, std::sync::atomic::Ordering::Relaxed);
            BTC_TOUCH_BEGAN_TICKS.store(10, std::sync::atomic::Ordering::Relaxed);
            BTC_TOUCH_ENDED_TICKS.store(0, std::sync::atomic::Ordering::Relaxed);
            if let (Ok(x), Ok(y)) = (
                std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"),
                std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"),
            ) {
                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_X", x);
                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_Y", y);
            }
            log!("BTC KKTOUCH LATCH: EAGLView touchesBegan -> down=true began_ticks=10");
        }

        if btc_recv_class == "EAGLView" && btc_sel_name == "touchesMoved:withEvent:" {
            BTC_TOUCH_DOWN.store(true, std::sync::atomic::Ordering::Relaxed);
            if let (Ok(x), Ok(y)) = (
                std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"),
                std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"),
            ) {
                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_X", x);
                std::env::set_var("MEGAHLE_BTC_KK_TOUCH_Y", y);
            }
            log!("BTC KKTOUCH LATCH: EAGLView touchesMoved -> down=true");
        }

        if btc_recv_class == "EAGLView"
            && (btc_sel_name == "touchesEnded:withEvent:" || btc_sel_name == "touchesCancelled:withEvent:")
        {
            BTC_TOUCH_DOWN.store(false, std::sync::atomic::Ordering::Relaxed);
            BTC_TOUCH_ENDED_TICKS.store(10, std::sync::atomic::Ordering::Relaxed);
            log!("BTC KKTOUCH LATCH: EAGLView {} -> down=false ended_ticks=10", btc_sel_name);
        }

        // BTC_KKTOUCH_LATCH_LOCATION_FIX
        let btc_is_nil_or_kkinputtouch =
            env.cpu.regs()[0] == 0 || btc_recv_class == "KKInputTouch" || btc_recv_class == "KKInput";

        if btc_is_nil_or_kkinputtouch && btc_sel_name == "touchesAvailable" {
            let down = BTC_TOUCH_DOWN.load(std::sync::atomic::Ordering::Relaxed);
            let began = BTC_TOUCH_BEGAN_TICKS.load(std::sync::atomic::Ordering::Relaxed) > 0;
            let hit = down || began;
            log!("BTC KKTOUCH LATCH: touchesAvailable -> {}", hit);
            env.cpu.regs_mut()[0] = if hit { 1 } else { 0 };
            return;
        }

        if btc_is_nil_or_kkinputtouch
            && (btc_sel_name == "anyTouchLocation" || btc_sel_name == "locationOfAnyTouchInPhase:")
        {
            let x: f32 = std::env::var("MEGAHLE_BTC_KK_TOUCH_X")
                .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_X"))
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(390.0);
            let y: f32 = std::env::var("MEGAHLE_BTC_KK_TOUCH_Y")
                .or_else(|_| std::env::var("MEGAHLE_BTC_LAST_TOUCH_Y"))
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(150.0);

            env.cpu.regs_mut()[0] = x.to_bits();
            env.cpu.regs_mut()[1] = y.to_bits();

            log!("BTC KKTOUCH LATCH: {} -> {},{}", btc_sel_name, x, y);
            return;
        }

        if btc_is_nil_or_kkinputtouch && btc_sel_name == "anyTouchBeganThisFrame" {
            let ticks = BTC_TOUCH_BEGAN_TICKS.load(std::sync::atomic::Ordering::Relaxed);
            let hit = ticks > 0;
            if ticks > 0 {
                BTC_TOUCH_BEGAN_TICKS.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
            }
            log!("BTC KKTOUCH LATCH: anyTouchBeganThisFrame -> {}", hit);
            env.cpu.regs_mut()[0] = if hit { 1 } else { 0 };
            return;
        }

        if btc_is_nil_or_kkinputtouch && btc_sel_name == "anyTouchEndedThisFrame" {
            let ticks = BTC_TOUCH_ENDED_TICKS.load(std::sync::atomic::Ordering::Relaxed);
            let hit = ticks > 0;
            if ticks > 0 {
                BTC_TOUCH_ENDED_TICKS.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
            }
            log!("BTC KKTOUCH LATCH: anyTouchEndedThisFrame -> {}", hit);
            env.cpu.regs_mut()[0] = if hit { 1 } else { 0 };
            return;
        }

        if btc_is_nil_or_kkinputtouch && btc_sel_name == "isAnyTouchOnNode:touchPhase:" {
            let node = env.cpu.regs()[2];
            let phase = env.cpu.regs()[3];

            let down = BTC_TOUCH_DOWN.load(std::sync::atomic::Ordering::Relaxed);
            let began = BTC_TOUCH_BEGAN_TICKS.load(std::sync::atomic::Ordering::Relaxed) > 0;
            let ended = BTC_TOUCH_ENDED_TICKS.load(std::sync::atomic::Ordering::Relaxed) > 0;

            let slots = [
                &BTC_PHYSIC_ENTITY_0,
                &BTC_PHYSIC_ENTITY_1,
                &BTC_PHYSIC_ENTITY_2,
                &BTC_PHYSIC_ENTITY_3,
                &BTC_PHYSIC_ENTITY_4,
                &BTC_PHYSIC_ENTITY_5,
                &BTC_PHYSIC_ENTITY_6,
                &BTC_PHYSIC_ENTITY_7,
            ];

            let mut is_physic_node = false;
            for slot in slots {
                if slot.load(std::sync::atomic::Ordering::Relaxed) == node {
                    is_physic_node = true;
                }
            }

            // Do not return true for UI buttons. Phase 0 is used by menu/refresh-style checks.
            // Phase 3 is the BTC drag/body path in the current logs.
            let phase3_drag_override =
                std::env::var("MEGAHLE_BTC_KKTOUCH_PHASE3_DRAG_NODE").is_ok()
                && phase == 3;

            let menu_or_submenu_active =
                std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_LABEL").is_ok()
                || std::env::var("MEGAHLE_BTC_ACTIVE_SUBMENU_BITS").is_ok()
                || std::env::var("MEGAHLE_BTC_SUBMENU_LOCK_MENU_OVERLAY").is_ok()
                || std::env::var("MEGAHLE_BTC_REAL_MENU_OPEN").is_ok();

            let hit = if phase == 3 && !menu_or_submenu_active {
                // BTC drag/body path. The log shows PhysicEntity tracking can miss the node,
                // so phase-3 dragging must follow the real down latch, not only is_physic_node.
                down || began || ended || phase3_drag_override
            } else {
                is_physic_node && match phase {
                    0 => false,
                    _ => down,
                }
            };

            log!(
                "BTC KKTOUCH LATCH: isAnyTouchOnNode node=0x{:08x} phase={} physic={} down={} began={} ended={} -> {}",
                node, phase, is_physic_node, down, began, ended, hit
            );

            env.cpu.regs_mut()[0] = if hit { 1 } else { 0 };
            return;
        }
    }


    // MEGAHLE_BTC_FORWARD_NIL_KKINPUT_SAFE
    // BTC Sports: remember the real KKInputTouch object, then forward only actual nil receiver calls.
    // Do not intercept real KKInputTouch calls.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_NIL_KKINPUT_SAFE").is_ok()
    {
        static BTC_REAL_KKINPUT_TOUCH: std::sync::atomic::AtomicU32 =
            std::sync::atomic::AtomicU32::new(0);

        let recv_bits = env.cpu.regs()[0];

        if recv_bits != 0 && btc_recv_class == "KKInputTouch" {
            let old = BTC_REAL_KKINPUT_TOUCH.swap(recv_bits, std::sync::atomic::Ordering::Relaxed);
            if old != recv_bits {
                log!("BTC SAFE KKINPUT: remember KKInputTouch=0x{:08x}", recv_bits);
            }
        }

        if recv_bits == 0 {
            let ptr = BTC_REAL_KKINPUT_TOUCH.load(std::sync::atomic::Ordering::Relaxed);

            if ptr != 0 && btc_sel_name == "anyTouchBeganThisFrame" {
                let kt: crate::objc::id = crate::objc::id::from_bits(ptr);
                let ret: bool = msg![env; kt anyTouchBeganThisFrame];
                let mut final_ret = ret;
                if !final_ret && std::env::var("MEGAHLE_BTC_TOUCH_PULSE").is_ok() {
                    let frames = std::env::var("MEGAHLE_BTC_TOUCH_PULSE_FRAMES")
                        .ok()
                        .and_then(|v| v.parse::<i32>().ok())
                        .unwrap_or(0);
                    if frames > 0 {
                        final_ret = true;
                        std::env::set_var("MEGAHLE_BTC_TOUCH_PULSE_FRAMES", format!("{}", frames - 1));
                    }
                }
                log!("BTC SAFE KKINPUT: nil anyTouchBeganThisFrame -> {} via 0x{:08x} final={}", ret, ptr, final_ret);
                env.cpu.regs_mut()[0] = if final_ret { 1 } else { 0 };
                return;
            }

            if ptr != 0 && btc_sel_name == "anyTouchEndedThisFrame" {
                let kt: crate::objc::id = crate::objc::id::from_bits(ptr);
                let ret: bool = msg![env; kt anyTouchEndedThisFrame];
                log!("BTC SAFE KKINPUT: nil anyTouchEndedThisFrame -> {} via 0x{:08x}", ret, ptr);
                env.cpu.regs_mut()[0] = if ret { 1 } else { 0 };
                return;
            }

            if ptr != 0 && btc_sel_name == "isAnyTouchOnNode:touchPhase:" {
                let node = env.cpu.regs()[2];
                let phase = env.cpu.regs()[3];
                let kt: crate::objc::id = crate::objc::id::from_bits(ptr);
                let ret: bool = msg![env; kt isAnyTouchOnNode:node touchPhase:phase];
                let mut final_ret = ret;
                if !final_ret && std::env::var("MEGAHLE_BTC_TOUCH_PULSE").is_ok() {
                    let frames = std::env::var("MEGAHLE_BTC_TOUCH_PULSE_FRAMES")
                        .ok()
                        .and_then(|v| v.parse::<i32>().ok())
                        .unwrap_or(0);
                    if frames > 0 {
                        // phase 0 = began/down checks, phase 3 = ended/click checks.
                        // Let the game's own node polling see the click for a few frames.
                        final_ret = true;
                    }
                }
                log!(
                    "BTC SAFE KKINPUT: nil isAnyTouchOnNode node=0x{:08x} phase={} -> {} via 0x{:08x} final={}",
                    node, phase, ret, ptr, final_ret
                );
                env.cpu.regs_mut()[0] = if final_ret { 1 } else { 0 };
                return;
            }
        }
    }

    // MEGAHLE_BTC_TOUCH_ACTIVE_FALLBACK
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_TOUCH_ACTIVE_FALLBACK").is_ok()
    {
        if btc_sel_name == "touchesBegan:withEvent:" {
            std::env::set_var("MEGAHLE_BTC_TOUCH_ACTIVE", "1");
            std::env::set_var("MEGAHLE_BTC_TOUCH_BEGAN", "1");
            log!("BTC TOUCH ACTIVE FALLBACK: touchesBegan -> active");
        }

        if btc_sel_name == "touchesMoved:withEvent:" {
            std::env::set_var("MEGAHLE_BTC_TOUCH_ACTIVE", "1");
            log!("BTC TOUCH ACTIVE FALLBACK: touchesMoved -> active");
        }

        if btc_sel_name == "touchesEnded:withEvent:"
            || btc_sel_name == "touchesCancelled:withEvent:"
        {
            std::env::set_var("MEGAHLE_BTC_TOUCH_ACTIVE", "0");
            log!("BTC TOUCH ACTIVE FALLBACK: {} -> inactive", btc_sel_name);
        }

        if receiver == nil && btc_sel_name == "anyTouchBeganThisFrame" {
            if std::env::var("MEGAHLE_BTC_TOUCH_BEGAN").ok().as_deref() == Some("1") {
                std::env::set_var("MEGAHLE_BTC_TOUCH_BEGAN", "0");
                log!("BTC TOUCH ACTIVE FALLBACK: nil anyTouchBeganThisFrame -> true");
                env.cpu.regs_mut()[0] = 1;
                return;
            }
        }

        if receiver == nil && btc_sel_name == "isAnyTouchOnNode:touchPhase:" {
            let phase = env.cpu.regs()[3];
            let active = std::env::var("MEGAHLE_BTC_TOUCH_ACTIVE").ok().as_deref() == Some("1");

            let node: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);

            // Do NOT force phase 3 anymore. In BTC this behaves like the refresh hit-test,
            // so making phase 3 true causes every tap to act like refresh.
            if active && phase == 3 {
                log!(
                    "BTC TOUCH ACTIVE FALLBACK: nil isAnyTouchOnNode node={:?} phase={} -> false refresh-guard",
                    node,
                    phase
                );
                env.cpu.regs_mut()[0] = 0;
                return;
            }

            // Optional controlled test: let the two phase-0 UI buttons receive hits,
            // but never the phase-3 refresh-like node.
            if active && phase == 0 && std::env::var("MEGAHLE_BTC_FORCE_PHASE0_BUTTON_HITS").is_ok() {
                log!(
                    "BTC TOUCH ACTIVE FALLBACK: nil isAnyTouchOnNode node={:?} phase={} -> true phase0-button",
                    node,
                    phase
                );
                env.cpu.regs_mut()[0] = 1;
                return;
            }
        }
    }

    // MEGAHLE_BTC_KKINPUT_LOCATION_TRACE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_KKINPUT_LOCATION_TRACE").is_ok()
        && (
            btc_sel_name == "locationOfAnyTouchInPhase:"
            || btc_sel_name == "anyTouchLocation"
            || btc_sel_name == "isAnyTouchOnNode:touchPhase:"
            || btc_sel_name == "anyTouchBeganThisFrame"
            || btc_sel_name == "anyTouchEndedThisFrame"
        )
    {
        log!(
            "BTC KKINPUT TRACE: recv={:?} class={} sel={} r2=0x{:08x} r3=0x{:08x}",
            receiver,
            btc_recv_class,
            btc_sel_name,
            env.cpu.regs()[2],
            env.cpu.regs()[3]
        );
    }


    // MEGAHLE_BTC_FORWARD_DISPATCHER_TO_SHAREDINPUT_TOUCH
    // Natural BTC wiring: CCTouchDispatcher events should feed [KKInput sharedInput].touch.
    // This does not fake button hits or call game menu actions.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_DISPATCHER_TO_SHAREDINPUT_TOUCH").is_ok()
        && btc_recv_class == "CCTouchDispatcher"
        && (
            btc_sel_name == "touchesBegan:withEvent:"
            || btc_sel_name == "touchesMoved:withEvent:"
            || btc_sel_name == "touchesEnded:withEvent:"
            || btc_sel_name == "touchesCancelled:withEvent:"
        )
    {
        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let touches: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
        let event: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[3]);

        let kk_cls = env.objc.get_known_class("KKInput", &mut env.mem);
        let shared_sel = env.objc.register_host_selector("sharedInput".to_string(), &mut env.mem);
        let touch_sel = env.objc.register_host_selector("touch".to_string(), &mut env.mem);

        let kk: id = msg_send_no_type_checking(env, (kk_cls, shared_sel));
        let touch_obj: id = if kk != nil {
            msg_send_no_type_checking(env, (kk, touch_sel))
        } else {
            nil
        };

        let cc_sel_name = match btc_sel_name.as_str() {
            "touchesBegan:withEvent:" => "ccTouchesBegan:withEvent:",
            "touchesMoved:withEvent:" => "ccTouchesMoved:withEvent:",
            "touchesEnded:withEvent:" => "ccTouchesEnded:withEvent:",
            "touchesCancelled:withEvent:" => "ccTouchesCancelled:withEvent:",
            _ => "",
        };

        if touch_obj != nil && !cc_sel_name.is_empty() {
            let cc_sel = env.objc.register_host_selector(cc_sel_name.to_string(), &mut env.mem);
            log!(
                "BTC SHAREDINPUT TOUCH FEED: {} -> {} kk={:?} touch={:?} touches={:?} event={:?}",
                btc_sel_name,
                cc_sel_name,
                kk,
                touch_obj,
                touches,
                event
            );
            let _: () = msg_send_no_type_checking(env, (touch_obj, cc_sel, touches, event));
        } else {
            log!(
                "BTC SHAREDINPUT TOUCH FEED: missing kk/touch for {} kk={:?} touch={:?}",
                btc_sel_name,
                kk,
                touch_obj
            );
        }

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
    }

    // MEGAHLE_BTC_FORWARD_KKINPUT_ALL_TOUCH_PHASES
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_KKINPUT_ALL_TOUCH_PHASES").is_ok()
        && btc_recv_class == "CCTouchDispatcher"
        && (
            btc_sel_name == "touchesBegan:withEvent:"
            || btc_sel_name == "touchesMoved:withEvent:"
            || btc_sel_name == "touchesEnded:withEvent:"
            || btc_sel_name == "touchesCancelled:withEvent:"
        )
    {
        if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_KKINPUTTOUCH_OBJ") {
            if let Ok(bits) = u32::from_str_radix(bits_s.trim(), 16) {
                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let kk: id = crate::mem::MutPtr::from_bits(bits);
                let touches: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                let event: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[3]);

                let cc_sel_name = match btc_sel_name.as_str() {
                    "touchesBegan:withEvent:" => "ccTouchesBegan:withEvent:",
                    "touchesMoved:withEvent:" => "ccTouchesMoved:withEvent:",
                    "touchesEnded:withEvent:" => "ccTouchesEnded:withEvent:",
                    "touchesCancelled:withEvent:" => "ccTouchesCancelled:withEvent:",
                    _ => "",
                };

                if kk != nil && !cc_sel_name.is_empty() {
                    let sel = env.objc.register_host_selector(cc_sel_name.to_string(), &mut env.mem);
                    log!(
                        "BTC KKINPUT FORWARD ALL: {} -> {} kk={:?} touches={:?} event={:?}",
                        btc_sel_name,
                        cc_sel_name,
                        kk,
                        touches,
                        event
                    );
                    let _: () = msg_send_no_type_checking(env, (kk, sel, touches, event));
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }
        }
    }

    // MEGAHLE_BTC_FORWARD_KKINPUT_MOVED
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_KKINPUT_MOVED").is_ok()
        && btc_recv_class == "CCTouchDispatcher"
        && btc_sel_name == "touchesMoved:withEvent:"
    {
        if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_KKINPUTTOUCH_OBJ") {
            if let Ok(bits) = u32::from_str_radix(bits_s.trim(), 16) {
                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let kk: id = crate::mem::MutPtr::from_bits(bits);
                let touches: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                let event: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[3]);
                let sel = env.objc.register_host_selector("ccTouchesMoved:withEvent:".to_string(), &mut env.mem);

                log!("BTC KKINPUT FORWARD MOVED: CCTouchDispatcher -> KKInputTouch {:?} touches={:?} event={:?}", kk, touches, event);

                if kk != nil {
                    let _: () = msg_send_no_type_checking(env, (kk, sel, touches, event));
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
            }
        }
    }

    // MEGAHLE_BTC_DELAYED_SELECTBACKGROUND_AND_KKINPUT_FIX


    // MEGAHLE_BTC_FORWARD_NIL_SHAREDINPUT
    // Natural BTC input fix: the game sometimes sends KKInput selectors to nil.
    // Do not fake hit tests. Resolve [KKInput sharedInput] and forward the same selector.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_NIL_SHAREDINPUT").is_ok()
        && receiver == nil
        && (
            btc_sel_name == "anyTouchBeganThisFrame"
            || btc_sel_name == "anyTouchEndedThisFrame"
            || btc_sel_name == "isAnyTouchOnNode:touchPhase:"
        )
    {
        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let kk_cls = env.objc.get_known_class("KKInput", &mut env.mem);
        let shared_sel = env.objc.register_host_selector("sharedInput".to_string(), &mut env.mem);
        let kk: id = msg_send_no_type_checking(env, (kk_cls, shared_sel));

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

        if kk != nil {
            if btc_sel_name == "isAnyTouchOnNode:touchPhase:" {
                let node: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                let phase: u32 = env.cpu.regs()[3];
                let fsel = env.objc.register_host_selector("isAnyTouchOnNode:touchPhase:".to_string(), &mut env.mem);

                let ret: bool = msg_send_no_type_checking(env, (kk, fsel, node, phase));
                log!(
                    "BTC SHAREDINPUT FORWARD: nil isAnyTouchOnNode node={:?} phase={} kk={:?} -> {}",
                    node,
                    phase,
                    kk,
                    ret
                );
                env.cpu.regs_mut()[0] = if ret { 1 } else { 0 };
                return;
            } else {
                let fsel = env.objc.register_host_selector(btc_sel_name.clone(), &mut env.mem);
                let ret: bool = msg_send_no_type_checking(env, (kk, fsel));
                log!(
                    "BTC SHAREDINPUT FORWARD: nil {} kk={:?} -> {}",
                    btc_sel_name,
                    kk,
                    ret
                );
                env.cpu.regs_mut()[0] = if ret { 1 } else { 0 };
                return;
            }
        } else {
            log!("BTC SHAREDINPUT FORWARD: [KKInput sharedInput] returned nil for {}", btc_sel_name);
        }
    }

    // Remember the actual KKInputTouch object. The game later sends
    // isAnyTouchOnNode:touchPhase: to nil, which kills all button/drag hit-tests.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && btc_recv_class == "KKInputTouch"
        && btc_sel_name == "init"
    {
        std::env::set_var("MEGAHLE_BTC_KKINPUTTOUCH_OBJ", format!("{:08x}", receiver.to_bits()));
        log!("BTC KKINPUT: remembered KKInputTouch object {:?}", receiver);
    }

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_NIL_KKINPUT_OLD_DISABLED").is_ok() && env.cpu.regs()[0] == 0
        && receiver == nil
        && btc_sel_name == "isAnyTouchOnNode:touchPhase:"
    {
        if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_KKINPUTTOUCH_OBJ") {
            if let Ok(bits) = u32::from_str_radix(bits_s.trim(), 16) {
                let touch_obj: id = crate::mem::MutPtr::from_bits(bits);
                let node: id = crate::mem::MutPtr::from_bits(env.cpu.regs()[2]);
                let phase: u32 = env.cpu.regs()[3];
                let fsel = env.objc.register_host_selector("isAnyTouchOnNode:touchPhase:".to_string(), &mut env.mem);

                let ret: bool = msg_send_no_type_checking(env, (touch_obj, fsel, node, phase));
                log!(
                    "BTC KKINPUT FORWARD: nil isAnyTouchOnNode node={:?} phase={} -> {}",
                    node,
                    phase,
                    ret
                );
                env.cpu.regs_mut()[0] = if ret { 1 } else { 0 };
                return;
            }
        }
    }

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORWARD_NIL_KKINPUT_OLD_DISABLED").is_ok() && env.cpu.regs()[0] == 0
        && receiver == nil
        && (btc_sel_name == "anyTouchBeganThisFrame" || btc_sel_name == "anyTouchEndedThisFrame")
    {
        if let Ok(bits_s) = std::env::var("MEGAHLE_BTC_KKINPUTTOUCH_OBJ") {
            if let Ok(bits) = u32::from_str_radix(bits_s.trim(), 16) {
                let touch_obj: id = crate::mem::MutPtr::from_bits(bits);
                let fsel = env.objc.register_host_selector(btc_sel_name.to_string(), &mut env.mem);

                let ret: bool = msg_send_no_type_checking(env, (touch_obj, fsel));
                log!("BTC KKINPUT FORWARD: nil {} -> {}", btc_sel_name, ret);
                env.cpu.regs_mut()[0] = if ret { 1 } else { 0 };
                return;
            }
        }
    }

    // The earlier selectBackground call happened before GameManager existed.
    // Do it after GameLayer reaches onEnter/update instead.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_SELECT_BACKGROUND_LATE").is_ok()
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "onEnter" || btc_sel_name == "update:")
        && std::env::var("MEGAHLE_BTC_LATE_SELECT_BACKGROUND_DONE").is_err()
    {
        std::env::set_var("MEGAHLE_BTC_LATE_SELECT_BACKGROUND_DONE", "1");

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let gm_cls = env.objc.get_known_class("GameManager", &mut env.mem);
        let shared_sel = env.objc.register_host_selector("sharedGameManager".to_string(), &mut env.mem);
        let select_sel = env.objc.register_host_selector("selectBackground:".to_string(), &mut env.mem);

        let bg_index: i32 = std::env::var("MEGAHLE_BTC_SELECT_BACKGROUND_INDEX")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);

        let gm: id = msg_send_no_type_checking(env, (gm_cls, shared_sel));
        log!("BTC LATE SELECTBACKGROUND: gm={:?} selectBackground:{}", gm, bg_index);

        if gm != nil {
            let _: () = msg_send_no_type_checking(env, (gm, select_sel, bg_index));
        }

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
    }


    // MEGAHLE_BTC_DISABLE_MOTION_GRAVITY
    // BTC: stop motion/accelerometer paths from fighting forced box gravity.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_DISABLE_MOTION_GRAVITY").is_ok()
    {
        if btc_sel_name == "accelerometerActive"
            || btc_sel_name == "accelerometerAvailable"
            || btc_sel_name == "isAccelerometerEnabled"
            || btc_sel_name == "isAccelerometerAvailable"
            || btc_sel_name == "deviceMotionActive"
            || btc_sel_name == "deviceMotionAvailable"
            || btc_sel_name == "isDeviceMotionAvailable"
        {
            log!("BTC DISABLE MOTION GRAVITY: {} -> NO", btc_sel_name);
            env.cpu.regs_mut()[0] = 0;
            return;
        }
    }

    // MEGAHLE_BTC_FORCE_MENU_VISIBLE
    // If the menu action fires but the menu stays hidden/offscreen, force the menu node visible.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_MENU_VISIBLE").is_ok()
        && btc_recv_class == "GameMenuMain"
        && (btc_sel_name == "openMenu" || btc_sel_name == "menuButtonTapped:")
        && receiver != nil
    {
        let set_visible_sel = env.objc.register_host_selector("setVisible:".to_string(), &mut env.mem);
        let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
        let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);

        let pos = crate::frameworks::core_graphics::CGPoint { x: 512.0, y: 384.0 };
        let scale: f32 = std::env::var("MEGAHLE_BTC_FORCED_MENU_SCALE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1.0);

        log!("BTC FORCE MENU VISIBLE: recv={:?} sel={} pos=512,384 scale={}", receiver, btc_sel_name, scale);
        let _: () = msg_send_no_type_checking(env, (receiver, set_visible_sel, true));
        let _: () = msg_send_no_type_checking(env, (receiver, set_pos_sel, pos));
        let _: () = msg_send_no_type_checking(env, (receiver, set_scale_sel, scale));
    }



    // MEGAHLE_BTC_FORCE_KKACCEL_ACCESSORS
    // BTC Sports binary has gravityx/gravityy selectors. Force them so the app's own
    // accelerometer gravity does not slowly drift the cookie sideways.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_KKACCEL_ACCESSORS").is_ok()
    {
        let btc_force_sel = selector.as_str(&env.mem);

        if btc_force_sel == "gravityx" {
            let v: f32 = std::env::var("MEGAHLE_BTC_KK_GRAVITY_X")
                .ok()
                .and_then(|x| x.parse().ok())
                .unwrap_or(0.0);
            log!("BTC FORCE KKACCEL: gravityx -> {}", v);
            env.cpu.regs_mut()[0] = v.to_bits();
            return;
        }

        if btc_force_sel == "gravityy" {
            let v: f32 = std::env::var("MEGAHLE_BTC_KK_GRAVITY_Y")
                .ok()
                .and_then(|x| x.parse().ok())
                .unwrap_or(-1.0);
            log!("BTC FORCE KKACCEL: gravityy -> {}", v);
            env.cpu.regs_mut()[0] = v.to_bits();
            return;
        }

        if btc_force_sel == "accelerometerActive"
            || btc_force_sel == "accelerometerAvailable"
            || btc_force_sel == "isAccelerometerEnabled"
            || btc_force_sel == "deviceMotionActive"
            || btc_force_sel == "deviceMotionAvailable"
        {
            log!("BTC FORCE KKACCEL: {} -> YES", btc_force_sel);
            env.cpu.regs_mut()[0] = 1;
            return;
        }
    }



    // MEGAHLE_BTC_FORCE_IPAD_AND_COLLISION_FLAGS
    // BTC Sports: force iPad asset/layout branches and enable ragdoll collision flags.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_IPAD_AND_COLLISION_FLAGS").is_ok()
    {
        let btc_force_sel = selector.as_str(&env.mem);

        if btc_force_sel == "currentDeviceIsIPad"
            || btc_force_sel == "isIPad"
            || btc_force_sel == "isiPad"
            || btc_force_sel == "isIpad"
        {
            log!("BTC FORCE IPAD: {} -> YES", btc_force_sel);
            env.cpu.regs_mut()[0] = 1;
            return;
        }

        if btc_force_sel == "userInterfaceIdiom" {
            log!("BTC FORCE IPAD: userInterfaceIdiom -> UIUserInterfaceIdiomPad");
            env.cpu.regs_mut()[0] = 1;
            return;
        }

        if btc_force_sel == "hasRagdollCollisionHandler"
            || btc_force_sel == "hasRagdollBodypartCollisionHandler"
        {
            log!("BTC FORCE COLLISION FLAG: {} -> YES", btc_force_sel);
            env.cpu.regs_mut()[0] = 1;
            return;
        }

        if btc_force_sel == "collisionImpulse" {
            let v: f32 = std::env::var("MEGAHLE_BTC_COLLISION_IMPULSE")
                .ok()
                .and_then(|x| x.parse().ok())
                .unwrap_or(1.0);
            log!("BTC FORCE COLLISION FLAG: collisionImpulse -> {}", v);
            env.cpu.regs_mut()[0] = v.to_bits();
            return;
        }
    }


    // MEGAHLE_BTC_BINARY_STATE_FORCE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && (
            std::env::var("MEGAHLE_BTC_FORCE_BINARY_STATE").is_ok()
            || std::env::var("MEGAHLE_BTC_BINARY_COMPAT_FIXES").is_ok()
        )
    {
        // The binary has these exact selectors:
        // getConstantGravity, isSpaceBackgroundActive, backgroundSpriteName,
        // headSpriteName:::, spaceHeadSpriteName:::.
        // Force the normal box-room state instead of the space state.

        if btc_sel_name == "isSpaceBackgroundActive"
            || btc_sel_name == "isLaboratoryBackgroundActive"
            || btc_sel_name == "isArenaBackgroundActive"
            || btc_sel_name == "isRingBackgroundActive"
        {
            log!("BTC BINARY STATE: {} -> NO", btc_sel_name);
            env.cpu.regs_mut()[0] = 0;
            return;
        }

        if (btc_sel_name == "backgroundSpriteName" || btc_sel_name == "BackgroundSpriteName") {
            let forced = std::env::var("MEGAHLE_BTC_BACKGROUND_STATE")
                .unwrap_or_else(|_| "BG_box.png".to_string());
            let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, forced.clone());
            log!("BTC BINARY STATE: backgroundSpriteName -> {}", forced);
            env.cpu.regs_mut()[0] = ns.to_bits();
            return;
        }

        if btc_sel_name == "currentBackground" {
            // Make currentBackground non-space. 0 appears safest for the default/box state.
            let bg: u32 = std::env::var("MEGAHLE_BTC_CURRENT_BG")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            log!("BTC BINARY STATE: currentBackground -> {}", bg);
            env.cpu.regs_mut()[0] = bg;
            return;
        }

        if (std::env::var("MEGAHLE_BTC_DISABLE_SKIN_FRAME_OVERRIDES").is_err() && btc_sel_name == "headSpriteName:::")
            || btc_sel_name == "spaceHeadSpriteName:::"
            || btc_sel_name == "getDorkyHeadFrameName"
        {
            let forced = std::env::var("MEGAHLE_BTC_HEAD_FRAME")
                .unwrap_or_else(|_| "head.png".to_string());
            let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, forced.clone());
            log!("BTC BINARY STATE: {} -> {}", btc_sel_name, forced);
            env.cpu.regs_mut()[0] = ns.to_bits();
            return;
        }


        if (std::env::var("MEGAHLE_BTC_DISABLE_SKIN_FRAME_OVERRIDES").is_err() && btc_sel_name == "torsoSpriteName::")
            || btc_sel_name == "laboratoryTorsoSpriteName::"
        {
            let forced = std::env::var("MEGAHLE_BTC_TORSO_FRAME")
                .unwrap_or_else(|_| "cookie_olympic_torso.png".to_string());
            let ns: id = crate::frameworks::foundation::ns_string::from_rust_string(env, forced.clone());
            log!("BTC BINARY STATE: {} -> {}", btc_sel_name, forced);
            env.cpu.regs_mut()[0] = ns.to_bits();
            return;
        }

        if btc_sel_name == "getConstantGravity" {
            // GameManager getConstantGravity is types=f8@0:4 — single float.
            let g: f32 = std::env::var("MEGAHLE_BTC_CONSTANT_GRAVITY")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(-10.0);

            log!("BTC BINARY STATE: getConstantGravity -> {}", g);
            env.cpu.regs_mut()[0] = g.to_bits();
            return;
        }
    }

    // MEGAHLE_BTC_RESCUE_GAMELAYER_NIL_BACKGROUND
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_RESCUE_NIL_BG").is_ok()
        && btc_recv_class == "GameLayer"
        && (btc_sel_name == "addChild:z:" || btc_sel_name == "addChild:z:tag:" || btc_sel_name == "insertChild:z:")
    {
        let child_bits = env.cpu.regs()[2];
        let z_bits = env.cpu.regs()[3];

        // The real game tries to add the room/background at z=-2, but the child is nil.
        // Rescue that exact add call so Cocos keeps the intended child ordering.
        if child_bits == 0 && z_bits == 0xfffffffe && std::env::var("MEGAHLE_BTC_NIL_BG_RESCUED").is_err() {
            std::env::set_var("MEGAHLE_BTC_NIL_BG_RESCUED", "1");

            // MEGAHLE_BTC_NIL_BG_RESTORE_REGS
            // The nested ObjC calls below clobber r0-r3. Save the original
            // GameLayer addChild:z: call args, then restore them before dispatch.
            let saved_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let file_name = std::env::var("MEGAHLE_BTC_BACKGROUND")
                .unwrap_or_else(|_| "iPad_BG_box.png".to_string());
            let x: f32 = std::env::var("MEGAHLE_BTC_BG_X").ok().and_then(|v| v.parse().ok()).unwrap_or(320.0);
            let y: f32 = std::env::var("MEGAHLE_BTC_BG_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(240.0);
            let scale: f32 = std::env::var("MEGAHLE_BTC_BG_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(0.625);

            let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
            let sprite_cls = env.objc.get_known_class("CCSprite", &mut env.mem);

            let string_sel = env.objc.register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);
            let alloc_sel = env.objc.register_host_selector("alloc".to_string(), &mut env.mem);
            let init_file_sel = env.objc.register_host_selector("initWithFile:".to_string(), &mut env.mem);
            let set_pos_sel = env.objc.register_host_selector("setPosition:".to_string(), &mut env.mem);
            let set_scale_sel = env.objc.register_host_selector("setScale:".to_string(), &mut env.mem);

            let cstr = env.mem.alloc_and_write_cstr(file_name.as_bytes()).cast_const();
            let ns_file: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));

            let bg_alloc: id = msg_send_no_type_checking(env, (sprite_cls, alloc_sel));
            let bg: id = msg_send_no_type_checking(env, (bg_alloc, init_file_sel, ns_file));

            log!(
                "BTC NIL BG RESCUE: replacing nil child at z=-2 with file={} sprite={:?}",
                file_name,
                bg
            );

            if bg != nil {
                let _: () = msg_send_no_type_checking(env, (bg, set_pos_sel, x, y));
                let _: () = msg_send_no_type_checking(env, (bg, set_scale_sel, scale));

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                env.cpu.regs_mut()[2] = bg.to_bits();
                let forced_bg_z: i32 = std::env::var("MEGAHLE_BTC_NIL_BG_Z")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0);

                env.cpu.regs_mut()[3] = forced_bg_z as u32;
                log!(
                    "BTC NIL BG RESCUE: restored original addChild args child={:?} original_z_bits=0x{:08x} forced_z={}",
                    bg,
                    z_bits,
                    forced_bg_z
                );
            }
        }
    }

    // BEGIN MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY
    // BTC Sports diagnostic: preload all atlas plists and loose textures before GameLayer.
    // This should make missing sprites load naturally instead of forcing body parts.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY").is_ok()
        && std::env::var("MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY_DONE").is_err()
        && receiver != nil
        && (
            (btc_recv_class == "GameManager" && (btc_sel_name == "sharedGameManager" || btc_sel_name == "init"))
            || (btc_recv_class == "MainScreen" && (btc_sel_name == "init" || btc_sel_name == "onEnter"))
            || (btc_recv_class == "GameLayer" && (btc_sel_name == "init" || btc_sel_name == "onEnter"))
        )
    {
        std::env::set_var("MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY_DONE", "1");

        let saved_r0_r3 = [
            env.cpu.regs()[0],
            env.cpu.regs()[1],
            env.cpu.regs()[2],
            env.cpu.regs()[3],
        ];

        let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
        let string_sel = env.objc.register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);

        let frame_cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
        let shared_frame_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
        let add_frames_sel = env.objc.register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);
        let frame_cache: id = msg_send_no_type_checking(env, (frame_cache_cls, shared_frame_sel));

        let texture_cache_cls = env.objc.get_known_class("CCTextureCache", &mut env.mem);
        let shared_texture_sel = env.objc.register_host_selector("sharedTextureCache".to_string(), &mut env.mem);
        let add_image_sel = env.objc.register_host_selector("addImage:".to_string(), &mut env.mem);
        let texture_cache: id = msg_send_no_type_checking(env, (texture_cache_cls, shared_texture_sel));

        log!(
            "BTC PRELOAD ALL EARLY: trigger={} cache frames={:?} textures={:?} plists=50 pngs=63 pvrs=20",
            btc_recv_class,
            frame_cache,
            texture_cache
        );

        for plist in [
                "AngryBirdsEffect.plist",
                "BloodEffect.plist",
                "BloodEffectGummy.plist",
                "BodyPartFlame.plist",
                "BodyPartSmoke.plist",
                "BrokenGlassAtlas-hd.plist",
                "BrokenGlassAtlas.plist",
                "BurningBaseFlameEffect.plist",
                "BurningMainFlameEffect.plist",
                "BuzzsawEffect.plist",
                "C4ExplosionEffect.plist",
                "DinamiteExplosionEffect.plist",
                "DorkyEffect.plist",
                "DorkySpray.plist",
                "EarthAtlas-hd.plist",
                "EarthAtlas.plist",
                "EarthAtlas2-hd.plist",
                "EarthAtlas2.plist",
                "ExplosionChemicalResult.plist",
                "ExplosionPart1Effect.plist",
                "ExplosionPart2Effect.plist",
                "FireChemicalResult.plist",
                "FirePart1Effect.plist",
                "FirePart2Effect.plist",
                "FlamethrowerEffect.plist",
                "FreezeEffect.plist",
                "GameMenuAtlas-hd.plist",
                "GameMenuAtlas.plist",
                "GetFullVersionPopupAtlas-hd.plist",
                "GetFullVersionPopupAtlas.plist",
                "GrenadeExplosionEffect.plist",
                "GummyBearAtlas-hd.plist",
                "GummyBearAtlas.plist",
                "Info.plist",
                "LabCookieAtlas-hd.plist",
                "LabCookieAtlas.plist",
                "OlympicBGAtlas-hd.plist",
                "OlympicBGAtlas.plist",
                "RifleCasesParticleEffect.plist",
                "Rocket2BaseFlame.plist",
                "Rocket2ExplosionEffect.plist",
                "Rocket2MainFlame.plist",
                "SmallSmokeEffect.plist",
                "SmogPart1Effect.plist",
                "SmogPart2Effect.plist",
                "SpriteAtlas-hd.plist",
                "SpriteAtlas.plist",
                "SpriteAtlas2-hd.plist",
                "SpriteAtlas2.plist",
                "WaterParticleEffect.plist",
        ].iter() {
            let plist = *plist;
            let cstr = env.mem.alloc_and_write_cstr(plist.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns));
            log!("BTC PRELOAD ALL EARLY: addSpriteFramesWithFile: {}", plist);
        }

        for tex in [
                "3DBTC-ipad.png",
                "3DBTC-iphone-hd.png",
                "3DBTC-iphone.png",
                "BG_arena-hd.png",
                "BG_arena.png",
                "BG_box-hd.png",
                "BG_box.png",
                "BG_FacebookFriendBrowser-hd.png",
                "BG_FacebookFriendBrowser.png",
                "BG_Laboratory-hd.png",
                "BG_Laboratory.png",
                "BG_ring-hd.png",
                "BG_ring.png",
                "BG_runningtrack-hd.png",
                "BG_runningtrack.png",
                "BG_space-hd.png",
                "BG_space.png",
                "BG_street-hd.png",
                "BG_street.png",
                "BG_theatre-hd.png",
                "BG_theatre.png",
                "Default.png",
                "Default@2x.png",
                "Default~ipad.png",
                "fps_images.png",
                "GetGummyPopup-hd.png",
                "GetGummyPopup.png",
                "Icon-72.png",
                "Icon-Small-50.png",
                "Icon-Small.png",
                "Icon-Small@2x.png",
                "Icon.png",
                "Icon@2x.png",
                "IconFree-72.png",
                "IconFree.png",
                "IconFree@2x.png",
                "IconOlympic-72.png",
                "IconOlympic.png",
                "IconOlympic@2x.png",
                "iPad_BG_arena.png",
                "iPad_BG_box.png",
                "iPad_BG_FacebookFriendBrowser.png",
                "iPad_BG_Laboratory.png",
                "iPad_BG_ring.png",
                "iPad_BG_ring_foreground.png",
                "iPad_BG_runningtrack.png",
                "iPad_BG_space.png",
                "iPad_BG_street.png",
                "iPad_BG_theatre.png",
                "Mainscreen-hd.png",
                "Mainscreen.png",
                "Mainscreen_iPad.png",
                "Mainscreen_iPad_olympic.png",
                "Mainscreen_olympic-hd.png",
                "Mainscreen_olympic.png",
                "MainscreenFree-hd.png",
                "MainscreenFree.png",
                "MainscreenFree_iPad.png",
                "mask-2.png",
                "mask-3.png",
                "mask.png",
                "ProgressBar-hd.png",
                "ProgressBar.png",
        ].iter() {
            let tex = *tex;
            let cstr = env.mem.alloc_and_write_cstr(tex.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: id = msg_send_no_type_checking(env, (texture_cache, add_image_sel, ns));
            log!("BTC PRELOAD ALL EARLY: CCTextureCache addImage: {}", tex);
        }

        // Most .pvr.ccz files are loaded by their matching .plist above.
        // Still try addImage: too, so loose PVR textures are warmed if Cocos accepts them.
        for pvr in [
                "BrokenGlassAtlas-hd.pvr.ccz",
                "BrokenGlassAtlas.pvr.ccz",
                "EarthAtlas-hd.pvr.ccz",
                "EarthAtlas.pvr.ccz",
                "EarthAtlas2-hd.pvr.ccz",
                "EarthAtlas2.pvr.ccz",
                "GameMenuAtlas-hd.pvr.ccz",
                "GameMenuAtlas.pvr.ccz",
                "GetFullVersionPopupAtlas-hd.pvr.ccz",
                "GetFullVersionPopupAtlas.pvr.ccz",
                "GummyBearAtlas-hd.pvr.ccz",
                "GummyBearAtlas.pvr.ccz",
                "LabCookieAtlas-hd.pvr.ccz",
                "LabCookieAtlas.pvr.ccz",
                "OlympicBGAtlas-hd.pvr.ccz",
                "OlympicBGAtlas.pvr.ccz",
                "SpriteAtlas-hd.pvr.ccz",
                "SpriteAtlas.pvr.ccz",
                "SpriteAtlas2-hd.pvr.ccz",
                "SpriteAtlas2.pvr.ccz",
        ].iter() {
            let pvr = *pvr;
            let cstr = env.mem.alloc_and_write_cstr(pvr.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: id = msg_send_no_type_checking(env, (texture_cache, add_image_sel, ns));
            log!("BTC PRELOAD ALL EARLY: CCTextureCache addImage PVR/CCZ: {}", pvr);
        }

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
        log!("BTC PRELOAD ALL EARLY: done");
    }
    // END MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY

    // BTC_GAMELAYER_FORCE_ATLAS_PRELOAD
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && btc_recv_class == "GameLayer"
            && btc_sel_name == "init"
            && std::env::var("MEGAHLE_BTC_ATLASES_PRELOADED").is_err()
        {
            std::env::set_var("MEGAHLE_BTC_ATLASES_PRELOADED", "1");

            let saved_r0_r3 = [
                env.cpu.regs()[0],
                env.cpu.regs()[1],
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            ];

            let cache_cls = env.objc.get_known_class("CCSpriteFrameCache", &mut env.mem);
            let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);

            let shared_sel = env.objc.register_host_selector("sharedSpriteFrameCache".to_string(), &mut env.mem);
            let add_sel = env.objc.register_host_selector("addSpriteFramesWithFile:".to_string(), &mut env.mem);
            let string_sel = env.objc.register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);

            let cache: id = msg_send_no_type_checking(env, (cache_cls, shared_sel));

            log!("BTC ATLAS PRELOAD: cache={:?}", cache);

            for plist in [
        "BrokenGlassAtlas.plist",
        "EarthAtlas.plist",
        "EarthAtlas2.plist",
        "GameMenuAtlas.plist",
        "GetFullVersionPopupAtlas.plist",
        "GummyBearAtlas.plist",
        "LabCookieAtlas.plist",
        "OlympicBGAtlas.plist",
        "SpriteAtlas.plist",
        "SpriteAtlas2.plist",
    ] {
                let cstr = env.mem.alloc_and_write_cstr(plist.as_bytes()).cast_const();
                let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
                let _: () = msg_send_no_type_checking(env, (cache, add_sel, ns));
                log!("BTC ATLAS PRELOAD: addSpriteFramesWithFile: {}", plist);
            }

            env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
        }

        // BTC_REMEMBER_GAMEMANAGER_CLASS
        if btc_recv_class == "GameManager" && btc_sel_name == "sharedGameManager" {
            std::env::set_var("MEGAHLE_BTC_GAMEMANAGER_CLASS", format!("{}", receiver.to_bits()));
            log!("BTC GAMEMANAGER: remembered GameManager class/object {:?}", receiver);
        }

        // BTC_REMEMBER_GAMEMANAGER
        if btc_recv_class == "GameManager" && btc_sel_name == "init" {
            std::env::set_var("MEGAHLE_BTC_GAMEMANAGER", format!("{}", receiver.to_bits()));
            log!("BTC GAMEMANAGER: remembered GameManager {:?}", receiver);
        }


        // MEGAHLE_BTC_REAL_ROUND_SETUP_OUTER
        // Direct GameLayer creation skips the menu's round setup. This hook runs in the
        // outer message path, not inside the optional trace block.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP").is_ok()
            && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_DONE").is_err()
            && receiver != nil
            && btc_recv_class == "GameLayer"
            && (btc_sel_name == "onEnter" || btc_sel_name == "update:")
        {
            let delay = std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_DELAY")
                .ok()
                .and_then(|v| v.parse::<i32>().ok())
                .unwrap_or(3);

            if delay > 0 {
                std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_DELAY", format!("{}", delay - 1));
                log!("BTC REAL ROUND SETUP OUTER: waiting, delay now {}", delay - 1);
            } else {
                std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_DONE", "1");

                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let seq = std::env::var("MEGAHLE_BTC_ROUND_SETUP_SELECTORS")
                    .unwrap_or_else(|_| "restart".to_string());

                log!("BTC REAL ROUND SETUP OUTER: GameLayer {:?} running {}", receiver, seq);

                for raw_name in seq.split(',') {
                    let name = raw_name.trim();
                    if name.is_empty() {
                        continue;
                    }

                    let setup_sel = env.objc.register_host_selector(name.to_string(), &mut env.mem);

                    log!("BTC REAL ROUND SETUP OUTER: calling {} on {:?}", name, receiver);
                    let _: () = msg_send_no_type_checking(env, (receiver, setup_sel));
                }

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                log!("BTC REAL ROUND SETUP OUTER: done");
            }
        }

        if btc_recv_class == "CCSprite" && btc_sel_name == "initWithFile:" {
            std::env::set_var(
                "MEGAHLE_BTC_LAST_CCSPRITE",
                format!("{}", receiver.to_bits()),
            );
            log!(
                "BTC FORCE SPRITE: remembered CCSprite {:?} from initWithFile:",
                receiver
            );
        }

        if btc_recv_class == "MainScreen"
            && (btc_sel_name == "addChild:"
                || btc_sel_name == "addChild:z:"
                || btc_sel_name == "addChild:z:tag:"
                || btc_sel_name == "insertChild:z:")
        {
            // BTC_REMEMBER_MAINSCREEN
            std::env::set_var("MEGAHLE_BTC_MAINSCREEN", format!("{}", receiver.to_bits()));
            log!("BTC MAINSCREEN: remembered MainScreen {:?}", receiver);

            // BTC_MAINSCREEN_CHILD_TRACE
            {
                let child_bits = env.cpu.regs()[2];
                if child_bits == 0 {
                    log!("BTC MAINSCREEN CHILD: {} child=nil", btc_sel_name);
                } else {
                    let child = crate::objc::id::from_bits(child_bits);
                    let child_class = {
                        let cls = ObjC::read_isa(child, &env.mem);
                        env.objc.get_class_name(cls).to_string()
                    };
                    log!(
                        "BTC MAINSCREEN CHILD: {} child=0x{:08x} class={}",
                        btc_sel_name,
                        child_bits,
                        child_class
                    );
                    std::env::set_var(
                        format!("MEGAHLE_BTC_LAST_CHILD_{}", child_class),
                        format!("{}", child_bits),
                    );
                }
            }

            let mut forced_sprite_bits: Option<u32> = None;

            {
                let regs = env.cpu.regs_mut();

                if regs[2] == 0 {
                    let already_rescued_bg =
                        std::env::var("MEGAHLE_BTC_BG_RESCUED").ok().as_deref() == Some("1");

                    if !already_rescued_bg {
                        if let Ok(sprite_raw) = std::env::var("MEGAHLE_BTC_LAST_CCSPRITE") {
                            if let Ok(sprite_bits) = sprite_raw.parse::<u32>() {
                                regs[2] = sprite_bits;
                                forced_sprite_bits = Some(sprite_bits);
                                std::env::set_var("MEGAHLE_BTC_BG_RESCUED", "1");
                                log!(
                                    "BTC FORCE SPRITE: one-shot bg rescue {} nil child -> 0x{:08x}",
                                    btc_sel_name,
                                    sprite_bits
                                );
                            }
                        }
                    } else {
                        log!(
                            "BTC NIL CHILD: MainScreen {} still got nil child after bg rescue; likely missing menu/menuitem factory",
                            btc_sel_name
                        );
                    }
                }
            }

            if let Some(sprite_bits) = forced_sprite_bits {
                // BTC_CENTER_FORCED_SPRITE
                // The rescue sprite is valid, but without the real factory return path
                // it can stay positioned at 0,0. Center it in the 640x480 scene.
                let saved_r0_r3 = [
                    env.cpu.regs()[0],
                    env.cpu.regs()[1],
                    env.cpu.regs()[2],
                    env.cpu.regs()[3],
                ];

                let sprite_id = crate::objc::id::from_bits(sprite_bits);
                let set_position_sel = env
                    .objc
                    .register_host_selector("setPosition:".to_string(), &mut env.mem);
                let sx = std::env::var("MEGAHLE_BTC_SPRITE_X")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(300.0);
                let sy = std::env::var("MEGAHLE_BTC_SPRITE_Y")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(240.0);
                let pos = crate::frameworks::core_graphics::CGPoint { x: sx, y: sy };

                let _: () = msg_send_no_type_checking(env, (sprite_id, set_position_sel, pos));

                // BTC_SCALE_FORCED_SPRITE
                // Mainscreen.png is a little wider than the current 640x480 view;
                // scale it down slightly instead of sliding it forever.
                let scale = std::env::var("MEGAHLE_BTC_SPRITE_SCALE")
                    .ok()
                    .and_then(|v| v.parse::<f32>().ok())
                    .unwrap_or(0.96);
                let set_scale_sel = env
                    .objc
                    .register_host_selector("setScale:".to_string(), &mut env.mem);
                let _: () = msg_send_no_type_checking(env, (sprite_id, set_scale_sel, scale));
                log!("BTC FORCE SPRITE: scaled forced child to {}", scale);

                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                env.cpu.regs_mut()[2] = sprite_bits;

                log!("BTC FORCE SPRITE: centered forced child at {},{}", sx, sy);
            }
        }
    }


    // MEGAHLE_BTC_FORCE_PHYSIC_FLOOR
    // BTC Sports compatibility: if the background static/floor body is missing,
    // keep PhysicEntity nodes inside the visible box so the cookie cannot float/fall away forever.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_PHYSIC_FLOOR").is_ok()
        && selector.as_str(&env.mem) == "setPosition:"
        && receiver != nil
        && {
            let ptr = receiver.to_bits();
            let slots = [
                &BTC_PHYSIC_ENTITY_0,
                &BTC_PHYSIC_ENTITY_1,
                &BTC_PHYSIC_ENTITY_2,
                &BTC_PHYSIC_ENTITY_3,
                &BTC_PHYSIC_ENTITY_4,
                &BTC_PHYSIC_ENTITY_5,
                &BTC_PHYSIC_ENTITY_6,
                &BTC_PHYSIC_ENTITY_7,
            ];
            slots.iter().any(|slot| {
                slot.load(std::sync::atomic::Ordering::Relaxed) == ptr
            })
        }
    {
        let mut x = f32::from_bits(env.cpu.regs()[2]);
        let mut y = f32::from_bits(env.cpu.regs()[3]);

        let min_x: f32 = std::env::var("MEGAHLE_BTC_FLOOR_MIN_X").ok().and_then(|v| v.parse().ok()).unwrap_or(80.0);
        let max_x: f32 = std::env::var("MEGAHLE_BTC_FLOOR_MAX_X").ok().and_then(|v| v.parse().ok()).unwrap_or(944.0);
        let floor_y: f32 = std::env::var("MEGAHLE_BTC_FLOOR_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(118.0);
        let ceil_y: f32 = std::env::var("MEGAHLE_BTC_CEIL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(690.0);

        let old_x = x;
        let old_y = y;

        if x < min_x { x = min_x; }
        if x > max_x { x = max_x; }
        if y < floor_y { y = floor_y; }
        if y > ceil_y { y = ceil_y; }

        if (x != old_x) || (y != old_y) {
            log!(
                "BTC FORCE PHYSIC FLOOR: {:?} setPosition ({}, {}) -> ({}, {})",
                receiver,
                old_x,
                old_y,
                x,
                y
            );
            env.cpu.regs_mut()[2] = x.to_bits();
            env.cpu.regs_mut()[3] = y.to_bits();
        }
    }



    // MEGAHLE_BTC_TRACE_DIRECTOR_SIZE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_TRACE_DIRECTOR_SIZE").is_ok()
    {
        let sel = selector.as_str(&env.mem);
        if sel.contains("winSize")
            || sel.contains("displaySize")
            || sel.contains("contentSize")
            || sel.contains("Projection")
            || sel.contains("projection")
            || sel.contains("Viewport")
            || sel.contains("viewport")
            || sel == "setScale:"
            || sel == "setScaleX:"
            || sel == "setScaleY:"
            || sel == "setPosition:"
            || sel == "setAnchorPoint:"
        {
            log!(
                "BTC DIRECTOR/SIZE TRACE recv={:?} class={} sel={} r2={:#010x} r3={:#010x} r4={:#010x} r5={:#010x}",
                receiver,
                env.objc.get_class_name(receiver),
                sel,
                env.cpu.regs()[2],
                env.cpu.regs()[3],
                env.cpu.regs()[4],
                env.cpu.regs()[5],
            );
        }
    }



    // MEGAHLE_BTC_MAINSCREEN_ANY_TOUCH_START disabled; active version is inside BTC INPUT TRACE.

    // BTC_NARROW_INPUT_TRACE
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_INPUT_TRACE").is_ok()
    {
        let sel_name = selector.as_str(&env.mem).to_string();
        let wanted =
            sel_name == "touchesBegan:withEvent:"
            || sel_name == "touchesMoved:withEvent:"
            || sel_name == "touchesEnded:withEvent:"
            || sel_name == "touchesCancelled:withEvent:"
            || sel_name == "touches:withEvent:withTouchType:"
            || sel_name == "processTouchSignals:"
            || sel_name == "updateTouches"
            || sel_name == "addTouches:"
            || sel_name == "removeTouches:"
            || sel_name == "anyTouchBeganThisFrame"
            || sel_name == "anyTouchEndedThisFrame"
            || sel_name == "anyTouchLocation"
            || sel_name == "itemForTouch:"
            || sel_name == "ccTouchBegan:withEvent:"
            || sel_name == "ccTouchMoved:withEvent:"
            || sel_name == "ccTouchEnded:withEvent:"
            || sel_name == "ccTouchesBegan:withEvent:"
            || sel_name == "ccTouchesMoved:withEvent:"
            || sel_name == "ccTouchesEnded:withEvent:"
            || sel_name.ends_with("ButtonTapped:")
            || sel_name == "menuButtonTapped:"
            || sel_name == "play"
            || sel_name == "start"
            || sel_name == "openMenu"
            || sel_name == "loadMenu"
            // BTC_KKINPUT_POLL_TRACE
            || sel_name == "update:"
            || sel_name == "tick:"
            || sel_name == "step:"
            || sel_name == "mainLoop:"
            || sel_name == "processTouchSignals:"
            || sel_name == "processTouchSignals"
            || sel_name == "anyTouchBeganThisFrame"
            || sel_name == "anyTouchEndedThisFrame"
            || sel_name == "anyTouchLocation"
            || sel_name == "locationOfAnyTouchInPhase:"
            || sel_name == "isAnyTouchOnNode:touchPhase:"
            || sel_name == "isAnyMouseButtonDown:"
            || sel_name == "isAnyMouseButtonUpThisFrame:"
            || sel_name == "isMouseButtonDown:"
            || sel_name == "isMouseButtonUpThisFrame:"
            // BTC_SCENE_MANAGER_TRACE
            || sel_name == "sharedGameManager"
            || sel_name == "sharedManager"
            || sel_name == "setNewScene:"
            || sel_name == "replaceScene:"
            || sel_name == "runWithScene:"
            || sel_name == "pushScene:"
            || sel_name == "select"
            || sel_name == "select:"
            || sel_name == "selectBackground:"
            || sel_name == "backToMainMenu"
            || sel_name == "backToMainMenuButtonTapped:"
            || sel_name == "menuButtonTapped:"
            || sel_name == "cookieButtonTapped:"
            || sel_name == "gummyButtonTapped:"
            || sel_name == "gameMenuMain"
            // BTC_SETNEWSCENE_OWNER_TRACE
            || sel_name == "setNewScene"
            || sel_name == "setNewScene:"
            || sel_name == "sceneWithId:"
            || sel_name == "sceneWithID:"
            || sel_name == "scene"
            || sel_name == "node"
            || sel_name == "initGame"
            || sel_name == "startGame"
            || sel_name == "startGame:"
            || sel_name == "newGame"
            || sel_name == "newGame:"
            || sel_name == "gameLayer"
            || sel_name == "gameLayer:"
            || sel_name == "mainMenu"
            || sel_name == "mainMenu:"
            || sel_name == "openGame"
            || sel_name == "openGame:"
            // BTC_MAINSCREEN_FACTORY_TRACE
            || sel_name == "init"
            || sel_name == "init:"
            || sel_name == "onEnter"
            || sel_name == "onEnterTransitionDidFinish"
            || sel_name == "scheduleUpdate"
            || sel_name == "schedule:"
            || sel_name == "schedule:interval:"
            || sel_name == "addChild:"
            || sel_name == "addChild:z:"
            || sel_name == "addChild:z:tag:"
            || sel_name == "insertChild:z:"
            || sel_name == "spriteWithFile:"
            || sel_name == "initWithFile:"
            || sel_name == "buttonWithImage:name:width:enabled:action:"
            || sel_name == "buttonWithTitle:"
            || sel_name == "initWithTarget:selector:items:vaList:"
            || sel_name == "menuWithItems:"
            || sel_name == "itemFromNormalImage:selectedImage:target:selector:"
            || sel_name == "itemFromNormalImage:selectedImage:disabledImage:target:selector:"
            || sel_name == "initFromNormalImage:selectedImage:target:selector:"
            || sel_name == "initFromNormalImage:selectedImage:disabledImage:target:selector:"
            || sel_name == "setPosition:"
            || sel_name == "setAnchorPoint:"
            || sel_name == "setVisible:"
            || sel_name == "setIsTouchEnabled:"
            || sel_name == "setTouchEnabled:"
            || sel_name == "setUserInteractionEnabled:"
            // BTC_ASSET_LOAD_TRACE_MORE
            || sel_name == "addImage:"
            || sel_name == "addImage:forKey:"
            || sel_name == "textureForKey:"
            || sel_name == "removeTexture:"
            || sel_name == "removeTextureForKey:"
            || sel_name == "removeUnusedTextures"
            || sel_name == "addSpriteFramesWithFile:"
            || sel_name == "addSpriteFramesWithFile:textureFile:"
            || sel_name == "spriteFrameByName:"
            || sel_name == "spriteWithSpriteFrameName:"
            || sel_name == "initWithSpriteFrameName:"
            || sel_name == "initWithSpriteFrame:"
            || sel_name == "setDisplayFrame:"
            || sel_name == "setTexture:"
            || sel_name == "setTextureRect:"
            || sel_name == "initWithTexture:"
            || sel_name == "initWithTexture:rect:"
            || sel_name == "initWithTexture:rect:rotated:"
            // BTC_PVR_TEXTURE_TRACE_MORE
            || sel_name == "pvrTextureWithContentsOfFile:"
            || sel_name == "initWithContentsOfFile:"
            || sel_name == "createGLTexture"
            || sel_name == "name"
            || sel_name == "pixelFormat"
            || sel_name == "width"
            || sel_name == "height"
            || sel_name == "contentSize"
            || sel_name == "setAliasTexParameters"
            || sel_name == "setAntiAliasTexParameters"
            // BTC_MENU_REG_TRACE
            || sel_name == "registerWithTouchDispatcher"
            || sel_name == "addTargetedDelegate:priority:swallowsTouches:"
            || sel_name == "addStandardDelegate:priority:"
            || sel_name == "handlerWithDelegate:priority:swallowsTouches:"
            || sel_name == "initWithDelegate:priority:swallowsTouches:"
            || sel_name == "setIsTouchEnabled:"
            || sel_name == "setTouchEnabled:"
            || sel_name == "setEnableUserInteraction:"
            || sel_name == "setUserInteractionEnabled:"
            || sel_name == "menuWithItems:"
            || sel_name == "initWithTarget:selector:items:vaList:"
            || sel_name == "itemForTouch:"
            || sel_name == "selected"
            || sel_name == "unselected"
            || sel_name == "activate"
            || sel_name == "initFromNormalImage:selectedImage:target:selector:"
            || sel_name == "initFromNormalImage:selectedImage:disabledImage:target:selector:"
            || sel_name == "itemFromNormalImage:selectedImage:target:selector:"
            || sel_name == "itemFromNormalImage:selectedImage:disabledImage:target:selector:"
            || sel_name == "buttonWithImage:name:width:enabled:action:"
            || sel_name == "buttonWithTitle:";


        // MEGAHLE_BTC_TOUCH_PULSE
        // BTC Sports direct GameLayer path: the app polls KKInputTouch through nil.
        // Record real EAGLView touch ends so the next few nil KKInputTouch polls can see a press.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_TOUCH_PULSE").is_ok()
            && receiver != nil
        {
            let pulse_sel = selector.as_str(&env.mem).to_string();
            let pulse_class = {
                let cls = ObjC::read_isa(receiver, &env.mem);
                env.objc.get_class_name(cls).to_string()
            };

            if pulse_class == "EAGLView"
                && (pulse_sel == "touchesBegan:withEvent:"
                    || pulse_sel == "touchesEnded:withEvent:"
                    || pulse_sel == "ccTouchesBegan:withEvent:"
                    || pulse_sel == "ccTouchesEnded:withEvent:")
            {
                std::env::set_var("MEGAHLE_BTC_TOUCH_PULSE_FRAMES", "12");
                log!("BTC TOUCH PULSE: armed by {} {}", pulse_class, pulse_sel);
            }
        }


        if wanted {
            let class_name = if receiver == nil {
                "<nil>".to_string()
            } else {
                let cls = ObjC::read_isa(receiver, &env.mem);
                env.objc.get_class_name(cls).to_string()
            };
            log!(
                "BTC INPUT TRACE recv={:?} class={} sel={} r2=0x{:08x} r3=0x{:08x}",
                receiver,
                class_name,
                sel_name,
                env.cpu.regs()[2],
                env.cpu.regs()[3],
            );

            // MEGAHLE_BTC_REAL_ROUND_SETUP
            // Direct GameLayer scene creation skips the menu's normal round initialization.
            // Call selected no-arg setup methods on the real GameLayer after it begins updating.
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP").is_ok()
                && std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_DONE").is_err()
                && receiver != nil
                && class_name == "GameLayer"
                && (sel_name == "onEnter" || sel_name == "update:")
            {
                let delay = std::env::var("MEGAHLE_BTC_REAL_ROUND_SETUP_DELAY")
                    .ok()
                    .and_then(|v| v.parse::<i32>().ok())
                    .unwrap_or(2);

                if delay > 0 {
                    std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_DELAY", format!("{}", delay - 1));
                    log!("BTC REAL ROUND SETUP: waiting, delay now {}", delay - 1);
                } else {
                    std::env::set_var("MEGAHLE_BTC_REAL_ROUND_SETUP_DONE", "1");

                    let saved_r0_r3 = [
                        env.cpu.regs()[0],
                        env.cpu.regs()[1],
                        env.cpu.regs()[2],
                        env.cpu.regs()[3],
                    ];

                    let seq = std::env::var("MEGAHLE_BTC_ROUND_SETUP_SELECTORS")
                        .unwrap_or_else(|_| "initPosition,initRagdollHealth,createRagdollJoints,setHeadSkin".to_string());

                    log!("BTC REAL ROUND SETUP: GameLayer {:?} running {}", receiver, seq);

                    for raw_name in seq.split(',') {
                        let name = raw_name.trim();
                        if name.is_empty() {
                            continue;
                        }

                        let setup_sel = env.objc.register_host_selector(name.to_string(), &mut env.mem);

                        log!("BTC REAL ROUND SETUP: calling {} on {:?}", name, receiver);
                        let _: () = msg_send_no_type_checking(env, (receiver, setup_sel));
                    }

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                    log!("BTC REAL ROUND SETUP: done");
                }
            }



            // BTC transition/object trace: find who owns scene/menu switches.
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                && std::env::var("MEGAHLE_BTC_TRANSITION_TRACE").is_ok()
            {
                let tr_sel = sel_name.to_string();
                let tr_class = class_name.to_string();

                if tr_class.contains("Game")
                    || tr_class.contains("Menu")
                    || tr_sel.contains("Scene")
                    || tr_sel.contains("scene")
                    || tr_sel.contains("Menu")
                    || tr_sel.contains("menu")
                    || tr_sel == "play"
                    || tr_sel == "loadMenu"
                    || tr_sel == "start"
                    || tr_sel == "runWithScene:"
                    || tr_sel == "replaceScene:"
                    || tr_sel == "pushScene:"
                    || tr_sel == "setNewScene:"
                    || tr_sel == "nodeWithScene"
                    || tr_sel == "sharedGameManager"
                {
                    log!(
                        "BTC TRANSITION TRACE recv={:?} class={} sel={}",
                        receiver,
                        tr_class,
                        tr_sel
                    );
                }
            }


            // MEGAHLE_BTC_MAINSCREEN_ANY_TOUCH_START_ACTIVE
            // BTC Sports: title touch can probe selectors or start via a real Cocos class factory.
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                && std::env::var("MEGAHLE_BTC_MAINSCREEN_ANY_TOUCH_START").is_ok()
                && receiver != nil
            {
                let btc_active_sel = sel_name.to_string();
                let btc_active_class = class_name.to_string();

                if std::env::var("MEGAHLE_BTC_MAINSCREEN_START_DONE").is_err()
                    && std::env::var("MEGAHLE_BTC_MAINSCREEN_START_PENDING").is_err()
                    && (btc_active_sel == "touchesEnded:withEvent:"
                        || btc_active_sel == "ccTouchesEnded:withEvent:")
                {
                    std::env::set_var("MEGAHLE_BTC_MAINSCREEN_START_PENDING", "1");
                    log!(
                        "BTC MAINSCREEN TOUCH START ACTIVE: armed by class={} sel={}",
                        btc_active_class,
                        btc_active_sel
                    );
                }

                if std::env::var("MEGAHLE_BTC_MAINSCREEN_START_PENDING").is_ok()
                    && std::env::var("MEGAHLE_BTC_MAINSCREEN_START_DONE").is_err()
                    && btc_active_class == "MainScreen"
                    && btc_active_sel == "update:"
                {
                    std::env::remove_var("MEGAHLE_BTC_MAINSCREEN_START_PENDING");
                    std::env::set_var("MEGAHLE_BTC_MAINSCREEN_START_DONE", "1");

                    let saved_r0_r3 = [
                        env.cpu.regs()[0],
                        env.cpu.regs()[1],
                        env.cpu.regs()[2],
                        env.cpu.regs()[3],
                    ];

                    let responds_sel = env
                        .objc
                        .register_host_selector("respondsToSelector:".to_string(), &mut env.mem);

                    let mut gm: id = std::env::var("MEGAHLE_BTC_GAMEMANAGER")
                        .ok()
                        .and_then(|s| {
                            let t = s.trim();
                            if let Some(hex) = t.strip_prefix("0x") {
                                u32::from_str_radix(hex, 16).ok()
                            } else {
                                t.parse::<u32>().ok().or_else(|| u32::from_str_radix(t, 16).ok())
                            }
                        })
                        .map(id::from_bits)
                        .unwrap_or(nil);

                    if gm == nil {
                        let gm_cls = env.objc.get_known_class("GameManager", &mut env.mem);
                        let shared_sel = env
                            .objc
                            .register_host_selector("sharedGameManager".to_string(), &mut env.mem);
                        gm = msg_send_no_type_checking(env, (gm_cls, shared_sel));
                    }

                    let director_cls = env.objc.get_known_class("CCDirector", &mut env.mem);
                    let shared_director_sel = env
                        .objc
                        .register_host_selector("sharedDirector".to_string(), &mut env.mem);
                    let director: id = msg_send_no_type_checking(env, (director_cls, shared_director_sel));

                    let main_screen_cls = env.objc.get_known_class("MainScreen", &mut env.mem);
                    let game_manager_cls = env.objc.get_known_class("GameManager", &mut env.mem);
                    let game_layer_cls = env.objc.get_known_class("GameLayer", &mut env.mem);
                    let game_menu_main_cls = env.objc.get_known_class("GameMenuMain", &mut env.mem);
                    let cc_scene_cls = env.objc.get_known_class("CCScene", &mut env.mem);

                    if std::env::var("MEGAHLE_BTC_START_SELECTOR_PROBE").is_ok() {
                        let candidates = std::env::var("MEGAHLE_BTC_START_SELECTOR_CANDIDATES")
                            .unwrap_or_else(|_| {
                                "node,scene,nodeWithScene,gameMenuMain,mainScreen,play,start,begin,initScenes,loadMenu,openMenu,closeMenu,menuButtonTapped:,selectBackground:,backgroundButtonTapped:,arenaButtonTapped:,runningtrackButtonTapped:,ringButtonTapped:,golfButtonTapped:,futballButtonTapped:,materialsButtonTapped:,cookieButtonTapped:,gummyButtonTapped:,setNewScene:,replaceScene:,runWithScene:,pushScene:".to_string()
                            });

                        let targets: [(&str, id); 8] = [
                            ("MainScreen-inst", receiver),
                            ("GameManager-inst", gm),
                            ("CCDirector-inst", director),
                            ("MainScreen-class", main_screen_cls),
                            ("GameManager-class", game_manager_cls),
                            ("GameLayer-class", game_layer_cls),
                            ("GameMenuMain-class", game_menu_main_cls),
                            ("CCScene-class", cc_scene_cls),
                        ];

                        for (target_name, target_obj) in targets.iter() {
                            if *target_obj == nil {
                                log!("BTC START PROBE: target={} is nil", target_name);
                                continue;
                            }

                            for raw in candidates.split(',') {
                                let cand = raw.trim();
                                if cand.is_empty() {
                                    continue;
                                }

                                let cand_sel = env.objc.register_host_selector(cand.to_string(), &mut env.mem);
                                let ok: bool = msg_send_no_type_checking(env, (*target_obj, responds_sel, cand_sel));

                                if ok {
                                    log!(
                                        "BTC START PROBE: target={} obj={:?} RESPONDS selector={}",
                                        target_name,
                                        target_obj,
                                        cand
                                    );
                                }
                            }
                        }

                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                        if std::env::var("MEGAHLE_BTC_START_PROBE_ONLY").is_ok() {
                            log!("BTC START PROBE: probe-only, not starting scene");
                            return;
                        }
                    }

                    if std::env::var("MEGAHLE_BTC_FACTORY_START").is_ok() {
                        let bg_num: i32 = std::env::var("MEGAHLE_BTC_FACTORY_SELECT_BACKGROUND")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(0);

                        if gm != nil {
                            let select_bg_sel = env
                                .objc
                                .register_host_selector("selectBackground:".to_string(), &mut env.mem);
                            let gm_ok: bool = msg_send_no_type_checking(env, (gm, responds_sel, select_bg_sel));

                            if let Ok(bg_file) = std::env::var("MEGAHLE_BTC_FACTORY_SELECT_BACKGROUND_FILE") {
                                let ns_cls = env.objc.get_known_class("NSString", &mut env.mem);
                                let string_sel = env
                                    .objc
                                    .register_host_selector("stringWithUTF8String:".to_string(), &mut env.mem);
                                let cstr = env.mem.alloc_and_write_cstr(bg_file.as_bytes()).cast_const();
                                let bg_ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));

                                log!(
                                    "BTC FACTORY START: GameManager {:?} selectBackground FILE {} ns={:?} responds={}",
                                    gm,
                                    bg_file,
                                    bg_ns,
                                    gm_ok
                                );

                                if gm_ok && bg_ns != nil {
                                    let _: () = msg_send_no_type_checking(env, (gm, select_bg_sel, bg_ns));
                                }
                            } else {
                                log!(
                                    "BTC FACTORY START: GameManager {:?} selectBackground INT {} responds={}",
                                    gm,
                                    bg_num,
                                    gm_ok
                                );
                                if gm_ok {
                                    let _: () = msg_send_no_type_checking(env, (gm, select_bg_sel, bg_num));
                                }
                            }
                        } else {
                            log!("BTC FACTORY START: no GameManager available");
                        }

                        let factory_class_name = std::env::var("MEGAHLE_BTC_FACTORY_CLASS")
                            .unwrap_or_else(|_| "GameMenuMain".to_string());
                        let factory_selector_name = std::env::var("MEGAHLE_BTC_FACTORY_SELECTOR")
                            .unwrap_or_else(|_| "nodeWithScene".to_string());
                        let director_action_name = std::env::var("MEGAHLE_BTC_DIRECTOR_ACTION")
                            .unwrap_or_else(|_| "replaceScene:".to_string());

                        let factory_class: id = match factory_class_name.as_str() {
                            "GameLayer" => game_layer_cls,
                            "GameMenuMain" => game_menu_main_cls,
                            "MainScreen" => main_screen_cls,
                            "CCScene" => cc_scene_cls,
                            _ => game_menu_main_cls,
                        };

                        let factory_sel = env
                            .objc
                            .register_host_selector(factory_selector_name.clone(), &mut env.mem);
                        let director_action_sel = env
                            .objc
                            .register_host_selector(director_action_name.clone(), &mut env.mem);

                        let factory_ok: bool =
                            msg_send_no_type_checking(env, (factory_class, responds_sel, factory_sel));
                        let director_ok: bool =
                            msg_send_no_type_checking(env, (director, responds_sel, director_action_sel));

                        log!(
                            "BTC FACTORY START: class={} obj={:?} selector={} responds={} director={:?} action={} responds={}",
                            factory_class_name,
                            factory_class,
                            factory_selector_name,
                            factory_ok,
                            director,
                            director_action_name,
                            director_ok
                        );

                        if factory_ok && director != nil && director_ok {
                            let scene: id = msg_send_no_type_checking(env, (factory_class, factory_sel));
                            log!(
                                "BTC FACTORY START: factory returned scene/node {:?}; sending director {}",
                                scene,
                                director_action_name
                            );

                            if scene != nil {
                                if std::env::var("MEGAHLE_BTC_ATTACH_GAMEMENU_TO_FACTORY_SCENE").is_ok() {
                                    let menu_factory_sel_name = std::env::var("MEGAHLE_BTC_GAMEMENU_ATTACH_FACTORY_SELECTOR")
                                        .unwrap_or_else(|_| "node".to_string());
                                    let menu_factory_sel = env
                                        .objc
                                        .register_host_selector(menu_factory_sel_name.clone(), &mut env.mem);

                                    let menu_ok: bool =
                                        msg_send_no_type_checking(env, (game_menu_main_cls, responds_sel, menu_factory_sel));

                                    log!(
                                        "BTC FACTORY START: attach GameMenuMain class={:?} selector={} responds={}",
                                        game_menu_main_cls,
                                        menu_factory_sel_name,
                                        menu_ok
                                    );

                                    if menu_ok {
                                        let menu: id = msg_send_no_type_checking(env, (game_menu_main_cls, menu_factory_sel));
                                        log!("BTC FACTORY START: GameMenuMain factory returned {:?}", menu);

                                        if menu != nil {
                                            let menu_s = format!("{:?}", menu).trim_start_matches("0x").to_string();
                                            std::env::set_var("MEGAHLE_BTC_GAMEMENU", menu_s);

                                            if let Ok(z_s) = std::env::var("MEGAHLE_BTC_ATTACH_GAMEMENU_Z") {
                                                let z: i32 = z_s.parse().unwrap_or(9999);
                                                let add_child_z_sel = env
                                                    .objc
                                                    .register_host_selector("addChild:z:".to_string(), &mut env.mem);
                                                let scene_add_z_ok: bool =
                                                    msg_send_no_type_checking(env, (scene, responds_sel, add_child_z_sel));

                                                log!(
                                                    "BTC FACTORY START: scene {:?} addChild:z: menu {:?} z={} responds={}",
                                                    scene,
                                                    menu,
                                                    z,
                                                    scene_add_z_ok
                                                );

                                                if scene_add_z_ok {
                                                    let _: () = msg_send_no_type_checking(env, (scene, add_child_z_sel, menu, z));
                                                }
                                            } else {
                                                let add_child_sel = env
                                                    .objc
                                                    .register_host_selector("addChild:".to_string(), &mut env.mem);
                                                let scene_add_ok: bool =
                                                    msg_send_no_type_checking(env, (scene, responds_sel, add_child_sel));

                                                log!(
                                                    "BTC FACTORY START: scene {:?} addChild: menu {:?} responds={}",
                                                    scene,
                                                    menu,
                                                    scene_add_ok
                                                );

                                                if scene_add_ok {
                                                    let _: () = msg_send_no_type_checking(env, (scene, add_child_sel, menu));
                                                }
                                            }

                                            if std::env::var("MEGAHLE_BTC_LOAD_ATTACHED_GAMEMENU").is_ok() {
                                                let load_menu_sel = env
                                                    .objc
                                                    .register_host_selector("loadMenu".to_string(), &mut env.mem);
                                                let load_ok: bool =
                                                    msg_send_no_type_checking(env, (menu, responds_sel, load_menu_sel));
                                                log!(
                                                    "BTC FACTORY START: GameMenuMain {:?} loadMenu responds={}",
                                                    menu,
                                                    load_ok
                                                );
                                                if load_ok {
                                                    let _: () = msg_send_no_type_checking(env, (menu, load_menu_sel));
                                                }
                                            }
                                        }
                                    }
                                }

                                let _: () = msg_send_no_type_checking(env, (director, director_action_sel, scene));
                            } else {
                                log!("BTC FACTORY START: factory returned nil");
                            }
                        } else {
                            log!("BTC FACTORY START: not starting; missing factory or director action");
                        }

                        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                        log!("BTC MAINSCREEN TOUCH START ACTIVE: consumed update after factory start");
                        return;
                    }

                    log!("BTC MAINSCREEN TOUCH START ACTIVE: no start mode selected");
                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
                    return;
                }
            }

        }
    }

    // BTC_SCENE_TRACE
    if std::env::var("MEGAHLE_BTC_SCENE_TRACE").is_ok() {
        let sel_name = selector.as_str(&env.mem).to_string();
        let interesting =
            sel_name.contains("Scene")
            || sel_name.contains("scene")
            || sel_name.contains("Layer")
            || sel_name.contains("layer")
            || sel_name.contains("Sprite")
            || sel_name.contains("sprite")
            || sel_name == "applicationDidFinishLaunching:"
            || sel_name == "application:didFinishLaunchingWithOptions:"
            || sel_name == "runWithScene:"
            || sel_name == "replaceScene:"
            || sel_name == "pushScene:"
            || sel_name == "popScene"
            || sel_name == "startAnimation"
            || sel_name == "stopAnimation"
            || sel_name == "mainLoop:"
            || sel_name == "draw"
            || sel_name == "visit"
            || sel_name == "onEnter"
            || sel_name == "onExit"
            || sel_name == "addChild:"
            || sel_name == "addChild:z:"
            || sel_name == "addChild:z:tag:"
            || sel_name == "init"
            || sel_name == "initWithFile:"
            || sel_name == "initWithSpriteFrameName:";

        if interesting {
            let class_name = if receiver == nil {
                "<nil>".to_string()
            } else {
                let cls = ObjC::read_isa(receiver, &env.mem);
                env.objc.get_class_name(cls).to_string()
            };
            log!(
                "BTC SCENE TRACE recv={:?} class={} sel={}",
                receiver,
                class_name,
                sel_name
            );
        }

        // BTC_CHILD_TRACE
        if sel_name == "addChild:"
            || sel_name == "addChild:z:"
            || sel_name == "addChild:z:tag:"
            || sel_name == "insertChild:z:"
            || sel_name == "addObject:"
            || sel_name == "insertObject:atIndex:"
            || sel_name == "objectAtIndex:"
            || sel_name == "count"
            || sel_name == "visit"
        {
            let regs = env.cpu.regs();
            let arg0 = crate::objc::id::from_bits(regs[2]);
            let arg1_raw = regs[3];

            let recv_class = if receiver == nil {
                "<nil>".to_string()
            } else {
                let cls = ObjC::read_isa(receiver, &env.mem);
                env.objc.get_class_name(cls).to_string()
            };

            let arg0_class = if arg0 == nil {
                "<nil>".to_string()
            } else {
                let cls = ObjC::read_isa(arg0, &env.mem);
                env.objc.get_class_name(cls).to_string()
            };

            log!(
                "BTC CHILD TRACE recv={:?} recv_class={} sel={} arg0={:?} arg0_class={} r3=0x{:08x}",
                receiver,
                recv_class,
                sel_name,
                arg0,
                arg0_class,
                arg1_raw
            );
        }
    };
    // Host-side recursion guard. If an Objective-C method (typically
    // `hitTest:withEvent:` or `pointInside:withEvent:`) ends up recursing
    // into itself indirectly, the host call stack balloons because every
    // round trip goes host -> guest -> host. Without this guard that path
    // SIGSEGVs the whole emulator once the native stack is exhausted.
    //
    // We use a thread-local counter instead of tracking it in
    // `Environment`, since `objc_msgSend_inner` is the single chokepoint
    // through which every dispatch (host or guest) must pass.
    //
    // 128 is a deliberate compromise: real iOS view hierarchies rarely go
    // deeper than ~50 nested `nextResponder`/`hitTest:` levels, and a small
    // limit keeps us well clear of Android's 1 MB default thread stack
    // (each `objc_msgSend_inner` host frame is several KB once Rust adds
    // local variables, log!() temporaries, and the dispatch trampoline).
    const MAX_DEPTH: usize = 128;
    thread_local! {
        static DISPATCH_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }
    let depth = DISPATCH_DEPTH.with(|d| {
        let new = d.get() + 1;
        d.set(new);
        new
    });
    struct DepthGuard;
    impl Drop for DepthGuard {
        fn drop(&mut self) {
            DISPATCH_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
        }
    }
    let _guard = DepthGuard;
    if depth > MAX_DEPTH {
        let sel_name = selector.as_str(&env.mem).to_string();

        if env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump")
            && (sel_name == "activate"
                || sel_name == "selected"
                || sel_name == "unselected"
                || sel_name == "animateFocusMenuItem:"
                || sel_name == "animateFocusLoseMenuItem:"
                || sel_name.contains("Button")
                || sel_name.contains("button")
                || sel_name.contains("play")
                || sel_name.contains("Play")
                || sel_name.contains("level")
                || sel_name.contains("Level"))
        {
            log!(
                "MegaHLE MinionJump ObjC dispatch selector={} receiver={:?}",
                sel_name,
                receiver
            );
        }
        log!(
            "Warning: objc_msgSend recursion limit ({}) exceeded while dispatching \"{}\" to {:?}; bailing out with a nil return.",
            MAX_DEPTH,
            sel_name,
            receiver,
        );
        // Special handling for allocWithZone: — if recursion is hit during
        // allocation, perform the allocation directly using NSObject's
        // fallback path rather than returning nil (which causes cascading
        // failures like "texture cannot be nil!" in games).
        if sel_name == "allocWithZone:" {
            let obj =
                env.objc
                    .alloc_object(receiver, Box::new(super::TrivialHostObject), &mut env.mem);
            env.cpu.regs_mut()[0] = obj.to_bits();
            return;
        }
        env.cpu.regs_mut()[0..2].fill(0);
        return;
    }

    let message_type_info = env.objc.message_type_info.take();

    if receiver == nil {
        // https://developer.apple.com/library/archive/documentation/Cocoa/Conceptual/ObjectiveC/Chapters/ocObjectsClasses.html#//apple_ref/doc/uid/TP30001163-CH11-SW7
        log_dbg!("[nil {}]", selector.as_str(&env.mem));
        env.cpu.regs_mut()[0..2].fill(0);
        return;
    }

    let orig_class = super2.unwrap_or_else(|| ObjC::read_isa(receiver, &env.mem));
    // Graceful exit if isa is nil — this typically means the object was
    // already deallocated (use-after-free in guest code) or was never
    // properly allocated. Per Apple's Objective-C runtime behavior,
    // messaging a deallocated object is undefined behavior, but we handle
    // it gracefully by returning nil/0 instead of crashing.
    if orig_class == nil {
        // Rate-limit these warnings to avoid flooding the log when the
        // guest app has a use-after-free bug that triggers repeatedly.
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NIL_ISA_COUNT: AtomicUsize = AtomicUsize::new(0);
        const NIL_ISA_LOG_LIMIT: usize = 8;
        let count = NIL_ISA_COUNT.fetch_add(1, Ordering::Relaxed);
        if count < NIL_ISA_LOG_LIMIT {
            log!(
                "Warning: receiver {:?} has nil isa! Ignoring message \"{}\". \
                 (This usually means the object was already freed — use-after-free \
                 in guest code.) [{}/{}]",
                receiver,
                selector.as_str(&env.mem),
                count + 1,
                NIL_ISA_LOG_LIMIT,
            );
        } else if count == NIL_ISA_LOG_LIMIT {
            log!(
                "Warning: suppressing further nil-isa warnings ({} already logged). \
                 The guest app has use-after-free bugs.",
                NIL_ISA_LOG_LIMIT,
            );
        }
        env.cpu.regs_mut()[0..2].fill(0);
        return;
    }

    // Lazily dispatch `+initialize` to the receiver's class (and its
    // superclasses) before this message reaches its IMP. Skipped for super
    // calls — the calling class is already initialized by the time we reach
    // a `super` call site inside one of its methods.
    if super2.is_none() {
        let class_to_init = if let Some(host_object) = env.objc.get_host_object(orig_class) {
            if let Some(co) = host_object
                .as_any()
                .downcast_ref::<super::ClassHostObject>()
            {
                if co.is_metaclass {
                    // Class method: receiver itself is the class.
                    receiver
                } else {
                    // Instance method: orig_class is the class.
                    orig_class
                }
            } else {
                nil
            }
        } else {
            nil
        };
        if class_to_init != nil {
            ensure_class_initialized(env, class_to_init);
        }
    }

    // MegaHLE: Minion Jump per-button callback map.
    //
    // Old patches forced callbacks by global coordinates/screen state. That made
    // unrelated buttons jump to level select/menu. This captures the target and
    // selector from each GrowButton/GrowStarButton factory call, maps the returned
    // button object to its own callback, then fires that exact callback when that
    // exact button's release animation runs.
    static MINIONJUMP_BUTTON_CALLBACKS: std::sync::OnceLock<
        // button, target, selector, stage_number (0 for non-level buttons)
        std::sync::Mutex<Vec<(u32, u32, u32, u32)>>,
    > = std::sync::OnceLock::new();
    static MINIONJUMP_BUTTON_CALLBACK_REENTRY: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(false);
    static MINIONJUMP_UNLOCKED_LEVEL: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(25);
    static MINIONJUMP_CURRENT_LEVEL: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);

    let minion_active = env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump");
    let minion_sel_name = if minion_active {
        selector.as_str(&env.mem).to_string()
    } else {
        String::new()
    };
    let minion_class_name = if minion_active {
        env.objc.get_class_name(orig_class).to_owned()
    } else {
        String::new()
    };

    let minion_release_arg0 = env.cpu.regs()[2];
    let mut minion_factory_should_map = false;
    let mut minion_factory_target: u32 = 0;
    let mut minion_factory_sel: u32 = 0;
    let mut minion_factory_stage: u32 = 0;
    let mut minion_factory_note = String::new();
    let mut minion_factory_clears_scene_map = false;
    let mut minion_factory_unlocks_next_level = false;
    let mut minion_level_prefired = false;

    if minion_active
        && minion_class_name == "GrowButton"
        && minion_sel_name == "buttonWithSprite:selectImage:target:selector:"
    {
        let sp = env.cpu.regs()[13];
        let sp_ptr = crate::mem::ConstPtr::<u8>::from_bits(sp);

        // r0=self/class, r1=_cmd, r2=sprite, r3=selectImage.
        // stack[0]=target, stack[1]=selector.
        minion_factory_target = u32::from_le_bytes(env.mem.bytes_at(sp_ptr, 4).try_into().unwrap());
        minion_factory_sel =
            u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 4, 4).try_into().unwrap());

        if minion_factory_target != 0 && minion_factory_sel != 0 {
            let callback_sel_ptr = crate::mem::ConstPtr::<u8>::from_bits(minion_factory_sel);
            let callback_sel: crate::objc::SEL = unsafe { std::mem::transmute(callback_sel_ptr) };
            let callback_name = callback_sel.as_str(&env.mem).to_string();

            minion_factory_should_map = true;
            minion_factory_note = callback_name.clone();

            // Scene root buttons are created when a new scene/menu is built.
            // Clear old button->callback mappings here so reused guest object
            // addresses cannot fire stale callbacks from a previous scene.
            if callback_name == "playAction"
                || callback_name == "backAction"
                || callback_name == "selPause"
            {
                minion_factory_clears_scene_map = true;
            }

            // In this game, a result-screen nextAction button is only created
            // after a level has been cleared. Unlock the following stage as soon
            // as that result screen exists, so returning to level select keeps progress.
            if callback_name == "nextAction" {
                minion_factory_unlocks_next_level = true;
            }

            log!(
                "MegaHLE MinionJump factory GrowButton target=0x{:08x} selector={}",
                minion_factory_target,
                callback_name
            );
        }
    }

    if minion_active
        && minion_class_name == "GrowStarButton"
        && minion_sel_name
            == "buttonWithSpriteFrame:selectframeName:stageNumber:starCount:locked:tag:target:selector:"
    {
        let sp = env.cpu.regs()[13];
        let sp_ptr = crate::mem::ConstPtr::<u8>::from_bits(sp);

        // r0=self/class, r1=_cmd, r2=spriteFrame, r3=selectframeName.
        // stack[0]=stageNumber, stack[1]=starCount, stack[2]=locked,
        // stack[3]=tag, stack[4]=target, stack[5]=selector.
        let stage_number = u32::from_le_bytes(env.mem.bytes_at(sp_ptr, 4).try_into().unwrap());
        let star_count = u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 4, 4).try_into().unwrap());
        let mut locked = u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 8, 4).try_into().unwrap());
        let tag = u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 12, 4).try_into().unwrap());

        let unlocked_level = MINIONJUMP_UNLOCKED_LEVEL.load(std::sync::atomic::Ordering::Relaxed);
        if stage_number <= 25 && locked != 0 {
            let locked_arg_ptr = crate::mem::MutPtr::<u8>::from_bits(sp + 8);
            env.mem
                .bytes_at_mut(locked_arg_ptr, 4)
                .copy_from_slice(&0u32.to_le_bytes());
            locked = 0;
            log!(
                "MegaHLE MinionJump: forced stage {} unlocked in GrowStarButton factory (all-levels-unlocked, unlocked_level={})",
                stage_number,
                unlocked_level
            );
        }

        minion_factory_target =
            u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 16, 4).try_into().unwrap());
        minion_factory_sel =
            u32::from_le_bytes(env.mem.bytes_at(sp_ptr + 20, 4).try_into().unwrap());

        if minion_factory_target != 0 && minion_factory_sel != 0 {
            let callback_sel_ptr = crate::mem::ConstPtr::<u8>::from_bits(minion_factory_sel);
            let callback_sel: crate::objc::SEL = unsafe { std::mem::transmute(callback_sel_ptr) };
            let callback_name = callback_sel.as_str(&env.mem).to_string();

            log!(
                "MegaHLE MinionJump factory GrowStarButton stage={} stars={} locked={} tag={} target=0x{:08x} selector={}",
                stage_number,
                star_count,
                locked,
                tag,
                minion_factory_target,
                callback_name
            );

            // Only map usable level buttons. Stage 1 is forced unlocked above.
            if locked == 0 && callback_name == "selectLVAction:" {
                minion_factory_should_map = true;
                minion_factory_stage = stage_number;
                minion_factory_note = format!("stage{}:{}", stage_number, callback_name);
            }
        }
    }

    // MegaHLE: Minion Jump selected level index override.
    //
    // LevelSelect selection enters gameplay for every unlocked tile now, but the
    // gameplay layout code asks the app for currentstage/getCurrentStage. If that
    // stays at 0, every selected level loads level 1's layout.
    if env.bundle.bundle_identifier_opt() == Some("com.apprisetec9.minionjump") {
        let minion_stage_sel_name = selector.as_str(&env.mem).to_string();
        if minion_stage_sel_name == "getCurrentStage"
            || minion_stage_sel_name == "currentstage"
            || minion_stage_sel_name == "currentStage"
        {
            let selected_stage_index: u32 =
                std::env::var("MEGAHLE_MINIONJUMP_SELECTED_STAGE_INDEX")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0);

            log!(
                "MegaHLE MinionJump: overriding {} -> {}",
                minion_stage_sel_name,
                selected_stage_index
            );

            env.cpu.regs_mut()[0] = selected_stage_index;
            env.cpu.regs_mut()[1] = 0;
            return;
        }
    }

    // Traverse the chain of superclasses to find the method implementation.
    let mut class = orig_class;
    loop {
        if class == nil {
            assert!(class != orig_class);
            let class_host_object = env.objc.get_host_object(orig_class).unwrap();
            let &super::ClassHostObject {
                ref name,
                is_metaclass,
                ..
            } = class_host_object.as_any().downcast_ref().unwrap();
                // MegaHLE_BUDDY_DISPATCH_MISSING_ADSDK_FIX
                // Kick the Buddy bundles Tapdaq. Missing ad SDK calls must not return nil,
                // or the game reaches a live black render loop with only a 1x1 placeholder texture.
                {
                    let _buddy_cls = name.as_str();
                    if _buddy_cls == "Tapdaq"
                        || _buddy_cls == "TDPlacement"
                        || _buddy_cls == "TDProperties"
                        || _buddy_cls.starts_with("TD")
                    {
                        let _buddy_sel = selector.as_str(&env.mem);
                        log!(
                            "MegaHLE Buddy dispatch fix: ad SDK class {} selector {} -> non-nil no-op",
                            _buddy_cls,
                            _buddy_sel
                        );
                        env.cpu.regs_mut()[0] = receiver.to_bits();
                        env.cpu.regs_mut()[1] = 0;
                        return;
                    }
                }


            // MegaHLE_BUDDY_NSValue_initWithBytes_objCType_FIX

            // Kick the Buddy calls -[NSValue initWithBytes:objCType:] during startup.

            // Returning nil/0 poisons startup and leaves the app presenting black frames.

            // Full byte-backed NSValue storage can come later; returning self is safer.

            let _megahle_buddy_sel = selector.as_str(&env.mem);

            if name.as_str() == "NSValue" && _megahle_buddy_sel == "initWithBytes:objCType:" {

                log!("MegaHLE Buddy compat: NSValue initWithBytes:objCType: -> returning receiver");

                env.cpu.regs_mut()[0] = receiver.to_bits();

                env.cpu.regs_mut()[1] = 0;

                return;

            }


            // REAL_BUDDY_FIX missing floatValue register fallback.
            // Some Buddy/Buddyman config objects, especially BNSource, are sent
            // floatValue. Returning 0 collapses projection/config values and
            // leaves the game presenting an empty/black scene.
            let real_buddy_missing_sel = selector.as_str(&env.mem).to_string();
            if real_buddy_missing_sel == "floatValue"
                && !env.is_app_picker
                && matches!(
                    env.bundle.bundle_identifier(),
                    "com.chillfleet.buddy" | "com.crustalli.ktbnmhd" | "com.playgendary.bear.adfree"
                )
            {
                log!(
                    "REAL_BUDDY_FIX missing floatValue on object {:?} class {} -> 1.0",
                    receiver,
                    name
                );
                env.cpu.regs_mut()[0] = 1.0f32.to_bits();
                env.cpu.regs_mut()[1] = 0;
                return;
            }

            // --- ИСПРАВЛЕНИЕ ЗДЕСЬ: заменили panic! на log! (мягкий фейл
            // форка) ---
            log!(
                "Warning: {} {:?} ({}class \"{}\", {:?}){} does not respond to selector \"{}\"! Returning 0.",
                if is_metaclass { "Class" } else { "Object" },
                receiver,
                if is_metaclass { "meta" } else { "" },
                name,
                orig_class,
                if super2.is_some() {
                    "'s superclass"
                } else {
                    ""
                },
                selector.as_str(&env.mem),
            );

            // Имитируем возврат nil/0, чтобы приложение продолжило работу
            env.cpu.regs_mut()[0..2].fill(0);
            return;
            // ------------------------------------------------------------
        }

        let Some(host_object) = env.objc.get_host_object(class) else {
            log_dbg!(
                "Warning: class {:?} in superclass chain of {:?} has no host object — stopping dispatch",
                class, receiver
            );
            env.cpu.regs_mut()[0..2].fill(0);
            return;
        };

        if let Some(&super::ClassHostObject {
            superclass,
            ref methods,
            ref name,
            ..
        }) = host_object.as_any().downcast_ref()
        {
            // Skip method lookup on first iteration if this is the super-call
            // variant of objc_msgSend (look up the superclass first)
            if super2.is_some() && class == orig_class {
                class = superclass;
                continue;
            }

            if let Some(imp) = methods.get(&selector) {
                log_dbg!("Found method on: {}", name);
                match imp {
                    IMP::Host(host_imp) => {
                        // TODO: do type checks when calling GuestIMPs too.
                        // That requires using Objective-C type strings,
                        // rather than Rust types, and should probably
                        // warn rather than panicking,
                        // because apps might rely on type punning.
                        if let Some((sent_type_id, sent_type_desc)) = message_type_info {
                            let (expected_type_id, expected_type_desc) = host_imp.type_info();
                            if sent_type_id != expected_type_id {
                                let msg = format!(
                                    "\
Type mismatch when sending message {} to {:?}!
- Message has type: {:?} / {}
- Method expects type: {:?} / {}",
                                    selector.as_str(&env.mem),
                                    receiver,
                                    sent_type_id,
                                    sent_type_desc,
                                    expected_type_id,
                                    expected_type_desc
                                );
                                if tolerate_type_mismatch {
                                    log!("Warning: {}", msg);
                                } else {
                                    log_dbg!("{}", msg); // Мягкий фейл, чтобы не падать
                                }
                            }
                        }
                        host_imp.call_from_guest(env)
                    }
                    // We can't create a new stack frame, because that would
                    // interfere with pass-through of stack arguments.
                    IMP::Guest(guest_imp) => guest_imp.call_without_pushing_stack_frame(env),
                }

                if minion_active && minion_factory_should_map {
                    let returned_button = env.cpu.regs()[0];
                    if returned_button != 0 {
                        let map = MINIONJUMP_BUTTON_CALLBACKS
                            .get_or_init(|| std::sync::Mutex::new(Vec::new()));
                        let mut map = map.lock().unwrap();

                        if minion_factory_clears_scene_map {
                            map.clear();
                            log!(
                                "MegaHLE MinionJump: cleared button callback map for new scene at selector={}",
                                minion_factory_note
                            );
                        }

                        if minion_factory_unlocks_next_level {
                            let cur =
                                MINIONJUMP_CURRENT_LEVEL.load(std::sync::atomic::Ordering::Relaxed);
                            if cur != 0 {
                                MINIONJUMP_UNLOCKED_LEVEL
                                    .fetch_max(cur + 1, std::sync::atomic::Ordering::Relaxed);
                                log!(
                                    "MegaHLE MinionJump: unlocked through stage {} from result nextAction factory",
                                    cur + 1
                                );
                            }
                        }

                        map.retain(|(button, _, _, _)| *button != returned_button);
                        map.push((
                            returned_button,
                            minion_factory_target,
                            minion_factory_sel,
                            minion_factory_stage,
                        ));

                        log!(
                            "MegaHLE MinionJump: mapped button=0x{:08x} -> target=0x{:08x} selector={}",
                            returned_button,
                            minion_factory_target,
                            minion_factory_note
                        );
                    }
                }

                if minion_active
                    && (minion_class_name == "GrowButton" || minion_class_name == "GrowStarButton")
                    && minion_sel_name == "animateFocusLoseMenuItem:"
                {
                    let receiver_bits = receiver.to_bits();
                    let arg_button_bits = minion_release_arg0;
                    let mapped = {
                        let map = MINIONJUMP_BUTTON_CALLBACKS
                            .get_or_init(|| std::sync::Mutex::new(Vec::new()));
                        let map = map.lock().unwrap();
                        map.iter()
                            .find(|(button, _, _, _)| {
                                *button == receiver_bits || *button == arg_button_bits
                            })
                            .copied()
                    };

                    if let Some((mapped_button, target_raw, sel_raw, mapped_stage)) = mapped {
                        if target_raw != 0
                            && sel_raw != 0
                            && !MINIONJUMP_BUTTON_CALLBACK_REENTRY
                                .swap(true, std::sync::atomic::Ordering::Relaxed)
                        {
                            let target_id = id::from_bits(target_raw);
                            let callback_sel_ptr = crate::mem::ConstPtr::<u8>::from_bits(sel_raw);
                            let callback_sel: crate::objc::SEL =
                                unsafe { std::mem::transmute(callback_sel_ptr) };
                            let callback_name = callback_sel.as_str(&env.mem).to_string();
                            // For this app's selectLVAction:, the release argument is the
                            // sender that carries the Cocos2D menu item/tag correctly. Passing the
                            // wrapper GrowStarButton as sender makes the level tile animate but not
                            // actually start the level on rebuilt level-select scenes.
                            let sender = id::from_bits(minion_release_arg0);

                            if mapped_stage != 0 && callback_name == "selectLVAction:" {
                                MINIONJUMP_CURRENT_LEVEL
                                    .store(mapped_stage, std::sync::atomic::Ordering::Relaxed);

                                // This matches the only log-proven working path: let
                                // GrowStarButton animateFocusLoseMenuItem: run first, then call
                                // selectLVAction: with the original guest register state. Do not
                                // pass an explicit sender and do not call loadLevel: directly.
                                let saved_r0_r3 = [
                                    env.cpu.regs()[0],
                                    env.cpu.regs()[1],
                                    env.cpu.regs()[2],
                                    env.cpu.regs()[3],
                                ];

                                // All-level unlock needs selectLVAction: to see the selected
                                // stage button, not the inner release animation object. The release
                                // object works for stage 1 but keeps reporting tag 0 for other
                                // stages, which makes every tile load level 1.
                                //
                                // Stage 1 uses tag 0, stage 2 uses tag 1, etc. Force that tag onto
                                // BOTH objects, then inject the mapped GrowStarButton into r2 for
                                // the old no-arg compatibility call.
                                let level_tag = mapped_stage.saturating_sub(1) as i32;
                                let set_tag_sel = env
                                    .objc
                                    .register_host_selector("setTag:".to_string(), &mut env.mem);
                                let release_sender = id::from_bits(minion_release_arg0);
                                let mapped_sender = id::from_bits(mapped_button);
                                let _: () = msg_send_no_type_checking(
                                    env,
                                    (release_sender, set_tag_sel, level_tag),
                                );
                                if mapped_sender != release_sender {
                                    let _: () = msg_send_no_type_checking(
                                        env,
                                        (mapped_sender, set_tag_sel, level_tag),
                                    );
                                }

                                let selected_stage_index = mapped_stage.saturating_sub(1);

                                std::env::set_var(
                                    "MEGAHLE_MINIONJUMP_SELECTED_STAGE_INDEX",
                                    format!("{}", selected_stage_index),
                                );

                                std::env::set_var(
                                    "MEGAHLE_MINIONJUMP_SELECTED_STAGE",
                                    format!("{}", mapped_stage),
                                );

                                log!(


                                    "MegaHLE MinionJump: selected stage {} index {} for gameplay layout",


                                    mapped_stage,


                                    selected_stage_index


                                );

                                log!(


                                    "MegaHLE MinionJump: POST-ANIM all-level select EXPLICIT-MAPPED-SENDER button=0x{:08x} target={:?} selector={} sender=0x{:08x} release_r2=0x{:08x} old_r2=0x{:08x} stage={} tag={}",
                                    mapped_button,
                                    target_id,
                                    callback_name,
                                    mapped_button,
                                    minion_release_arg0,
                                    saved_r0_r3[2],
                                    mapped_stage,
                                    level_tag
                                );

                                // Now that NSUserDefaults reports every stage unlocked/progressed,
                                // call selectLVAction: normally with the actual mapped GrowStarButton
                                // as sender. The no-arg/r2 compatibility path starts gameplay but
                                // leaves the stage index stuck at 0, so every tile loads level 1.
                                let _: () = msg_send_no_type_checking(
                                    env,
                                    (target_id, callback_sel, mapped_sender),
                                );
                                env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                                MINIONJUMP_BUTTON_CALLBACK_REENTRY
                                    .store(false, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }

                            if callback_name == "nextAction" {
                                let cur = MINIONJUMP_CURRENT_LEVEL
                                    .load(std::sync::atomic::Ordering::Relaxed);
                                if cur != 0 {
                                    MINIONJUMP_UNLOCKED_LEVEL
                                        .fetch_max(cur + 1, std::sync::atomic::Ordering::Relaxed);
                                    log!(
                                        "MegaHLE MinionJump: unlocked through stage {} via nextAction",
                                        cur + 1
                                    );
                                }
                            }

                            log!(
                                "MegaHLE MinionJump: queued mapped button=0x{:08x} target={:?} selector={} sender={:?} stage={} sender_source={} until after touchesEnded dispatch",
                                mapped_button,
                                target_id,
                                callback_name,
                                sender,
                                mapped_stage,
                                "release_arg0"
                            );

                            // Do not transition scenes from inside GrowButton's release animation
                            // while UIKit/Cocos2D is still unwinding touchesEnded:. Store normal
                            // scene-changing callbacks and drain them from ui_touch after touch cleanup.
                            std::env::set_var(
                                "MEGAHLE_MINIONJUMP_PENDING_TARGET",
                                format!("{}", target_raw),
                            );
                            std::env::set_var(
                                "MEGAHLE_MINIONJUMP_PENDING_SEL",
                                format!("{}", sel_raw),
                            );
                            std::env::set_var(
                                "MEGAHLE_MINIONJUMP_PENDING_SENDER",
                                format!("{}", sender.to_bits()),
                            );
                            std::env::set_var("MEGAHLE_MINIONJUMP_PENDING_CALLBACK", callback_name);
                            std::env::set_var(
                                "MEGAHLE_MINIONJUMP_PENDING_STAGE",
                                format!("{}", mapped_stage),
                            );

                            MINIONJUMP_BUTTON_CALLBACK_REENTRY
                                .store(false, std::sync::atomic::Ordering::Relaxed);
                        }
                    } else {
                        log!(
                            "MegaHLE MinionJump: no mapped callback for released {} receiver=0x{:08x} arg0=0x{:08x}",
                            minion_class_name,
                            receiver_bits,
                            arg_button_bits
                        );
                    }
                }

                return;
            } else {
                class = superclass;
            }
        } else if let Some(&super::UnimplementedClass {
            ref name,
            is_metaclass,
        }) = host_object.as_any().downcast_ref()
        {
            log!(
                "Class \"{}\" ({:?}) is unimplemented. Call to {} method \"{}\".",
                name,
                class,
                if is_metaclass { "class" } else { "instance" },
                selector.as_str(&env.mem),
            );
            env.cpu.regs_mut()[0..2].fill(0);
            return;
        } else if let Some(&super::FakeClass {
            ref name,
            is_metaclass,
        }) = host_object.as_any().downcast_ref()
        {
            log!(
                "Call to faked class \"{}\" ({:?}) {} method \"{}\". Behaving as if message was sent to nil.",
                name,
                class,
                if is_metaclass { "class" } else { "instance" },
                selector.as_str(&env.mem),
            );
            env.cpu.regs_mut()[0..2].fill(0);
            return;
        } else {
            log!(
                "Item {class:?} in superclass chain of object {receiver:?}'s class {orig_class:?} has an unexpected host object type."
            );
            env.cpu.regs_mut()[0..2].fill(0);
            return;
        }
    }
}

/// Standard variant of `objc_msgSend`. See [objc_msgSend_inner].
#[allow(non_snake_case)]
pub(super) fn objc_msgSend(env: &mut Environment, receiver: id, selector: SEL) {
    objc_msgSend_inner(
        env, receiver, selector, /* super2: */ None, /* tolerate_type_mismatch: */ false,
    )
}

#[allow(non_snake_case)]
pub(crate) fn _touchHLE_objc_msgSend_tolerant(env: &mut Environment, receiver: id, selector: SEL) {
    objc_msgSend_inner(
        env, receiver, selector, /* super2: */ None, /* tolerate_type_mismatch: */ true,
    )
}

/// Variant of `objc_msgSend` for methods that return a struct via a pointer.
/// See [objc_msgSend_inner].
///
/// The first parameter here is the pointer for the struct return.
/// This is an
/// ABI detail that is usually hidden and handled behind-the-scenes by
/// [crate::abi], but `objc_msgSend` is a special case because of the
/// pass-through behaviour.
/// Of course, the pass-through only works if the [IMP]
/// also has the pointer parameter.
/// The caller therefore has to pick the
/// appropriate `objc_msgSend` variant depending on the method it wants to call.
pub(super) fn objc_msgSend_stret(
    env: &mut Environment,
    _stret: MutVoidPtr,
    receiver: id,
    selector: SEL,
) {
    objc_msgSend_inner(
        env, receiver, selector, /* super2: */ None, /* tolerate_type_mismatch: */ false,
    )
}

#[allow(non_snake_case)]
pub(crate) fn _touchHLE_objc_msgSend_stret_tolerant(
    env: &mut Environment,
    _stret: MutVoidPtr,
    receiver: id,
    selector: SEL,
) {
    objc_msgSend_inner(
        env, receiver, selector, /* super2: */ None, /* tolerate_type_mismatch: */ true,
    )
}

#[repr(C, packed)]
/// A pointer to this struct replaces the normal receiver parameter for
/// `objc_msgSendSuper2` and [msg_send_super2].
pub struct objc_super {
    pub receiver: id,
    /// If this is used with `objc_msgSendSuper` (not implemented here, TODO),
    /// this is a pointer to the superclass to look up the method on.
    /// If this is used with `objc_msgSendSuper2`, this is a pointer to a class
    /// and the superclass will be looked up from it.
    pub class: Class,
}
unsafe impl SafeRead for objc_super {}

/// Variant of `objc_msgSend` for supercalls. See [objc_msgSend_inner].
///
/// This variant has a weird ABI because it needs to receive an additional piece
/// of information (a class pointer), but it can't actually take this as an
/// extra parameter, because that would take one of the argument slots reserved
/// for arguments passed onto the method implementation.
/// Hence the [objc_super]
/// pointer in place of the normal [id].
#[allow(non_snake_case)]
pub(super) fn objc_msgSendSuper2(
    env: &mut Environment,
    super_ptr: ConstPtr<objc_super>,
    selector: SEL,
) {
    let objc_super { receiver, class } = env.mem.read(super_ptr);
    // Rewrite first argument to match the normal ABI.
    crate::abi::write_next_arg(&mut 0, env.cpu.regs_mut(), &mut env.mem, receiver);
    objc_msgSend_inner(
        env,
        receiver,
        selector,
        /* super2: */ Some(class),
        /* tolerate_type_mismatch: */ false,
    )
}

#[allow(non_snake_case)]
pub(super) fn objc_msgSendSuper2_stret(
    env: &mut Environment,
    super_ptr: ConstPtr<objc_super>,
    selector: SEL,
) {
    let objc_super { receiver, class } = env.mem.read(super_ptr);
    // Rewrite first argument to match the normal ABI.
    crate::abi::write_next_arg(&mut 0, env.cpu.regs_mut(), &mut env.mem, receiver);
    objc_msgSend_inner(
        env,
        receiver,
        selector,
        /* super2: */ Some(class),
        /* tolerate_type_mismatch: */ false,
    )
}

/// Trait that assists with type-checking of [msg_send]'s arguments.
///
/// - Statically constrains the types of [msg_send]'s arguments so that the
///   first two are always [id] and [SEL].
/// - Provides the type ID to enable dynamic type checking of subsequent
///   arguments and the return type.
///
/// See `impl_HostIMP` for implementations. See also [MsgSendSuperSignature].
pub trait MsgSendSignature: 'static {
    /// Get the [TypeId] and a human-readable description for this signature.
    fn type_info() -> (TypeId, &'static str) {
        #[cfg(debug_assertions)]
        let type_name = std::any::type_name::<Self>();
        // Avoid wasting space on type names in release builds.
        // At the time of writing this saves about 36KB.
        #[cfg(not(debug_assertions))]
        let type_name = "[description unavailable in release builds]";
        (TypeId::of::<Self>(), type_name)
    }
}

// --- Extended implementations for higher number of arguments (7, 8, 9
// parameters) ---
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
    > MsgSendSignature for (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7))
{
}
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
        P8: 'static,
    > MsgSendSignature for (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7, P8))
{
}
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
        P8: 'static,
        P9: 'static,
    > MsgSendSignature for (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7, P8, P9))
{
}

/// Wrapper around [objc_msgSend] which, together with [msg], makes it easy to
/// send messages in host code.
/// Warning: all types are inferred from the
/// call-site and they may not be checked, so be very sure you get them correct!
pub fn msg_send<R, P>(env: &mut Environment, args: P) -> R
where
    fn(&mut Environment, id, SEL): CallFromHost<R, P>,
    fn(&mut Environment, MutVoidPtr, id, SEL): CallFromHost<R, P>,
    (R, P): MsgSendSignature,
    R: GuestRet,
{
    // Provide type info for dynamic type checking.
    env.objc.message_type_info = Some(<(R, P) as MsgSendSignature>::type_info());
    if R::SIZE_IN_MEM.is_some() {
        (objc_msgSend_stret as fn(&mut Environment, MutVoidPtr, id, SEL)).call_from_host(env, args)
    } else {
        (objc_msgSend as fn(&mut Environment, id, SEL)).call_from_host(env, args)
    }
}

pub fn msg_send_no_type_checking<R, P>(env: &mut Environment, args: P) -> R
where
    fn(&mut Environment, id, SEL): CallFromHost<R, P>,
    fn(&mut Environment, MutVoidPtr, id, SEL): CallFromHost<R, P>,
    (R, P): MsgSendSignature,
    R: GuestRet,
{
    if R::SIZE_IN_MEM.is_some() {
        (_touchHLE_objc_msgSend_stret_tolerant as fn(&mut Environment, MutVoidPtr, id, SEL))
            .call_from_host(env, args)
    } else {
        (_touchHLE_objc_msgSend_tolerant as fn(&mut Environment, id, SEL)).call_from_host(env, args)
    }
}

/// Counterpart of [MsgSendSignature] for [msg_send_super2].
pub trait MsgSendSuperSignature: 'static {
    /// Signature with the [objc_super] pointer replaced by [id].
    type WithoutSuper: MsgSendSignature;
}

// --- Extended super-call implementations for higher number of arguments ---
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
    > MsgSendSuperSignature for (R, (ConstPtr<objc_super>, SEL, P1, P2, P3, P4, P5, P6, P7))
{
    type WithoutSuper = (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7));
}
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
        P8: 'static,
    > MsgSendSuperSignature
    for (
        R,
        (ConstPtr<objc_super>, SEL, P1, P2, P3, P4, P5, P6, P7, P8),
    )
{
    type WithoutSuper = (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7, P8));
}
impl<
        R: 'static,
        P1: 'static,
        P2: 'static,
        P3: 'static,
        P4: 'static,
        P5: 'static,
        P6: 'static,
        P7: 'static,
        P8: 'static,
        P9: 'static,
    > MsgSendSuperSignature
    for (
        R,
        (
            ConstPtr<objc_super>,
            SEL,
            P1,
            P2,
            P3,
            P4,
            P5,
            P6,
            P7,
            P8,
            P9,
        ),
    )
{
    type WithoutSuper = (R, (id, SEL, P1, P2, P3, P4, P5, P6, P7, P8, P9));
}

/// [msg_send] but for super-calls (calls [objc_msgSendSuper2]). You probably
/// want to use [msg_super] rather than calling this directly.
pub fn msg_send_super2<R, P>(env: &mut Environment, args: P) -> R
where
    fn(&mut Environment, ConstPtr<objc_super>, SEL): CallFromHost<R, P>,
    fn(&mut Environment, MutVoidPtr, ConstPtr<objc_super>, SEL): CallFromHost<R, P>,
    (R, P): MsgSendSuperSignature,
    R: GuestRet,
{
    // Provide type info for dynamic type checking.
    env.objc.message_type_info = Some(<(R, P) as MsgSendSuperSignature>::WithoutSuper::type_info());
    if R::SIZE_IN_MEM.is_some() {
        // Struct returns (stret) for super-calls aren't implemented yet.
        // Log this clearly and fall through to the non-stret path so the
        // host process keeps running and the caller will simply observe
        // the default-constructed return value via to_regs/to_mem below.
        log!(
            "Warning: msg_send_super2: struct-return (stret) super-call is not implemented; falling back to non-stret dispatch. Result may be unreliable.",
        );
        (objc_msgSendSuper2 as fn(&mut Environment, ConstPtr<objc_super>, SEL))
            .call_from_host(env, args)
    } else {
        (objc_msgSendSuper2 as fn(&mut Environment, ConstPtr<objc_super>, SEL))
            .call_from_host(env, args)
    }
}

/// Macro for sending a message which imitates the Objective-C messaging syntax.
///
/// See [msg_send] for the underlying implementation. Warning: all types are
/// inferred from the call-site and they may not be checked, so be very sure you
/// get them correct!
///
/// ```ignore
/// msg![env; foo setBar:bar withQux:qux];
/// ```
///
/// desugars to:
///
/// ```ignore
/// {
///     let sel = env.objc.lookup_selector("setFoo:withBar").unwrap();
///     msg_send(env, (foo, sel, bar, qux))
/// }
/// ```
///
/// Note that argument values that aren't a bare single identifier like `foo`
/// need to be bracketed.
///
/// See also [msg_class], if you want to send a message to a class.
#[macro_export]
macro_rules! msg {
    [$env:expr; $receiver:tt $name:ident $(: $arg1:tt $($($namen:ident)?: $argn:tt)*)?] => {
        {
            let sel = $crate::objc::selector!($($arg1;)? $name $($(, $($namen)?)*)?);
            let sel = $env.objc.lookup_selector(sel)
                .expect("Unknown selector");
            let args = ($receiver, sel, $($arg1, $($argn),*)?);
            $crate::objc::msg_send($env, args)
        }
    }
}
pub use crate::msg;
// #[macro_export] is weird...

/// Variant of [msg] for super-calls.
///
/// Unlike the other variants, this macro can only be used within
/// [crate::objc::objc_classes], because it relies on that macro defining a
/// constant containing the name of the current class.
///
/// ```ignore
/// msg_super![env; this init]
/// ```
///
/// desugars to something like this, if the current class is `SomeClass`:
///
/// ```ignore
/// {
///     let super_arg_ptr = push_to_stack(env, objc_super {
///         receiver: this,
///         class: env.objc.get_known_class("SomeClass", &mut env.mem),
///     });
///     let sel = env.objc.lookup_selector("init").unwrap();
///     let res = msg_send_super2(env, (super_arg_ptr, sel));
///     pop_from_stack::<objc_super>(env);
///     res
/// }
/// ```
#[macro_export]
macro_rules! msg_super {
    [$env:expr; $receiver:tt $name:ident $(: $arg1:tt $($($namen:ident)?: $argn:tt)*)?] => {
        {
            let class = $env.objc.get_known_class(
                _OBJC_CURRENT_CLASS,
                &mut $env.mem
            );
            let sel = $crate::objc::selector!($($arg1;)? $name $($(, $($namen)?)*)?);
            let sel = $env.objc.lookup_selector(sel)
                .expect("Unknown selector");
            let sp = &mut $env.cpu.regs_mut()[$crate::cpu::Cpu::SP];
            let old_sp = *sp;
            *sp -= $crate::mem::guest_size_of::<$crate::objc::objc_super>();
            let super_ptr = $crate::mem::Ptr::from_bits(*sp);
            $env.mem.write(super_ptr, $crate::objc::objc_super {
                receiver: $receiver,
                class,
            });
            let args = (super_ptr.cast_const(), sel, $($arg1, $($argn),*)?);
            let res = $crate::objc::msg_send_super2($env, args);

            $env.cpu.regs_mut()[$crate::cpu::Cpu::SP] = old_sp;
            res
        }
    }
}
pub use crate::msg_super;
// #[macro_export] is weird...

/// Variant of [msg] for sending a message to a named class.
/// Useful for calling class methods, especially `new`.
///
/// ```ignore
/// msg_class![env; SomeClass alloc]
/// ```
///
/// desugars to:
///
/// ```ignore
/// msg![env; (env.objc.get_known_class("SomeClass", &mut env.mem)) alloc]
/// ```
#[macro_export]
macro_rules! msg_class {
    [$env:expr; $receiver_class:ident $name:ident $(: $arg1:tt $($($namen:ident)?: $argn:tt)*)?] => {
        {
            let class = $env.objc.get_known_class(
                stringify!($receiver_class),
                &mut $env.mem
            );
            $crate::objc::msg![$env; class $name $(: $arg1 $($($namen)?: $argn)*)?]
        }
    }
}
pub use crate::msg_class;
// #[macro_export] is weird...

/// Shorthand for `let _: id = msg![env; object retain];`
pub fn retain(env: &mut Environment, object: id) -> id {
    if object == nil {
        // fast path
        return nil;
    }
    msg![env; object retain]
}

/// Shorthand for `() = msg![env; object release];`
pub fn release(env: &mut Environment, object: id) {
    if object == nil {
        // fast path
        return;
    }
    msg![env; object release]
}

/// Shorthand for `let _: id = msg![env; object autorelease];`
pub fn autorelease(env: &mut Environment, object: id) -> id {
    if object == nil {
        // fast path
        return nil;
    }
    msg![env; object autorelease]
}
