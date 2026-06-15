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

        let btc_recv_class = if receiver == nil {
            "<nil>".to_string()
        } else {
            let cls = ObjC::read_isa(receiver, &env.mem);
            env.objc.get_class_name(cls).to_string()
        };

        // BTC_FORCE_SUPPORTS_PVRTC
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
        log!(
            "BTC FORCE IPAD VIEW FRAME {} {} -> CGRect(0,0,1024,768)",
            btc_recv_class,
            btc_sel_name
        );

        // CGRect argument layout on ARM:
        // r0=self, r1=_cmd, r2=x, r3=y, then width/height continue on stack.
        // Do NOT write r4/r5: those are callee-saved guest registers, and clobbering
        // r4 with 1024.0f32 creates receiver 0x44800000 later.
        env.cpu.regs_mut()[2] = (0.0f32).to_bits();
        env.cpu.regs_mut()[3] = (0.0f32).to_bits();

        let sp = env.cpu.regs()[13];
        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(sp), 1024.0f32);
        env.mem.write(crate::mem::MutPtr::<f32>::from_bits(sp + 4), 768.0f32);
    }


    // MEGAHLE_BTC_FORCE_KKSTARTUP_NO_INTERNAL_ROTATE
    // BTC iPad fix attempt:
    // The host/screen needs to be landscape, but Kobold2D's DeviceOrientation.LandscapeLeft
    // then rotates the Cocos scene inside that landscape surface. Force startup config to
    // not do the internal CCDirector rotation.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_KKSTARTUP_NO_INTERNAL_ROTATE").is_ok()
        && btc_recv_class == "KKStartupConfig"
    {
        if btc_sel_name == "setDeviceOrientation:" {
            // DeviceOrientation.Portrait = 1. On an already-landscape host surface,
            // this prevents the extra Cocos landscape rotation.
            log!("BTC KKStartupConfig: force setDeviceOrientation: Portrait(1)");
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
            log!("BTC KKTOUCH LATCH: EAGLView touchesBegan -> down=true began_ticks=10");
        }

        if btc_recv_class == "EAGLView" && btc_sel_name == "touchesMoved:withEvent:" {
            BTC_TOUCH_DOWN.store(true, std::sync::atomic::Ordering::Relaxed);
            log!("BTC KKTOUCH LATCH: EAGLView touchesMoved -> down=true");
        }

        if btc_recv_class == "EAGLView"
            && (btc_sel_name == "touchesEnded:withEvent:" || btc_sel_name == "touchesCancelled:withEvent:")
        {
            BTC_TOUCH_DOWN.store(false, std::sync::atomic::Ordering::Relaxed);
            BTC_TOUCH_ENDED_TICKS.store(10, std::sync::atomic::Ordering::Relaxed);
            log!("BTC KKTOUCH LATCH: EAGLView {} -> down=false ended_ticks=10", btc_sel_name);
        }

        let btc_is_nil_or_kkinputtouch =
            env.cpu.regs()[0] == 0 || btc_recv_class == "KKInputTouch";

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

            let hit = if phase3_drag_override {
                down || began || ended
            } else {
                is_physic_node && match phase {
                    0 => false,
                    3 => down || ended,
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
        && std::env::var("MEGAHLE_BTC_FORCE_BINARY_STATE").is_ok()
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

        if btc_sel_name == "headSpriteName:::"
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

        if btc_sel_name == "getConstantGravity" {
            // Return b2Vec2/CGPoint-style two-float struct in r0/r1.
            // Box2D downward gravity is usually y negative.
            let gx: f32 = std::env::var("MEGAHLE_BTC_GRAVITY_X")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0.0);
            let gy: f32 = std::env::var("MEGAHLE_BTC_GRAVITY_Y")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(-10.0);

            log!("BTC BINARY STATE: getConstantGravity -> ({}, {})", gx, gy);
            env.cpu.regs_mut()[0] = gx.to_bits();
            env.cpu.regs_mut()[1] = gy.to_bits();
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
            // BTC Sports: any real title touch starts the game through GameManager.
            // MainScreen is only the visible title layer; it does not own setNewScene:.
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
                    let scene_num: i32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_START_SCENE")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(7);

                    std::env::remove_var("MEGAHLE_BTC_MAINSCREEN_START_PENDING");
                    std::env::set_var("MEGAHLE_BTC_MAINSCREEN_START_DONE", "1");

                    let saved_r0_r3 = [
                        env.cpu.regs()[0],
                        env.cpu.regs()[1],
                        env.cpu.regs()[2],
                        env.cpu.regs()[3],
                    ];

                    let scene_num: i32 = std::env::var("MEGAHLE_BTC_MAINSCREEN_START_SCENE")
                        .ok()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or(7);

                    let set_new_scene_sel =
                        env.objc.register_host_selector("setNewScene:".to_string(), &mut env.mem);

                    log!(
                        "BTC MAINSCREEN TOUCH START ACTIVE: calling REAL MainScreen {:?} setNewScene:{}",
                        receiver,
                        scene_num
                    );

                    let _: () = msg_send_no_type_checking(env, (receiver, set_new_scene_sel, scene_num));

                    env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);

                    log!("BTC MAINSCREEN TOUCH START ACTIVE: consumed update after GameManager setNewScene");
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
