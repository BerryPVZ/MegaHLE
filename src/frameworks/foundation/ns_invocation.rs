/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//! `NSInvocation` and `NSMethodSignature`.

use crate::abi::{extend_stack_for_args, write_next_arg, GuestArg};
use crate::frameworks::core_graphics::{CGPoint, CGRect, CGSize};
use crate::cpu::Cpu;
use crate::frameworks::foundation::{NSInteger, NSUInteger};
use crate::libc::string::strdup;
use crate::mem::{ConstPtr, MutPtr, MutVoidPtr};
use crate::objc::{
    autorelease, id, msg, msg_class, nil, objc_classes, objc_msgSend, release, retain,
    ClassExports, HostObject, NSZonePtr, SEL,
};

// =========================================================================
// MARK: - NSMethodSignature Host Object
// =========================================================================

#[derive(Default)]
struct NSMethodSignatureHostObject {
    return_type: String,
    argument_types: Vec<String>,
    // Кэшированные указатели на строки в памяти гостя для возврата через методы
    return_type_ptr: Option<MutPtr<u8>>,
    argument_type_ptrs: Vec<Option<MutPtr<u8>>>,
}
impl HostObject for NSMethodSignatureHostObject {}

// =========================================================================
// MARK: - NSInvocation Host Object
// =========================================================================

#[derive(Default)]
struct NSInvocationHostObject {
    /// `NSMethodSignature *`
    sig: id,
    /// Строки типов аргументов, полученные из `sig` во время создания
    argument_types: Vec<String>,
    target: id,
    selector: Option<SEL>,
    /// Выделенный буфер для каждого аргумента. Option указывает, был ли
    //аргумент задан через `setArgument:atIndex:`
    arguments: Vec<Option<MutVoidPtr>>,
    arguments_retained: bool,
    /// Объекты, удержанные через `retainArguments`
    retained_objects: Vec<id>,
    /// Копии C-строк, созданные через `retainArguments`
    copied_strings: Vec<MutPtr<u8>>,
}
impl HostObject for NSInvocationHostObject {}

pub const CLASSES: ClassExports = objc_classes! {

(env, this, _cmd);

// =========================================================================
// MARK: - NSMethodSignature
// =========================================================================

@implementation NSMethodSignature: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(NSMethodSignatureHostObject {
        return_type: String::from("v"),
        argument_types: vec![String::from("@"), String::from(":")], // self, _cmd
        return_type_ptr: None,
        argument_type_ptrs: vec![None, None],
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

+ (id)signatureWithObjCTypes:(MutVoidPtr)_types {
    let sig: id = msg_class![env; NSMethodSignature alloc];
    let sig: id = msg![env; sig init];

    if !_types.is_null() {
        // ИСПРАВЛЕНИЕ E0308: Приводим Ptr<c_void> к Ptr<u8> через .cast()
        let types_str = env.mem.cstr_at_utf8(_types.cast_const().cast()).unwrap_or("");
        let mut parsed_types = Vec::new();
        let mut chars = types_str.chars().peekable();

        while let Some(&c) = chars.peek() {
            if c.is_ascii_digit() {
                chars.next(); // Игнорируем размеры и смещения
                continue;
            }

            let mut current_type = String::new();

            // Читаем модификаторы (const, in, inout, out, bycopy, byref,
            // oneway) и указатели
            while let Some(&m) = chars.peek() {
                if "rnNoORV^".contains(m) {
                    current_type.push(chars.next().unwrap());
                } else {
                    break;
                }
            }

            // Читаем основной тип (включая структуры, массивы и объединения)
            if let Some(c) = chars.next() {
                current_type.push(c);
                if c == '{' || c == '[' || c == '(' {
                    let (open, close) = match c {
                        '{' => ('{', '}'),
                        '[' => ('[', ']'),
                        '(' => ('(', ')'),
                        _ => unreachable!()
                    };
                    let mut depth = 1;
                    for sc in chars.by_ref() {
                        current_type.push(sc);
                        if sc == open { depth += 1; }
                        else if sc == close {
                            depth -= 1;
                            if depth == 0 { break; }
                        }
                    }
                } else if c == '"' {
                    // Обработка именованных полей в структурах
                    for sc in chars.by_ref() {
                        current_type.push(sc);
                        if sc == '"' { break; }
                    }
                }
            }

            if !current_type.is_empty() {
                parsed_types.push(current_type);
            }
        }

        if !parsed_types.is_empty() {
            let host = env.objc.borrow_mut::<NSMethodSignatureHostObject>(sig);
            host.return_type = parsed_types.remove(0);
            host.argument_type_ptrs = vec![None; parsed_types.len()];
            host.argument_types = parsed_types;
            host.return_type_ptr = None;
        }
    }

    autorelease(env, sig)
}

- (id)init {
    this
}

- (NSUInteger)numberOfArguments {
    env.objc.borrow::<NSMethodSignatureHostObject>(this).argument_types.len() as NSUInteger
}

- (())_touchHLE_setNumberOfArguments:(NSUInteger)count {
    let host = env.objc.borrow_mut::<NSMethodSignatureHostObject>(this);
    let count_usize = count as usize;
    host.argument_types.resize(count_usize, String::from("@"));
    host.argument_type_ptrs.resize(count_usize, None);
}

- (crate::mem::ConstPtr<std::ffi::c_char>)methodReturnType {
    let host = env.objc.borrow_mut::<NSMethodSignatureHostObject>(this);
    if host.return_type_ptr.is_none() {
        let bytes = host.return_type.as_bytes();
        let ptr: crate::mem::MutPtr<u8> = env.mem.alloc(bytes.len() as u32 + 1).cast();
        for (i, &b) in bytes.iter().enumerate() {
            // ИСПРАВЛЕНИЕ E0599: Используем оператор сложения (ptr + i) вместо
            // .offset()
            env.mem.write(ptr + (i as u32), b);
        }
        env.mem.write(ptr + (bytes.len() as u32), 0u8);
        host.return_type_ptr = Some(ptr);
    }
    host.return_type_ptr.unwrap().cast_const().cast()
}

- (crate::mem::ConstPtr<std::ffi::c_char>)getArgumentTypeAtIndex:(NSUInteger)_index {
    let host = env.objc.borrow_mut::<NSMethodSignatureHostObject>(this);
    let idx = _index as usize;

    if idx < host.argument_types.len() {
        if host.argument_type_ptrs[idx].is_none() {
            let bytes = host.argument_types[idx].as_bytes();
            let ptr: crate::mem::MutPtr<u8> = env.mem.alloc(bytes.len() as u32 + 1).cast();
            for (i, &b) in bytes.iter().enumerate() {
                // ИСПРАВЛЕНИЕ E0599: Используем ptr + i
                env.mem.write(ptr + (i as u32), b);
            }
            env.mem.write(ptr + (bytes.len() as u32), 0u8);
            host.argument_type_ptrs[idx] = Some(ptr);
        }
        host.argument_type_ptrs[idx].unwrap().cast_const().cast()
    } else {
        // Fallback на случай выхода за границы
        let ptr: crate::mem::MutPtr<u8> = env.mem.alloc(2).cast();
        // ИСПРАВЛЕНИЕ E0599: Используем ptr и ptr + 1
        env.mem.write(ptr, b'@');
        env.mem.write(ptr + 1u32, 0);
        ptr.cast_const().cast()
    }
}

- (NSUInteger)methodReturnLength {
    let ret_type_ptr: crate::mem::ConstPtr<std::ffi::c_char> = msg![env; this methodReturnType];
    if ret_type_ptr.is_null() {
        return 0;
    }

    let ret_type_str = env.mem.cstr_at_utf8(ret_type_ptr.cast()).unwrap_or("");
    let core_type = ret_type_str.trim_start_matches(|c| "rnNoORV".contains(c));

    match core_type.chars().next() {
        Some('v') => 0,
        Some('c') | Some('C') | Some('B') => 1,
        Some('s') | Some('S') => 2,
        Some('i') | Some('I') | Some('l') | Some('L') | Some('f') => 4,
        Some('q') | Some('Q') | Some('d') => 8,
        Some('@') | Some('#') | Some('*') | Some('^') | Some(':') | Some('?') => 4,
        Some('{') => {
            log!("Warning: methodReturnLength for struct {} not calculated", core_type);
            0
        }
        _ => {
            log!("Warning: methodReturnLength unknown type '{}', returning 4", core_type);
            4
        }
    }
}

- (())dealloc {
    {
        let host = env.objc.borrow::<NSMethodSignatureHostObject>(this);
        if let Some(ptr) = host.return_type_ptr {
            env.mem.free(ptr.cast());
        }
        for ptr in host.argument_type_ptrs.iter().flatten() {
            env.mem.free(ptr.cast());
        }
    }
    env.objc.dealloc_object(this, &mut env.mem)
}

@end

// =========================================================================
// MARK: - NSInvocation
// =========================================================================

@implementation NSInvocation: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(NSInvocationHostObject {
        sig: nil,
        argument_types: Vec::new(),
        target: nil,
        selector: None,
        arguments: Vec::new(),
        arguments_retained: false,
        retained_objects: Vec::new(),
        copied_strings: Vec::new(),
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

+ (id)invocationWithMethodSignature:(id)sig {
    retain(env, sig);
    let num_of_args: NSUInteger = msg![env; sig numberOfArguments];
    let mut argument_types: Vec<String> = Vec::with_capacity(num_of_args as usize);

    for i in 0..num_of_args {
        let type_ptr: ConstPtr<u8> = msg![env; sig getArgumentTypeAtIndex:i];
        argument_types.push(env.mem.cstr_at_utf8(type_ptr).unwrap().to_string());
    }

    let host_object = Box::new(NSInvocationHostObject {
        sig,
        argument_types,
        target: nil,
        selector: None,
        arguments: vec![None; num_of_args as usize],
        arguments_retained: false,
        retained_objects: Vec::new(),
        copied_strings: Vec::new(),
    });
    let res = env.objc.alloc_object(this, host_object, &mut env.mem);
    autorelease(env, res)
}

- (id)init {
    this
}

- (id)methodSignature {
    env.objc.borrow::<NSInvocationHostObject>(this).sig
}

- (id)target {
    env.objc.borrow::<NSInvocationHostObject>(this).target
}

- (())setTarget:(id)target {
    let old_target = env.objc.borrow::<NSInvocationHostObject>(this).target;
    let arguments_retained = env.objc.borrow::<NSInvocationHostObject>(this).arguments_retained;
    env.objc.borrow_mut::<NSInvocationHostObject>(this).target = target;
    if arguments_retained {
        retain(env, target);
        release(env, old_target);
    }
}

- (SEL)selector {
    env.objc.borrow::<NSInvocationHostObject>(this).selector.expect("NSInvocation selector not set")
}

- (())setSelector:(SEL)selector {
    assert!(env.objc.borrow_mut::<NSInvocationHostObject>(this).selector.is_none());
    env.objc.borrow_mut::<NSInvocationHostObject>(this).selector = Some(selector);
}

- (bool)argumentsRetained {
    env.objc.borrow::<NSInvocationHostObject>(this).arguments_retained
}

- (())retainArguments {
    assert!(!env.objc.borrow::<NSInvocationHostObject>(this).arguments_retained);

    let target = env.objc.borrow::<NSInvocationHostObject>(this).target;
    retain(env, target);

    let mut retained_objects: Vec<id> = Vec::new();
    let mut copied_strings: Vec<MutPtr<u8>> = Vec::new();

    let num_of_args = env.objc.borrow::<NSInvocationHostObject>(this).argument_types.len();
    for i in 2..num_of_args {
        let host = env.objc.borrow::<NSInvocationHostObject>(this);
        let Some(arg_loc) = host.arguments[i] else { continue };
        match host.argument_types[i].as_str() {
            "@" => {
                let obj: id = env.mem.read(arg_loc.cast().cast_const());
                retain(env, obj);
                retained_objects.push(obj);
            }
            "*" => {
                let str: MutPtr<u8> = env.mem.read(arg_loc.cast().cast_const());
                let str_copy = strdup(env, str.cast_const());
                env.mem.write(arg_loc.cast(), str_copy);
                copied_strings.push(str_copy);
            }
            _ => {}
        }
    }

    let host = env.objc.borrow_mut::<NSInvocationHostObject>(this);
    host.retained_objects = retained_objects;
    host.copied_strings = copied_strings;
    host.arguments_retained = true;
}

- (())getArgument:(MutVoidPtr)buffer atIndex:(NSInteger)index {
    let host = env.objc.borrow::<NSInvocationHostObject>(this);
    if let Some(arg_loc) = host.arguments.get(index as usize).and_then(|&a| a) {
        let arg_type = host.argument_types.get(index as usize).map(|s| s.as_str()).unwrap_or("");
        match arg_type {
            "f" => {
                let val: f32 = env.mem.read(arg_loc.cast().cast_const());
                env.mem.write(buffer.cast(), val);
            }
            "@" => {
                let val: id = env.mem.read(arg_loc.cast().cast_const());
                env.mem.write(buffer.cast(), val);
            }
            "*" => {
                let val: MutPtr<u8> = env.mem.read(arg_loc.cast().cast_const());
                env.mem.write(buffer.cast(), val);
            }
            _ if arg_type.starts_with('^') => {
                let val: MutVoidPtr = env.mem.read(arg_loc.cast().cast_const());
                env.mem.write(buffer.cast(), val);
            }
            _ => {
                let val: u32 = env.mem.read(arg_loc.cast().cast_const());
                env.mem.write(buffer.cast(), val);
            }
        }
    }
}

- (())setArgument:(MutVoidPtr)arg_loc atIndex:(NSInteger)idx {
    let arguments_retained =
        env.objc.borrow::<NSInvocationHostObject>(this).arguments_retained;
    let args_len =
        env.objc.borrow::<NSInvocationHostObject>(this).arguments.len();

    assert!(1 < idx && (idx as usize) < args_len);

    let prev_arg =
        env.objc.borrow::<NSInvocationHostObject>(this).arguments[idx as usize];
    let arg_type =
        env.objc.borrow::<NSInvocationHostObject>(this)
            .argument_types[idx as usize].clone();

    // BTC_FORCE_WINDOWFRAME_EARLY
    // Do this before NSInvocation copies the arg, otherwise the tiny Kobold2D WindowFrame wins.
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_FORCE_STARTUP_FRAME").is_ok() {
        let sel_name = env.objc
            .borrow::<NSInvocationHostObject>(this)
            .selector
            .map(|sel| sel.as_str(&env.mem).to_string())
            .unwrap_or_default();

        if sel_name == "setWindowFrame:" && arg_type.starts_with("{CGRect=") {
            let rect_ptr: MutPtr<CGRect> = arg_loc.cast();
            let mut rect = env.mem.read(rect_ptr);
            rect.origin.x = 0.0;
            rect.origin.y = 0.0;
            rect.size.width = std::env::var("MEGAHLE_BTC_FRAME_W").ok().and_then(|v| v.parse().ok()).unwrap_or(1024.0);
            rect.size.height = std::env::var("MEGAHLE_BTC_FRAME_H").ok().and_then(|v| v.parse().ok()).unwrap_or(768.0);
            env.mem.write(rect_ptr, rect);
            log!("BTC FORCE WINDOWFRAME EARLY: setWindowFrame -> [env-gated] {:?}", rect);
        }

        if sel_name == "setAutoScale:"
            && std::env::var("MEGAHLE_BTC_FORCE_AUTOSCALE").is_ok()
            && (arg_type == "c" || arg_type == "C" || arg_type == "B")
        {
            let bool_ptr: MutPtr<u8> = arg_loc.cast();
            env.mem.write(bool_ptr, 1u8);
            log!("BTC FORCE AUTOSCALE EARLY: setAutoScale -> YES [explicit env]");
        }
    }

    // BTC_NSINVOCATION_DEBUG
    {
        let host = env.objc.borrow::<NSInvocationHostObject>(this);
        let selector_name = host.selector
            .map(|sel| sel.as_str(&env.mem).to_string())
            .unwrap_or_else(|| "<none>".to_string());
        log!(
            "BTC NSInvocation setArgument invocation={:?} idx={} type={:?} selector={} raw={:?} target={:?}",
            this,
            idx,
            arg_type,
            selector_name,
            host.selector,
            host.target
        );

        // MEGAHLE_BTC_FORCE_WINDOWFRAME_ARG
        // BTC's config uses RectMake(1024-640, 768-480, 640, 480), which
        // pushes the 640x480 game scene into an offset shell. Patch the real
        // NSInvocation argument before it is copied into the invocation.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_FORCE_WINDOWFRAME_ARG").is_ok()
            && selector_name == "setWindowFrame:"
            && idx == 2
        {
            let rect = crate::frameworks::core_graphics::CGRect {
                origin: crate::frameworks::core_graphics::CGPoint { x: 0.0, y: 0.0 },
                size: crate::frameworks::core_graphics::CGSize { width: 640.0, height: 480.0 },
            };
            env.mem.write(arg_loc.cast(), rect);
            log!("BTC FORCE WINDOWFRAME ARG: setWindowFrame -> {:?}", rect);
        }

        // MEGAHLE_BTC_FORCE_LANDSCAPE_CONFIG_ARGS
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && std::env::var("MEGAHLE_BTC_FORCE_LANDSCAPE_CONFIG_ARGS").is_ok()
            && idx == 2
        {
            if selector_name == "setDeviceOrientation:" {
                let v: i32 = 3; // DeviceOrientation.LandscapeLeft
                env.mem.write(arg_loc.cast(), v);
                log!("BTC FORCE ORIENT ARG: setDeviceOrientation -> {}", v);
            }
            if selector_name == "setAutorotationType:" {
                let v: i32 = 1; // Autorotation.CCDirector
                env.mem.write(arg_loc.cast(), v);
                log!("BTC FORCE ORIENT ARG: setAutorotationType -> {}", v);
            }
            if selector_name == "setShouldAutorotateToLandscapeOrientations:" {
                let v: i8 = 1;
                env.mem.write(arg_loc.cast(), v);
                log!("BTC FORCE ORIENT ARG: landscape autorotate -> {}", v);
            }
            if selector_name == "setShouldAutorotateToPortraitOrientations:" {
                let v: i8 = 0;
                env.mem.write(arg_loc.cast(), v);
                log!("BTC FORCE ORIENT ARG: portrait autorotate -> {}", v);
            }
        }

        // BTC_REMEMBER_SUBMENU_ACTION_SENDERS
        // Remember real CCMenuItem senders created by submenu loadMenu.
        // Our manual touch hitboxes must pass these senders, not the submenu object itself.
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && idx == 2
            && arg_type == "@"
            && (
                selector_name == "firearmsButtonTapped:"
                || selector_name == "beatersButtonTapped:"
                || selector_name == "explosivesButtonTapped:"
                || selector_name == "liquidsButtonTapped:"
                || selector_name == "coldweaponsButtonTapped:"
                || selector_name == "vehicleButtonTapped:"
                || selector_name == "dinamiteButtonTapped:"
                || selector_name == "grenadeButtonTapped:"
                || selector_name == "rocketButtonTapped:"
                || selector_name == "maceButtonTapped:"
                || selector_name == "carButtonTapped:"
                || selector_name == "boxButtonTapped:"
                || selector_name == "theatreButtonTapped:"
                || selector_name == "streetButtonTapped:"
                || selector_name == "spaceButtonTapped:"
                || selector_name == "laboratoryButtonTapped:"
                || selector_name == "arenaButtonTapped:"
                || selector_name == "ringButtonTapped:"
                || selector_name == "runningtrackButtonTapped:"
                || selector_name == "c4ButtonTapped:"
                || selector_name == "baseballButtonTapped:"
                || selector_name == "oscarButtonTapped:"
                || selector_name == "uziButtonTapped:"
                || selector_name == "shotgunButtonTapped:"
                || selector_name == "rifleButtonTapped:"
                || selector_name == "coltButtonTapped:"
                || selector_name == "magnumButtonTapped:"
                || selector_name == "golfButtonTapped:"
                || selector_name == "guitarButtonTapped:"
                || selector_name == "injectionButtonTapped:"
                || selector_name == "smogButtonTapped:"
                || selector_name == "explosionButtonTapped:"
                || selector_name == "fireButtonTapped:"
                || selector_name == "freezeButtonTapped:"
                || selector_name == "burningButtonTapped:"
                || selector_name == "waterButtonTapped:"
                || selector_name == "dorkyButtonTapped:"
                || selector_name == "shurikenButtonTapped:"
                || selector_name == "rocket2ButtonTapped:"
                || selector_name == "knifeButtonTapped:"
                || selector_name == "truckButtonTapped:"
                || selector_name == "bardButtonTapped:"
            )
        {
            let sender: id = env.mem.read(arg_loc.cast().cast_const());
            let safe_selector_key = selector_name.replace(":", "_");
            std::env::set_var(
                format!("MEGAHLE_BTC_SUBMENU_ACTION_SENDER_{}", safe_selector_key),
                format!("{:08x}", sender.to_bits()),
            );
            std::env::set_var(
                format!("MEGAHLE_BTC_SUBMENU_ACTION_TARGET_{}", safe_selector_key),
                format!("{:08x}", host.target.to_bits()),
            );
            log!(
                "BTC SUBMENU ACTION SENDER: remembered {} target=0x{:08x} sender=0x{:08x}",
                selector_name,
                host.target.to_bits(),
                sender.to_bits()
            );
        }

        // BTC_REMEMBER_MENU_ACTION_TARGET_V2
        if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
            && (
                selector_name == "menuButtonTapped:"
                || selector_name == "materialsButtonTapped:"
                || selector_name == "etcButtonTapped:"
                || selector_name == "photoButtonTapped:"
                || selector_name == "backgroundButtonTapped:"
            )
        {
            std::env::set_var("MEGAHLE_BTC_ACTION_TARGET", format!("{:08x}", host.target.to_bits()));

            let action_key = match selector_name.as_str() {
                "menuButtonTapped:" => Some("MENU"),
                "materialsButtonTapped:" => Some("MATERIALS"),
                "etcButtonTapped:" => Some("ETC"),
                "photoButtonTapped:" => Some("PHOTO"),
                "backgroundButtonTapped:" => Some("BACKGROUND"),
                _ => None,
            };

            if let Some(action_key) = action_key {
                std::env::set_var(
                    format!("MEGAHLE_BTC_ACTION_TARGET_{}", action_key),
                    format!("{:08x}", host.target.to_bits()),
                );
                std::env::set_var(
                    format!("MEGAHLE_BTC_ACTION_SELECTOR_{}", action_key),
                    selector_name.clone(),
                );

                if idx == 2 && arg_type == "@" {
                    let sender: id = env.mem.read(arg_loc.cast().cast_const());
                    std::env::set_var(
                        format!("MEGAHLE_BTC_ACTION_SENDER_{}", action_key),
                        format!("{:08x}", sender.to_bits()),
                    );
                    log!(
                        "BTC ACTION SENDER: remembered {} target=0x{:08x} sender=0x{:08x}",
                        selector_name,
                        host.target.to_bits(),
                        sender.to_bits()
                    );
                }
            }
            log!(
                "BTC ACTION TARGET: remembered {} target=0x{:08x}",
                selector_name,
                host.target.to_bits()
            );
        }


    }


    if arguments_retained {
        if let Some(prev_buf) = prev_arg {
            match arg_type.as_str() {
                "@" => {
                    let old_obj: id = env.mem.read(prev_buf.cast().cast_const());
                    {
                        let host = env.objc.borrow_mut::<NSInvocationHostObject>(this);
                        let mut found = host.retained_objects.len();
                        for ri in 0..host.retained_objects.len() {
                            if host.retained_objects[ri] == old_obj {
                                found = ri;
                                break;
                            }
                        }
                        if found < host.retained_objects.len() {
                            host.retained_objects.swap_remove(found);
                        }
                    }
                    release(env, old_obj);
                }
                "*" => {
                    let old_str: MutPtr<u8> = env.mem.read(prev_buf.cast().cast_const());
                    {
                        let host = env.objc.borrow_mut::<NSInvocationHostObject>(this);
                        let mut found = host.copied_strings.len();
                        for si in 0..host.copied_strings.len() {
                            if host.copied_strings[si] == old_str {
                                found = si;
                                break;
                            }
                        }
                        if found < host.copied_strings.len() {
                            host.copied_strings.swap_remove(found);
                        }
                    }
                    env.mem.free(old_str.cast());
                }
                _ => {}
            }
        }
    }

    if let Some(prev_buf) = prev_arg {
        env.mem.free(prev_buf.cast());
    }

    // BTC_NSINVOCATION_STRUCT_ARGS
    let new: MutVoidPtr = match arg_type.as_str() {
        "@" => {
            let arg_loc: MutPtr<id> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            if arguments_retained {
                retain(env, arg);
                env.objc
                    .borrow_mut::<NSInvocationHostObject>(this)
                    .retained_objects
                    .push(arg);
            }
            env.mem.alloc_and_write(arg).cast()
        }
        "c" | "C" | "B" => {
            let arg_loc: MutPtr<u8> = arg_loc.cast();
            let mut arg = env.mem.read(arg_loc);

            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") {
                let sel_name = env.objc
                    .borrow::<NSInvocationHostObject>(this)
                    .selector
                    .map(|sel| sel.as_str(&env.mem).to_string())
                    .unwrap_or_default();

                if sel_name == "setAutoScale:" && std::env::var("MEGAHLE_BTC_FORCE_AUTOSCALE").is_ok() {
                    arg = 1;
                    log!("BTC FORCE AUTOSCALE: setAutoScale -> YES [explicit env]");
                }
            }

            env.mem.alloc_and_write(arg).cast()
        }
        "s" | "S" => {
            let arg_loc: MutPtr<u16> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
        "i" | "I" | "l" | "L" => {
            let arg_loc: MutPtr<u32> = arg_loc.cast();
            let mut arg = env.mem.read(arg_loc);

            // BTC_ORIENTATION_CONFIG_OVERRIDE
            // Break the Cookie Sports reaches the menu but Cocos/Kobold draws it
            // rotated. Let us test orientation/autrotation config values without
            // rebuilding every time.
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
                && std::env::var("MEGAHLE_BTC_OLD_ORIENT_HACK").is_ok()
                && std::env::var("MEGAHLE_BTC_FORCE_WINDOWFRAME").is_ok()
            {
                let sel_name = env.objc
                    .borrow::<NSInvocationHostObject>(this)
                    .selector
                    .map(|sel| sel.as_str(&env.mem).to_string())
                    .unwrap_or_default();

                if sel_name == "setDeviceOrientation:" {
                    let old_arg = arg;
                    arg = 1;
                    log!("BTC ORIENT CONFIG: {} {} -> {}", sel_name, old_arg, arg);
                }

                if sel_name == "setAutorotationType:" {
                    let old_arg = arg;
                    arg = 0;
                    log!("BTC ORIENT CONFIG: {} {} -> {}", sel_name, old_arg, arg);
                }
            }

            env.mem.alloc_and_write(arg).cast()
        }
        "f" => {
            let arg_loc: MutPtr<f32> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
        t if t.starts_with("{CGPoint=") => {
            let arg_loc: MutPtr<CGPoint> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
        t if t.starts_with("{CGSize=") => {
            let arg_loc: MutPtr<CGSize> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
        t if t.starts_with("{CGRect=") => {
            let arg_loc: MutPtr<CGRect> = arg_loc.cast();
            let mut arg = env.mem.read(arg_loc);

            // BTC_FORCE_WINDOWFRAME_1024x768
            if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic") 
            && std::env::var("MEGAHLE_BTC_FORCE_WINDOWFRAME").is_ok()
        {
                let sel_name = env.objc
                    .borrow::<NSInvocationHostObject>(this)
                    .selector
                    .map(|sel| sel.as_str(&env.mem).to_string())
                    .unwrap_or_default();

                if sel_name == "setWindowFrame:" {
                    // BTC_PLACEMENT_TUNE
                    // Tune the BTC Cocos/Kobold view frame after fixing rotation.
                    let ox = std::env::var("MEGAHLE_BTC_FRAME_X")
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(0.0);
                    let oy = std::env::var("MEGAHLE_BTC_FRAME_Y")
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(0.0);
                    let w = std::env::var("MEGAHLE_BTC_FRAME_W")
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(640.0);
                    let h = std::env::var("MEGAHLE_BTC_FRAME_H")
                        .ok()
                        .and_then(|v| v.parse::<f32>().ok())
                        .unwrap_or(480.0);
                
                    arg.origin.x = ox;
                    arg.origin.y = oy;
                    arg.size.width = w;
                    arg.size.height = h;
                    log!("BTC FORCE WINDOWFRAME: setWindowFrame -> {:?}", arg);
                }
            }

            env.mem.alloc_and_write(arg).cast()
        }
        "*" => {
            let arg_loc: MutPtr<MutPtr<u8>> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            if arguments_retained {
                let str_copy = strdup(env, arg.cast_const());
                env.objc
                    .borrow_mut::<NSInvocationHostObject>(this)
                    .copied_strings
                    .push(str_copy);
                env.mem.alloc_and_write(str_copy).cast()
            } else {
                env.mem.alloc_and_write(arg).cast()
            }
        }
        t if t.starts_with('^') => {
            let arg_loc: MutPtr<MutVoidPtr> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
        _ => {
            let arg_loc: MutPtr<u32> = arg_loc.cast();
            let arg = env.mem.read(arg_loc);
            env.mem.alloc_and_write(arg).cast()
        }
    };

    env.objc
        .borrow_mut::<NSInvocationHostObject>(this)
        .arguments[idx as usize] = Some(new);
}

- (())invokeWithTarget:(id)target {
    () = msg![env; this setTarget:target];
    () = msg![env; this invoke];
}

- (())invoke {
    let selector_opt = env.objc.borrow::<NSInvocationHostObject>(this).selector;
    if selector_opt.is_none() {
        log!("Warning: NSInvocation invoked without a selector!");
        return;
    }

    let arguments: &Vec<Option<MutVoidPtr>> = env.objc.borrow::<NSInvocationHostObject>(this).arguments.as_ref();
    let set_count = arguments.iter().flatten().count();
    let all_count = arguments.len();

    if set_count + 2 != all_count && all_count >= 2 {
        // BTC_NSINVOCATION_DEBUG
        let missing: Vec<usize> = arguments
            .iter()
            .enumerate()
            .filter_map(|(i, arg)| {
                if i >= 2 && arg.is_none() {
                    Some(i)
                } else {
                    None
                }
            })
            .collect();

        let host = env.objc.borrow::<NSInvocationHostObject>(this);
        let selector_name = host.selector
            .map(|sel| sel.as_str(&env.mem).to_string())
            .unwrap_or_else(|| "<none>".to_string());
        log!(
            "Warning: NSInvocation invoked without all arguments set invocation={:?} selector={} raw={:?} target={:?} set_count={} all_count={} missing={:?} types={:?}",
            this,
            selector_name,
            host.selector,
            host.target,
            set_count,
            all_count,
            missing,
            &host.argument_types
        );
    }

    let sig = env.objc.borrow::<NSInvocationHostObject>(this).sig;

    if sig != nil {
        let ret_type: ConstPtr<u8> = msg![env; sig methodReturnType];
        if !ret_type.is_null() {
            let ret_char = env.mem.read(ret_type);
            if ret_char != b'v' {
                log!("Warning: NSInvocation return type is '{}', expected 'v'. Invoking anyway.", ret_char as char);
            }
        }
    }

    let mut reg_count = 0;
    let argument_types: &Vec<String> = env.objc.borrow::<NSInvocationHostObject>(this).argument_types.as_ref();

    if argument_types.is_empty() {
        reg_count = 2;
    } else {
        for arg_type in argument_types.iter() {
            reg_count += match arg_type.as_str() {
                "@" => <id as GuestArg>::REG_COUNT,
                ":" => <SEL as GuestArg>::REG_COUNT,
                "f" => <f32 as GuestArg>::REG_COUNT,
                "c" | "C" | "B" => <u8 as GuestArg>::REG_COUNT,
                "s" | "S" => <u16 as GuestArg>::REG_COUNT,
                "i" | "I" | "l" | "L" => <u32 as GuestArg>::REG_COUNT,
                "*" => <MutPtr<u8> as GuestArg>::REG_COUNT,
                _ if arg_type.starts_with("{CGPoint=") => <CGPoint as GuestArg>::REG_COUNT,
                _ if arg_type.starts_with("{CGSize=") => <CGSize as GuestArg>::REG_COUNT,
                _ if arg_type.starts_with("{CGRect=") => <CGRect as GuestArg>::REG_COUNT,
                _ if arg_type.starts_with('^') => <MutVoidPtr as GuestArg>::REG_COUNT,
                "q" | "Q" | "d" => 2,
                _ => <u32 as GuestArg>::REG_COUNT
            }
        }
    }

    let regs = env.cpu.regs_mut();
    let old_sp = extend_stack_for_args(reg_count, regs);
    let arguments: &Vec<Option<MutVoidPtr>> = env.objc.borrow::<NSInvocationHostObject>(this).arguments.as_ref();

    let num_args = std::cmp::max(2, arguments.len());
    let mut reg_offset = 0;

    for i in 0..num_args {
        if i == 0 {
            let target = env.objc.borrow::<NSInvocationHostObject>(this).target;
            let regs = env.cpu.regs_mut();
            write_next_arg::<id>(&mut reg_offset, regs, &mut env.mem, target);
            continue;
        }
        if i == 1 {
            let selector = env.objc.borrow::<NSInvocationHostObject>(this).selector.unwrap();
            let regs = env.cpu.regs_mut();
            write_next_arg::<SEL>(&mut reg_offset, regs, &mut env.mem, selector);
            continue;
        }

        if let Some(arg_slot) = arguments.get(i).and_then(|a| *a) {
            let arg_type = argument_types[i].as_str();
            match arg_type {
                "@" => {
                    let arg: ConstPtr<id> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<id>(&mut reg_offset, regs, &mut env.mem, arg_val);
                },
                "f" => {
                    let arg: ConstPtr<f32> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<f32>(&mut reg_offset, regs, &mut env.mem, arg_val);
                },
                "c" | "C" | "B" => {
                    let arg: ConstPtr<u8> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<u8>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                "s" | "S" => {
                    let arg: ConstPtr<u16> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<u16>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                "i" | "I" | "l" | "L" => {
                    let arg: ConstPtr<u32> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<u32>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                t if t.starts_with("{CGPoint=") => {
                    let arg: ConstPtr<CGPoint> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<CGPoint>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                t if t.starts_with("{CGSize=") => {
                    let arg: ConstPtr<CGSize> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<CGSize>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                t if t.starts_with("{CGRect=") => {
                    let arg: ConstPtr<CGRect> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<CGRect>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                "*" => {
                    let arg: ConstPtr<MutPtr<u8>> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<MutPtr<u8>>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                _ if arg_type.starts_with('^') => {
                    let arg: ConstPtr<MutVoidPtr> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<MutVoidPtr>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
                _ => {
                    let arg: ConstPtr<u32> = arg_slot.cast().cast_const();
                    let arg_val = env.mem.read(arg);
                    let regs = env.cpu.regs_mut();
                    write_next_arg::<u32>(&mut reg_offset, regs, &mut env.mem, arg_val);
                }
            }
        }
    }

    let &NSInvocationHostObject { target, selector, .. } = env.objc.borrow::<NSInvocationHostObject>(this);
    objc_msgSend(env, target, selector.unwrap());

    let regs = env.cpu.regs_mut();
    regs[Cpu::SP] = old_sp;
}

- (())dealloc {
    let &NSInvocationHostObject { sig, target, arguments_retained, .. } = env.objc.borrow::<NSInvocationHostObject>(this);
    release(env, sig);

    if arguments_retained {
        release(env, target);
        let retained_objects = std::mem::take(
            &mut env.objc.borrow_mut::<NSInvocationHostObject>(this).retained_objects
        );
        for obj in retained_objects {
            release(env, obj);
        }
        let copied_strings = std::mem::take(
            &mut env.objc.borrow_mut::<NSInvocationHostObject>(this).copied_strings
        );
        for s in copied_strings {
            env.mem.free(s.cast());
        }
    } else {
        assert!(env.objc.borrow::<NSInvocationHostObject>(this).retained_objects.is_empty());
        assert!(env.objc.borrow::<NSInvocationHostObject>(this).copied_strings.is_empty());
    }

    for ptr in env.objc.borrow::<NSInvocationHostObject>(this).arguments.iter().flatten() {
        env.mem.free(ptr.cast());
    }
    env.objc.dealloc_object(this, &mut env.mem)
}

@end

};
