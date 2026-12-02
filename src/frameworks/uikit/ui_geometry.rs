//! `UIGeometry.h`
//!
//! See also [crate::frameworks::core_graphics::cg_geometry].

use crate::dyld::{export_c_func, ConstantExports, FunctionExports, HostConstant};
use crate::frameworks::core_graphics::{CGPoint, CGRect, CGSize};
use crate::frameworks::foundation::ns_string;
use crate::mem::{ConstVoidPtr, MutVoidPtr, Ptr};
use crate::objc::{autorelease, id, nil};
use crate::Environment;

/// Allocate a 16-byte block of zeros and return a pointer to it. This matches
/// the in-memory layout of `UIEdgeInsets { top, left, bottom, right }` where
/// each field is a 4-byte CGFloat. The block is leaked once at first lookup,
/// matching how Apple's UIKit exposes it.
fn ui_edge_insets_zero(env: &mut Environment) -> ConstVoidPtr {
    let ptr = env.mem.alloc(16);
    // Memory from `alloc` is uninitialized; explicitly zero it.
    for i in 0..16 {
        env.mem.write(ptr.cast::<u8>() + i, 0u8);
    }
    Ptr::from_bits(ptr.to_bits())
}

#[derive(Default)]
pub struct State {
    pub default_malloc_zone: Option<MutVoidPtr>,
}

// Apple's documentation says all of these return zeroes if the input is not
// well-formed.
//
// MEGAHLE_ROBUST_CGGEOMETRY_FROMSTRING
// Cocos2D plist atlases commonly use old Apple strings such as:
//   "{12, 34}"
//   "{{12, 34}, {56, 78}}"
// The derived FromStr path is too strict for some of these and silently turns
// sprite-frame rects into zeroes, which makes sprites draw as invisible quads.
fn cg_numbers_from_string(text: &str) -> Vec<f32> {
    let mut nums = Vec::new();
    let mut cur = String::new();

    let mut flush = |cur: &mut String, nums: &mut Vec<f32>| {
        if cur.is_empty() || cur == "-" || cur == "+" || cur == "." || cur == "-." || cur == "+." {
            cur.clear();
            return;
        }
        if let Ok(v) = cur.parse::<f32>() {
            nums.push(v);
        }
        cur.clear();
    };

    for ch in text.chars() {
        if ch.is_ascii_digit() || matches!(ch, '-' | '+' | '.' | 'e' | 'E') {
            cur.push(ch);
        } else {
            flush(&mut cur, &mut nums);
        }
    }
    flush(&mut cur, &mut nums);

    nums
}

pub fn CGPointFromString(env: &mut Environment, string: id) -> CGPoint {
    if string == nil {
        return CGPoint::default();
    }

    let text = ns_string::to_rust_string(env, string).to_string();
    let nums = cg_numbers_from_string(&text);

    let out = if nums.len() >= 2 {
        CGPoint { x: nums[0], y: nums[1] }
    } else {
        text.parse().unwrap_or_default()
    };

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_GEOMETRY_TRACE").is_ok()
    {
        log!("BTC CGPointFromString {:?} nums={:?} -> {:?}", text, nums, out);
    }

    out
}

pub fn CGSizeFromString(env: &mut Environment, string: id) -> CGSize {
    if string == nil {
        return CGSize::default();
    }

    let text = ns_string::to_rust_string(env, string).to_string();
    let nums = cg_numbers_from_string(&text);

    let out = if nums.len() >= 2 {
        CGSize { width: nums[0], height: nums[1] }
    } else {
        text.parse().unwrap_or_default()
    };

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_GEOMETRY_TRACE").is_ok()
    {
        log!("BTC CGSizeFromString {:?} nums={:?} -> {:?}", text, nums, out);
    }

    out
}

pub fn CGRectFromString(env: &mut Environment, string: id) -> CGRect {
    if string == nil {
        return CGRect::default();
    }

    let text = ns_string::to_rust_string(env, string).to_string();
    let nums = cg_numbers_from_string(&text);

    let out = if nums.len() >= 4 {
        CGRect {
            origin: CGPoint { x: nums[0], y: nums[1] },
            size: CGSize { width: nums[2], height: nums[3] },
        }
    } else {
        text.parse().unwrap_or_default()
    };

    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_GEOMETRY_TRACE").is_ok()
    {
        log!("BTC CGRectFromString {:?} nums={:?} -> {:?}", text, nums, out);
    }

    out
}

pub fn NSStringFromCGPoint(env: &mut Environment, point: CGPoint) -> id {
    let s = ns_string::from_rust_string(env, point.to_string());
    autorelease(env, s)
}
pub fn NSStringFromCGSize(env: &mut Environment, size: CGSize) -> id {
    let s = ns_string::from_rust_string(env, size.to_string());
    autorelease(env, s)
}
pub fn NSStringFromCGRect(env: &mut Environment, rect: CGRect) -> id {
    let s = ns_string::from_rust_string(env, rect.to_string());
    autorelease(env, s)
}

fn NSDefaultMallocZone(env: &mut Environment) -> MutVoidPtr {
    if let Some(ptr) = env.framework_state.uikit.ui_geometry.default_malloc_zone {
        return ptr;
    }
    let ptr = env.mem.alloc(4);
    env.framework_state.uikit.ui_geometry.default_malloc_zone = Some(ptr);
    log_dbg!("NSDefaultMallocZone: allocated dummy zone at {:?}", ptr);
    ptr
}

pub const FUNCTIONS: FunctionExports = &[
    export_c_func!(CGPointFromString(_)),
    export_c_func!(CGSizeFromString(_)),
    export_c_func!(CGRectFromString(_)),
    export_c_func!(NSStringFromCGPoint(_)),
    export_c_func!(NSStringFromCGSize(_)),
    export_c_func!(NSStringFromCGRect(_)),
    export_c_func!(NSDefaultMallocZone()),
];

pub const CONSTANTS: ConstantExports = &[(
    "_UIEdgeInsetsZero",
    HostConstant::Custom(ui_edge_insets_zero),
)];
