/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//! The Core Motion framework.
//!
//! Per Apple's CoreMotion Framework Reference (iOS 4.0+, available since 2.0
//! as UIAccelerometer):
//!
//! - CMMotionManager: The gateway object for accelerometer, gyroscope, and
//!   device-motion services.
//! - CMAccelerometerData: Contains a single accelerometer reading
//!   (CMAcceleration with x, y, z in G-force units).
//! - CMGyroData: Contains a single gyroscope reading (CMRotationRate with
//!   x, y, z in radians/second).
//! - CMDeviceMotion: Contains processed device-motion data combining
//!   accelerometer + gyroscope: attitude, rotationRate, gravity,
//!   userAcceleration.
//! - CMAcceleration: struct { x: f64, y: f64, z: f64 }
//! - CMRotationRate: struct { x: f64, y: f64, z: f64 }
//!
//! This implementation integrates with the SDL sensor subsystem (via the
//! window's accelerometer reading) to provide real accelerometer data when
//! available, and falls back to simulated gravity (0, 0, -1) otherwise.

use crate::dyld::HostDylib;
use crate::objc::{
    autorelease, id, msg_class, nil, objc_classes, ClassExports, HostObject, NSZonePtr,
};
use crate::Environment;
use std::time::Instant;

pub const DYLIB: HostDylib = HostDylib {
    path: "/System/Library/Frameworks/CoreMotion.framework/CoreMotion",
    aliases: &[],
    class_exports: &[CLASSES],
    constant_exports: &[],
    function_exports: &[],
};

// =============================================================================
// Host object types
// =============================================================================

/// Per Apple docs: CMAcceleration is a structure with x, y, z fields
/// representing acceleration in G-force units along each axis.
/// iPhone coordinate system:
///   x: lateral (positive = right)
///   y: longitudinal (positive = up toward top of device)
///   z: perpendicular to screen (positive = toward user)
/// When device is flat on table face-up: x=0, y=0, z=-1 (gravity pulling down)
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct CMAcceleration {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

// MEGAHLE_CMACCELERATION_FULL_ABI_IMPLS
unsafe impl crate::mem::SafeRead for CMAcceleration {}

impl crate::abi::GuestArg for CMAcceleration {
    const REG_COUNT: usize = 6;

    fn from_regs(regs: &[u32]) -> Self {
        Self {
            x: <f64 as crate::abi::GuestArg>::from_regs(&regs[0..2]),
            y: <f64 as crate::abi::GuestArg>::from_regs(&regs[2..4]),
            z: <f64 as crate::abi::GuestArg>::from_regs(&regs[4..6]),
        }
    }

    fn to_regs(self, regs: &mut [u32]) {
        <f64 as crate::abi::GuestArg>::to_regs(self.x, &mut regs[0..2]);
        <f64 as crate::abi::GuestArg>::to_regs(self.y, &mut regs[2..4]);
        <f64 as crate::abi::GuestArg>::to_regs(self.z, &mut regs[4..6]);
    }
}

impl crate::abi::GuestRet for CMAcceleration {
    const SIZE_IN_MEM: Option<crate::mem::GuestUSize> =
        Some(std::mem::size_of::<Self>() as crate::mem::GuestUSize);

    fn from_regs(regs: &[u32]) -> Self {
        <Self as crate::abi::GuestArg>::from_regs(regs)
    }

    fn to_regs(self, regs: &mut [u32]) {
        <Self as crate::abi::GuestArg>::to_regs(self, regs)
    }

    fn to_mem(self, ptr: crate::mem::MutVoidPtr, mem: &mut crate::mem::Mem) {
        mem.write(ptr.cast::<Self>(), self);
    }
}

// MEGAHLE_CMACCELERATION_ABI_IMPLS

/// Per Apple docs: CMRotationRate in radians per second around each axis.
#[derive(Clone, Copy, Debug, Default)]
struct CMRotationRate {
    x: f64,
    y: f64,
    z: f64,
}

#[derive(Default)]
struct CMMotionManagerHostObject {
    accelerometer_update_interval: f64,
    gyro_update_interval: f64,
    device_motion_update_interval: f64,
    accelerometer_active: bool,
    gyro_active: bool,
    device_motion_active: bool,
    /// Cached last accelerometer reading
    last_acceleration: CMAcceleration,
    /// Timestamp of last accelerometer update
    last_accel_timestamp: f64,
    /// Reference time for computing timestamps. `None` only for the phantom
    /// fallback created via `Default::default()`; real motion managers
    /// allocated through `+alloc` always populate this with `Instant::now()`.
    start_time: Option<Instant>,
}
impl HostObject for CMMotionManagerHostObject {}

#[derive(Default)]
struct CMAccelerometerDataHostObject {
    acceleration: CMAcceleration,
    timestamp: f64,
}
impl HostObject for CMAccelerometerDataHostObject {}

#[derive(Default)]
struct CMGyroDataHostObject {
    rotation_rate: CMRotationRate,
    timestamp: f64,
}
impl HostObject for CMGyroDataHostObject {}

#[derive(Default)]
struct CMDeviceMotionHostObject {
    /// Gravity component of acceleration
    gravity: CMAcceleration,
    /// User-generated acceleration (total minus gravity)
    user_acceleration: CMAcceleration,
    /// Rotation rate
    rotation_rate: CMRotationRate,
    timestamp: f64,
}
impl HostObject for CMDeviceMotionHostObject {}

// =============================================================================
// Helper: read real accelerometer data from SDL sensor via window
// =============================================================================

/// Attempts to read the current accelerometer from the SDL sensor subsystem.
/// Returns (x, y, z) in G-force units matching iOS coordinate convention,
/// or None if no sensor is available.

// MEGAHLE_BTC_ACCEL_OVERRIDE_HELPER
fn megahle_btc_accel_override(env: &Environment) -> Option<CMAcceleration> {
    if env.bundle.bundle_identifier_opt() != Some("hu.BV.BTC-Olympic") {
        return None;
    }

    if std::env::var("MEGAHLE_BTC_DISABLE_ACCEL_OVERRIDE").is_ok() {
        return None;
    }

    let x: f64 = std::env::var("MEGAHLE_BTC_ACCEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
    let y: f64 = std::env::var("MEGAHLE_BTC_ACCEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(-1.0);
    let z: f64 = std::env::var("MEGAHLE_BTC_ACCEL_Z").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);

    let acc = CMAcceleration { x, y, z };
    log!("BTC ACCEL OVERRIDE ACTIVE -> {:?}", acc);
    Some(acc)
}

fn read_sdl_accelerometer(env: &Environment) -> Option<CMAcceleration> {
    // MEGAHLE_BTC_ACCEL_OVERRIDE_IN_READ_SDL_HELPER
    if env.bundle.bundle_identifier_opt() == Some("hu.BV.BTC-Olympic")
        && std::env::var("MEGAHLE_BTC_DISABLE_ACCEL_OVERRIDE").is_err()
    {
        // Desktop fallback for Break the Cookie Sports.
        // x/y are in-plane gravity. z=-1 was making the cookie float like space physics.
        let x: f64 = std::env::var("MEGAHLE_BTC_ACCEL_X").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
        let y: f64 = std::env::var("MEGAHLE_BTC_ACCEL_Y").ok().and_then(|v| v.parse().ok()).unwrap_or(-1.0);
        let z: f64 = std::env::var("MEGAHLE_BTC_ACCEL_Z").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);

        return Some(CMAcceleration { x, y, z });
    }

    // `Window::get_acceleration` already returns the real or simulated
    // accelerometer reading in iOS G-force units (it converts SDL's m/s^2 and
    // flips the sign internally), so we just forward those values.
    let window = env.window.as_ref()?;
    let (x, y, z) = window.get_acceleration(&env.options);
    Some(CMAcceleration {
        x: x as f64,
        y: y as f64,
        z: z as f64,
    })
}

const CLASSES: ClassExports = objc_classes! {

(env, this, _cmd);

// =============================================================================
// CMAccelerometerData
// Per Apple: Encapsulates a single accelerometer sample.
// Properties:
//   - acceleration (CMAcceleration): the measured acceleration
//   - timestamp (NSTimeInterval): time since boot when sample was taken
// =============================================================================

@implementation CMAccelerometerData: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(CMAccelerometerDataHostObject {
        acceleration: megahle_btc_accel_override(env).unwrap_or(CMAcceleration { x: 0.0, y: 0.0, z: -1.0 }),
        timestamp: 0.0,
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

// Per Apple docs: CMAccelerometerData.acceleration returns CMAcceleration struct
// Since we can't return structs easily through the ObjC bridge, games typically
// access the x/y/z components individually or through KVC.

- (f64)timestamp {
    env.objc.borrow::<CMAccelerometerDataHostObject>(this).timestamp
}

// Games access acceleration.x, acceleration.y, acceleration.z via KVC or
// direct struct access. We provide accessor methods for the nested struct:
- (CMAcceleration)acceleration {
    let mut acc = env.objc.borrow::<CMAccelerometerDataHostObject>(this).acceleration;

    if let Some(forced) = megahle_btc_accel_override(env) {
        acc = forced;
    }

    log!("MegaHLE CoreMotion: CMAccelerometerData acceleration -> {:?}", acc);
    acc
}

- (f64)_accelerationX {
    env.objc.borrow::<CMAccelerometerDataHostObject>(this).acceleration.x
}
- (f64)_accelerationY {
    env.objc.borrow::<CMAccelerometerDataHostObject>(this).acceleration.y
}
- (f64)_accelerationZ {
    env.objc.borrow::<CMAccelerometerDataHostObject>(this).acceleration.z
}

- (id)description {
    let host = env.objc.borrow::<CMAccelerometerDataHostObject>(this);
    let s = format!(
        "<CMAccelerometerData: timestamp={:.4} x={:.4} y={:.4} z={:.4}>",
        host.timestamp, host.acceleration.x, host.acceleration.y, host.acceleration.z
    );
    let cstr = env.mem.alloc_and_write_cstr(s.as_bytes());
    msg_class![env; NSString stringWithUTF8String:cstr]
}

@end

// =============================================================================
// CMGyroData
// Per Apple: Encapsulates a single gyroscope sample.
// Properties:
//   - rotationRate (CMRotationRate): measured rotation rate in rad/s
//   - timestamp (NSTimeInterval)
// =============================================================================

@implementation CMGyroData: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(CMGyroDataHostObject {
        rotation_rate: CMRotationRate { x: 0.0, y: 0.0, z: 0.0 },
        timestamp: 0.0,
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

- (f64)timestamp {
    env.objc.borrow::<CMGyroDataHostObject>(this).timestamp
}

- (f64)_rotationRateX {
    env.objc.borrow::<CMGyroDataHostObject>(this).rotation_rate.x
}
- (f64)_rotationRateY {
    env.objc.borrow::<CMGyroDataHostObject>(this).rotation_rate.y
}
- (f64)_rotationRateZ {
    env.objc.borrow::<CMGyroDataHostObject>(this).rotation_rate.z
}

@end

// =============================================================================
// CMDeviceMotion
// Per Apple: Encapsulates processed device-motion data.
// Properties:
//   - attitude (CMAttitude)
//   - rotationRate (CMRotationRate)
//   - gravity (CMAcceleration): gravity vector in device reference frame
//   - userAcceleration (CMAcceleration): total acceleration minus gravity
//   - timestamp (NSTimeInterval)
// =============================================================================

@implementation CMDeviceMotion: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(CMDeviceMotionHostObject {
        gravity: megahle_btc_accel_override(env).unwrap_or(CMAcceleration { x: 0.0, y: 0.0, z: -1.0 }),
        user_acceleration: CMAcceleration { x: 0.0, y: 0.0, z: 0.0 },
        rotation_rate: CMRotationRate { x: 0.0, y: 0.0, z: 0.0 },
        timestamp: 0.0,
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

- (f64)timestamp {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).timestamp
}

// Gravity accessors
- (f64)_gravityX {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).gravity.x
}
- (f64)_gravityY {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).gravity.y
}
- (f64)_gravityZ {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).gravity.z
}

// User acceleration accessors
- (f64)_userAccelerationX {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).user_acceleration.x
}
- (f64)_userAccelerationY {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).user_acceleration.y
}
- (f64)_userAccelerationZ {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).user_acceleration.z
}

// Rotation rate accessors
- (f64)_rotationRateX {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).rotation_rate.x
}
- (f64)_rotationRateY {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).rotation_rate.y
}
- (f64)_rotationRateZ {
    env.objc.borrow::<CMDeviceMotionHostObject>(this).rotation_rate.z
}

@end

// =============================================================================
// CMMotionManager
// Per Apple: The gateway object for the device's accelerometer, gyroscope,
// and device-motion services. Your app creates an instance of this class and
// uses its properties and methods to:
//   - Determine which sensors are available (isAccelerometerAvailable, etc.)
//   - Set the update interval
//   - Start/stop updates
//   - Retrieve the most recent data (accelerometerData, gyroData, deviceMotion)
// =============================================================================

@implementation CMMotionManager: NSObject

+ (id)allocWithZone:(NSZonePtr)_zone {
    let host_object = Box::new(CMMotionManagerHostObject {
        accelerometer_update_interval: 1.0 / 60.0, // 60Hz default per Apple docs
        gyro_update_interval: 1.0 / 60.0,
        device_motion_update_interval: 1.0 / 60.0,
        accelerometer_active: false,
        gyro_active: false,
        device_motion_active: false,
        last_acceleration: megahle_btc_accel_override(env).unwrap_or(CMAcceleration { x: 0.0, y: 0.0, z: -1.0 }),
        last_accel_timestamp: 0.0,
        start_time: Some(Instant::now()),
    });
    env.objc.alloc_object(this, host_object, &mut env.mem)
}

// =========================================================================
// Availability checks
// Per Apple: These indicate whether the hardware sensor is available.
// On the emulator: accelerometer can come from SDL; gyro/magnetometer cannot.
// =========================================================================

- (bool)isAccelerometerAvailable {
    // Accelerometer is available if we have an SDL sensor or if user has a
    // mouse (virtual accelerometer via right-click).
    true
}

- (bool)isGyroAvailable {
    // No gyroscope emulation available on desktop hosts.
    false
}

- (bool)isDeviceMotionAvailable {
    // Device motion requires both accelerometer + gyro for full fusion.
    // We can provide gravity-only device motion from accelerometer alone.
    true
}

- (bool)isMagnetometerAvailable {
    false
}

// =========================================================================
// Update intervals
// Per Apple: The interval, in seconds, for providing accelerometer updates.
// A value of 0 means updates come as fast as possible.
// =========================================================================

- (())setAccelerometerUpdateInterval:(f64)interval {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).accelerometer_update_interval =
        if interval <= 0.0 { 1.0 / 100.0 } else { interval };
}

- (f64)accelerometerUpdateInterval {
    env.objc.borrow::<CMMotionManagerHostObject>(this).accelerometer_update_interval
}

- (())setGyroUpdateInterval:(f64)interval {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).gyro_update_interval =
        if interval <= 0.0 { 1.0 / 100.0 } else { interval };
}

- (f64)gyroUpdateInterval {
    env.objc.borrow::<CMMotionManagerHostObject>(this).gyro_update_interval
}

- (())setDeviceMotionUpdateInterval:(f64)interval {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).device_motion_update_interval =
        if interval <= 0.0 { 1.0 / 100.0 } else { interval };
}

- (f64)deviceMotionUpdateInterval {
    env.objc.borrow::<CMMotionManagerHostObject>(this).device_motion_update_interval
}

// =========================================================================
// Start/Stop updates (pull mode — app reads accelerometerData on demand)
// =========================================================================

- (())startAccelerometerUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).accelerometer_active = true;
}

- (())stopAccelerometerUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).accelerometer_active = false;
}

- (())startGyroUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).gyro_active = true;
}

- (())stopGyroUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).gyro_active = false;
}

- (())startDeviceMotionUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).device_motion_active = true;
}

- (())stopDeviceMotionUpdates {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).device_motion_active = false;
}

// Push mode (handler-based) — we activate the sensor but do NOT call
// handlers since that would require implementing NSOperationQueue dispatch.
// Games that use pull-mode (polling accelerometerData) still work perfectly.
- (())startAccelerometerUpdatesToQueue:(id)_queue withHandler:(id)_handler {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).accelerometer_active = true;
}

- (())startGyroUpdatesToQueue:(id)_queue withHandler:(id)_handler {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).gyro_active = true;
}

- (())startDeviceMotionUpdatesToQueue:(id)_queue withHandler:(id)_handler {
    env.objc.borrow_mut::<CMMotionManagerHostObject>(this).device_motion_active = true;
}

// =========================================================================
// Active state queries
// =========================================================================

- (bool)isAccelerometerActive {
    env.objc.borrow::<CMMotionManagerHostObject>(this).accelerometer_active
}

- (bool)isGyroActive {
    env.objc.borrow::<CMMotionManagerHostObject>(this).gyro_active
}

- (bool)isDeviceMotionActive {
    env.objc.borrow::<CMMotionManagerHostObject>(this).device_motion_active
}

// `-[CMMotionManager isMagnetometerActive]` — per
// <https://developer.apple.com/documentation/coremotion/cmmotionmanager/1616080-magnetometeractive>.
// touchHLE never enables the magnetometer (we report `isMagnetometerAvailable`
// as `NO`), so this always returns `NO`. Apple's documentation requires
// the property be queryable even when the hardware is absent.
- (bool)isMagnetometerActive {
    false
}

// Companion symmetric APIs for the magnetometer-pull-mode API. Apple
// documents `startMagnetometerUpdates` / `stopMagnetometerUpdates` and
// the `magnetometerData` accessor in
// <https://developer.apple.com/documentation/coremotion/cmmotionmanager>.
// With no hardware backing we still acknowledge the calls so that apps
// guarding magnetometer use behind `isMagnetometerAvailable` continue to
// run without crashing if they call these unconditionally.
- (())startMagnetometerUpdates {
}
- (())stopMagnetometerUpdates {
}
- (())startMagnetometerUpdatesToQueue:(id)_queue withHandler:(id)_handler {
}
- (id)magnetometerData {
    nil
}
- (())setMagnetometerUpdateInterval:(f64)_interval {
}
- (f64)magnetometerUpdateInterval {
    0.0
}

// =========================================================================
// Data accessors (pull mode)
// Per Apple: Returns the latest sample of accelerometer/gyro/motion data,
// or nil if updates have not been started.
// =========================================================================

- (id)accelerometerData {
    let active = env.objc.borrow::<CMMotionManagerHostObject>(this).accelerometer_active;
    if !active {
        return nil;
    }

    // Read real accelerometer data from SDL sensor, or fall back to simulated
    let accel = megahle_btc_accel_override(env).or_else(|| read_sdl_accelerometer(env))
        .unwrap_or(megahle_btc_accel_override(env).unwrap_or(CMAcceleration { x: 0.0, y: 0.0, z: -1.0 }));

    let timestamp = env.objc.borrow::<CMMotionManagerHostObject>(this)
        .start_time.unwrap_or_else(std::time::Instant::now).elapsed().as_secs_f64();

    // Update cached value
    {
        let host = env.objc.borrow_mut::<CMMotionManagerHostObject>(this);
        host.last_acceleration = accel;
        host.last_accel_timestamp = timestamp;
    }

    // Create and return a fresh CMAccelerometerData object
    let data: id = msg_class![env; CMAccelerometerData new];
    {
        let data_host = env.objc.borrow_mut::<CMAccelerometerDataHostObject>(data);
        data_host.acceleration = accel;
        data_host.timestamp = timestamp;
    }
    autorelease(env, data)
}

- (id)gyroData {
    let active = env.objc.borrow::<CMMotionManagerHostObject>(this).gyro_active;
    if !active {
        return nil;
    }

    // No real gyroscope data available from desktop hosts.
    // Return zero rotation rate (device is stationary).
    let timestamp = env.objc.borrow::<CMMotionManagerHostObject>(this)
        .start_time.unwrap_or_else(std::time::Instant::now).elapsed().as_secs_f64();

    let data: id = msg_class![env; CMGyroData new];
    {
        let data_host = env.objc.borrow_mut::<CMGyroDataHostObject>(data);
        data_host.rotation_rate = CMRotationRate { x: 0.0, y: 0.0, z: 0.0 };
        data_host.timestamp = timestamp;
    }
    autorelease(env, data)
}

- (id)deviceMotion {
    let active = env.objc.borrow::<CMMotionManagerHostObject>(this).device_motion_active;
    if !active {
        return nil;
    }

    // Without a real gyroscope we cannot do sensor fusion. We approximate:
    // - gravity = raw accelerometer reading (accurate when device is still)
    // - userAcceleration = zero (can't separate without gyro)
    // - rotationRate = zero
    let accel = megahle_btc_accel_override(env).or_else(|| read_sdl_accelerometer(env))
        .unwrap_or(megahle_btc_accel_override(env).unwrap_or(CMAcceleration { x: 0.0, y: 0.0, z: -1.0 }));
    let timestamp = env.objc.borrow::<CMMotionManagerHostObject>(this)
        .start_time.unwrap_or_else(std::time::Instant::now).elapsed().as_secs_f64();

    let data: id = msg_class![env; CMDeviceMotion new];
    {
        let data_host = env.objc.borrow_mut::<CMDeviceMotionHostObject>(data);
        data_host.gravity = accel;
        data_host.user_acceleration = CMAcceleration { x: 0.0, y: 0.0, z: 0.0 };
        data_host.rotation_rate = CMRotationRate { x: 0.0, y: 0.0, z: 0.0 };
        data_host.timestamp = timestamp;
    }
    autorelease(env, data)
}

@end

};
