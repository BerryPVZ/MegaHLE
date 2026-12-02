/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */
//! Utilities for presenting frames to the window using an abstract OpenGL ES
//! implementation.

use super::gles11_raw as gles11; // constants and types only
use super::GLES;
use crate::matrix::Matrix;
use std::time::{Duration, Instant};

pub struct FpsCounter {
    time: std::time::Instant,
    frames: u32,
}
impl FpsCounter {
    pub fn start() -> Self {
        FpsCounter {
            time: Instant::now(),
            frames: 0,
        }
    }

    pub fn count_frame(&mut self, label: std::fmt::Arguments<'_>) {
        self.frames += 1;
        let now = Instant::now();
        let duration = now - self.time;
        if duration >= Duration::from_secs(1) {
            self.time = now;
            echo!(
                "touchHLE: {} FPS: {:.2}",
                label,
                std::mem::take(&mut self.frames) as f32 / duration.as_secs_f32()
            );
        }
    }
}

/// Present the the latest frame (e.g. the app's splash screen or rendering
/// output), provided as a texture bound to `GL_TEXTURE_2D`, by drawing it on
/// the window. It may be rotated, scaled and/or letterboxed as necessary. The
/// virtual cursor is also drawn if it should be currently visible.
///
/// The provided context must be current.
pub unsafe fn present_frame(
    gles: &mut dyn GLES,
    mut viewport: (u32, u32, u32, u32),
    rotation_matrix: Matrix<2>,
    virtual_cursor_visible_at: Option<(f32, f32, bool)>,
) {
    // While this is a generic utility, it is closely tied to
    // crate::frameworks::opengles::eagl::present_renderbuffer, which handles
    // backing up and restoring OpenGL ES state that this function might touch,
    // so these need to be updated in tandem.

    // MEGAHLE_PRESENT_FRAME_TUNE
    // Final host blit tuning. This affects the actual quad presenter.
    if std::env::var("MEGAHLE_BTC_PRESENT_TUNE").ok().as_deref() == Some("1") {
        let (mut x, mut y, mut w, mut h) = viewport;

        if let Ok(v) = std::env::var("MEGAHLE_BTC_PRESENT_X") {
            if let Ok(n) = v.parse::<u32>() { x = n; }
        }
        if let Ok(v) = std::env::var("MEGAHLE_BTC_PRESENT_Y") {
            if let Ok(n) = v.parse::<u32>() { y = n; }
        }
        if let Ok(v) = std::env::var("MEGAHLE_BTC_PRESENT_W") {
            if let Ok(n) = v.parse::<u32>() { w = n; }
        }
        if let Ok(v) = std::env::var("MEGAHLE_BTC_PRESENT_H") {
            if let Ok(n) = v.parse::<u32>() { h = n; }
        }

        viewport = (x, y, w, h);
        println!("MEGAHLE PRESENT FRAME TUNE viewport={:?}", viewport);
    }

    use gles11::types::*;

    // Draw the quad
    gles.Viewport(
        viewport.0 as _,
        viewport.1 as _,
        viewport.2 as _,
        viewport.3 as _,
    );
    gles.ClearColor(0.0, 0.0, 0.0, 1.0);
    gles.Clear(gles11::COLOR_BUFFER_BIT | gles11::DEPTH_BUFFER_BIT | gles11::STENCIL_BUFFER_BIT);
    gles.BindBuffer(gles11::ARRAY_BUFFER, 0);
    let vertices: [f32; 12] = [
        -1.0, -1.0, -1.0, 1.0, 1.0, -1.0, 1.0, -1.0, -1.0, 1.0, 1.0, 1.0,
    ];
    gles.EnableClientState(gles11::VERTEX_ARRAY);
    gles.VertexPointer(2, gles11::FLOAT, 0, vertices.as_ptr() as *const GLvoid);
    // MEGAHLE_BTC_PRESENT_UV_ROT
    // Direct final-presenter texture-coordinate rotation. This is stronger than
    // the EAGL rotation_matrix path because it changes the actual sampled UVs.
    let btc_present_mode = if std::env::var("MEGAHLE_BTC_PRESENT_CROP_640_FROM_1024").is_ok() {
        Some("__btc_crop_640_from_1024".to_string())
    } else {
        std::env::var("MEGAHLE_BTC_PRESENT_UV_ROT").ok()
    };

    let tex_coords: [f32; 12] = match btc_present_mode.as_deref() {
        Some("__btc_crop_640_from_1024") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_CROP_LOGGED").is_err() {
                println!("MEGAHLE BTC PRESENT CROP: 640x480 from 1024x768 shell");
                std::env::set_var("MEGAHLE_BTC_PRESENT_CROP_LOGGED", "1");
            }

            // Crop original WindowFrame area:
            // RectMake(1024-640, 768-480, 640, 480) => x=384, y=288.
            let u1: f32 = 384.0 / 1024.0;
            let v1: f32 = 288.0 / 768.0;
            let u2: f32 = (384.0 + 640.0) / 1024.0;
            let v2: f32 = (288.0 + 480.0) / 768.0;

            [
                u1, v1,  u1, v2,  u2, v1,
                u2, v1,  u1, v2,  u2, v2,
            ]
        }
        Some("cw") | Some("90") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_UV_LOGGED").is_err() {
                println!("MEGAHLE PRESENT UV ROT: cw");
                std::env::set_var("MEGAHLE_BTC_PRESENT_UV_LOGGED", "1");
            }
            [0.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 0.0]
        }
        Some("ccw") | Some("-90") | Some("270") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_UV_LOGGED").is_err() {
                println!("MEGAHLE PRESENT UV ROT: ccw");
                std::env::set_var("MEGAHLE_BTC_PRESENT_UV_LOGGED", "1");
            }
            [1.0, 0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 1.0]
        }
        Some("180") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_UV_LOGGED").is_err() {
                println!("MEGAHLE PRESENT UV ROT: 180");
                std::env::set_var("MEGAHLE_BTC_PRESENT_UV_LOGGED", "1");
            }
            [1.0, 1.0, 1.0, 0.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0]
        }
        Some("flipx") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_UV_LOGGED").is_err() {
                println!("MEGAHLE PRESENT UV ROT: flipx");
                std::env::set_var("MEGAHLE_BTC_PRESENT_UV_LOGGED", "1");
            }
            [1.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0]
        }
        Some("flipy") => {
            if std::env::var("MEGAHLE_BTC_PRESENT_UV_LOGGED").is_err() {
                println!("MEGAHLE PRESENT UV ROT: flipy");
                std::env::set_var("MEGAHLE_BTC_PRESENT_UV_LOGGED", "1");
            }
            [0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 1.0, 0.0]
        }
        _ => {
            [0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 1.0]
        }
    };
    gles.EnableClientState(gles11::TEXTURE_COORD_ARRAY);
    gles.TexCoordPointer(2, gles11::FLOAT, 0, tex_coords.as_ptr() as *const GLvoid);
    // Apply the device-rotation matrix to the TEXTURE matrix, but rotate
    // around the centre of the tex coord square (0.5, 0.5) instead of the
    // origin. The naive `LoadMatrixf(rotation_matrix)` rotates around (0, 0),
    // which sends standard [0, 1]² UVs out of range — e.g. for a 90° rotation
    // (v, -u) reaches v' = -u ∈ [-1, 0]. On lenient drivers (Mesa, Apple
    // PowerVR) GL_REPEAT wrap quietly maps that back into [0, 1], but
    // strict drivers (Qualcomm Adreno's native ES 1.1 path) treat the
    // resulting sample of an NPOT texture (renderbuffer is typically
    // 320x480) as undefined and produce a mangled / black presented
    // frame. Pre- and post-translating by (0.5, 0.5) keeps tex coords in
    // [0, 1]² for any 90°/180°/270°/identity device rotation while
    // producing the same visual output as before on lenient drivers.
    let r = Matrix::<4>::from(&rotation_matrix);
    let to_center = Matrix::<4>::translate_3d(-0.5, -0.5, 0.0);
    let from_center = Matrix::<4>::translate_3d(0.5, 0.5, 0.0);
    // Note: Matrix::multiply(&other) computes `other · self` in
    // linear-algebra terms (other is applied AFTER self), so to get
    // `from_center · r · to_center` we chain in the order
    // to_center.multiply(&r).multiply(&from_center).
    let centered_rotation = to_center.multiply(&r).multiply(&from_center);
    gles.MatrixMode(gles11::TEXTURE);
    gles.LoadMatrixf(centered_rotation.columns().as_ptr() as *const _);
    gles.Enable(gles11::TEXTURE_2D);
    gles.DrawArrays(gles11::TRIANGLES, 0, 6);
    // clean this up so we don't need to worry about it in e.g. Core Animation
    gles.LoadIdentity();

    // Display virtual cursor
    if let Some((x, y, pressed)) = virtual_cursor_visible_at {
        let (vx, vy, vw, vh) = viewport;
        let x = x - vx as f32;
        let y = y - vy as f32;

        gles.DisableClientState(gles11::TEXTURE_COORD_ARRAY);
        gles.Disable(gles11::TEXTURE_2D);

        gles.Enable(gles11::BLEND);
        gles.BlendFunc(gles11::ONE, gles11::ONE_MINUS_SRC_ALPHA);
        gles.Color4f(0.0, 0.0, 0.0, if pressed { 2.0 / 3.0 } else { 1.0 / 3.0 });

        let radius = 10.0;

        let mut vertices = vertices;
        for i in (0..vertices.len()).step_by(2) {
            vertices[i] = (vertices[i] * radius + x) / (vw as f32 / 2.0) - 1.0;
            vertices[i + 1] = 1.0 - (vertices[i + 1] * radius + y) / (vh as f32 / 2.0);
        }
        gles.VertexPointer(2, gles11::FLOAT, 0, vertices.as_ptr() as *const GLvoid);
        gles.DrawArrays(gles11::TRIANGLES, 0, 6);
    }
}
