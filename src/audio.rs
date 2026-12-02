/*
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0.
 * If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/.
 */

//! Audio file decoding and OpenAL bindings.

mod caf_decoder;
mod ima4;
pub mod openal;
pub mod symphonia_formats;

pub use ima4::decode_ima4;

use crate::fs::{Fs, GuestPath};
use std::io::Cursor;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Debug)]
pub enum AudioFileOpenError {
    FileReadError,
    FileDecodeError,
}

#[derive(Debug, Clone, Copy)]
pub enum AudioFormat {
    LinearPcm {
        is_float: bool,
        is_little_endian: bool,
    },
    Mpeg4Aac,
    AppleIma4, // Added to fix E0599 in ext_audio_file.rs
}

#[derive(Debug, Clone)]
pub struct AudioDescription {
    pub sample_rate: f64,
    pub format: AudioFormat,
    pub bytes_per_packet: u32,
    pub frames_per_packet: u32,
    pub channels_per_frame: u32,
    pub bits_per_channel: u32,
}

pub struct AacPackets {
    pub sample_rate: f64,
    pub channels_per_frame: u32,
    pub packet_bytes: Vec<u8>,
    pub packet_offsets: Vec<usize>,
    pub magic_cookie: Vec<u8>,
}

impl AacPackets {
    pub fn packet_count(&self) -> u64 {
        self.packet_offsets.len().saturating_sub(1) as u64
    }

    pub fn byte_count(&self) -> u64 {
        self.packet_bytes.len() as u64
    }

    pub fn packet_size_upper_bound(&self) -> u32 {
        self.packet_offsets
            .windows(2)
            .map(|w| (w[1] - w[0]) as u32)
            .max()
            .unwrap_or(0)
    }

    pub fn read_bytes(&self, offset: u64, buffer: &mut [u8]) -> Result<usize, ()> {
        let start = offset as usize;
        let src = self.packet_bytes.get(start..).ok_or(())?;
        let n = buffer.len().min(src.len());
        buffer[..n].copy_from_slice(&src[..n]);
        Ok(n)
    }
}

pub struct AudioFile {
    raw_data: std::sync::Arc<Vec<u8>>,
    inner: AudioFileInner,
}

impl Clone for AudioFile {
    fn clone(&self) -> Self {
        let inner = Self::parse_inner(self.raw_data.as_ref().clone()).unwrap();
        AudioFile {
            raw_data: self.raw_data.clone(),
            inner,
        }
    }
}

enum AudioFileInner {
    Wave(hound::WavReader<Cursor<Vec<u8>>>),
    Caf(caf::CafPacketReader<Cursor<Vec<u8>>>),
    Symphonia(symphonia_formats::SymphoniaDecodedToPcm),
    Aac(AacPackets),

    LazyCaf {
        bytes: Option<Vec<u8>>,
        decoded: Option<Box<AudioFile>>,
        description: AudioDescription,
        byte_count_hint: u64,
    },
}


fn caf_lazy_info(bytes: &[u8]) -> Option<(AudioDescription, u64)> {
    if bytes.len() < 12 || &bytes[0..4] != b"caff" {
        return None;
    }

    fn be_u32(bytes: &[u8], off: usize) -> Option<u32> {
        Some(u32::from_be_bytes(bytes.get(off..off + 4)?.try_into().ok()?))
    }

    fn be_u64(bytes: &[u8], off: usize) -> Option<u64> {
        Some(u64::from_be_bytes(bytes.get(off..off + 8)?.try_into().ok()?))
    }

    fn be_i64(bytes: &[u8], off: usize) -> Option<i64> {
        Some(i64::from_be_bytes(bytes.get(off..off + 8)?.try_into().ok()?))
    }

    fn be_f64(bytes: &[u8], off: usize) -> Option<f64> {
        Some(f64::from_bits(be_u64(bytes, off)?))
    }

    let mut off = 8usize;
    let mut sample_rate = 44100.0f64;
    let mut channels = 1u32;
    let mut frames_per_packet = 1u32;
    let mut bytes_per_packet = 0u32;
    let mut packet_count: Option<u64> = None;
    let mut data_bytes: Option<u64> = None;
    let mut saw_desc = false;

    while off.checked_add(12)? <= bytes.len() {
        let chunk_type = bytes.get(off..off + 4)?;
        let chunk_size_raw = be_i64(bytes, off + 4)?;
        off += 12;

        let chunk_size = if chunk_size_raw < 0 {
            bytes.len().saturating_sub(off)
        } else {
            chunk_size_raw as usize
        };

        if off.checked_add(chunk_size)? > bytes.len() {
            break;
        }

        if chunk_type == b"desc" && chunk_size >= 32 {
            sample_rate = be_f64(bytes, off).unwrap_or(44100.0);
            // CAF AudioStreamBasicDescription layout:
            // +0  Float64 sample_rate
            // +8  UInt32 format_id
            // +12 UInt32 format_flags
            // +16 UInt32 bytes_per_packet
            // +20 UInt32 frames_per_packet
            // +24 UInt32 channels_per_frame
            // +28 UInt32 bits_per_channel
            bytes_per_packet = be_u32(bytes, off + 16).unwrap_or(0);
            frames_per_packet = be_u32(bytes, off + 20).unwrap_or(1).max(1);
            channels = be_u32(bytes, off + 24).unwrap_or(1).max(1);
            saw_desc = true;
        } else if chunk_type == b"pakt" && chunk_size >= 24 {
            packet_count = be_u64(bytes, off);
        } else if chunk_type == b"data" {
            data_bytes = Some(chunk_size.saturating_sub(4) as u64);
        }

        off += chunk_size;
    }

    if !saw_desc {
        return None;
    }

    let description = AudioDescription {
        sample_rate,
        format: AudioFormat::LinearPcm {
            is_float: false,
            is_little_endian: true,
        },
        bytes_per_packet: channels * 2,
        frames_per_packet: 1,
        channels_per_frame: channels,
        bits_per_channel: 16,
    };

    let frames_hint = if let Some(packet_count) = packet_count {
        packet_count.saturating_mul(frames_per_packet as u64)
    } else if bytes_per_packet != 0 {
        data_bytes.unwrap_or(0) / bytes_per_packet as u64 * frames_per_packet as u64
    } else {
        sample_rate as u64
    };

    let byte_count_hint = frames_hint
        .saturating_mul(channels as u64)
        .saturating_mul(2)
        .max((channels * 2) as u64);

    Some((description, byte_count_hint))
}


// MegaHLE: During PvZ Great Wall loading, the game bulk-reads many AAC CAF
// music files into memory. Fully decoding all of them synchronously stalls
// the render loop before the loading screen can advance. Let the first few
// large AAC reads decode normally so startup audio works, then satisfy later
// bulk-preload reads with silence while keeping the CAF bytes available for a
// future smaller/on-demand read.
static GWE_LARGE_CAF_DECODE_BUDGET: AtomicUsize = AtomicUsize::new(2);

impl AudioFile {
    pub fn open_for_reading<P: AsRef<GuestPath>>(
        path: P,
        fs: &Fs,
    ) -> Result<Self, AudioFileOpenError> {
        let Ok(bytes) = fs.read(path.as_ref()) else {
            return Err(AudioFileOpenError::FileReadError);
        };
        if let Ok(file) = Self::read_from_vec(bytes) {
            Ok(file)
        } else {
            log!(
                "Could not decode audio file at path {:?}, likely an unimplemented file format.",
                path.as_ref()
            );
            Err(AudioFileOpenError::FileReadError)
        }
    }

    pub fn read_from_vec(bytes: Vec<u8>) -> Result<Self, AudioFileOpenError> {
        let inner = Self::parse_inner(bytes.clone())?;
        Ok(AudioFile {
            raw_data: std::sync::Arc::new(bytes),
            inner,
        })
    }

    // Extracted parse_inner to fix E0599 and removed duplicate read_from_vec
    fn parse_inner(bytes: Vec<u8>) -> Result<AudioFileInner, AudioFileOpenError> {
        // Only accept WAV files that the rest of the pipeline (`audio_description`
        // and the integer-sample `read_bytes` branch) can losslessly serve.
        // touchHLE's downstream WAVE consumers (Audio Queue / OpenAL decode in
        // `audio_toolbox::audio_queue::decode_buffer`) emit 8-bit or 16-bit LPCM
        // only, so anything else (24-bit Int, 32-bit Int, 32-bit Float per
        // Microsoft WAVE / IEEE-Float specification — see Apple's Core Audio
        // Format spec which mirrors the same bit depths,
        // https://developer.apple.com/library/archive/documentation/MusicAudio/Reference/CAFSpec/CAF_chunks/CAF_chunks.html)
        // must be transcoded. Symphonia handles those WAVE variants natively and
        // produces 16-bit interleaved PCM, which is what the
        // `AudioFileInner::Symphonia` branch expects. This replaces the previous
        // `assert!(matches!(bits_per_sample, 8 | 16))` panic that took down the
        // host whenever a guest opened, e.g., a 32-bit float WAV soundtrack
        // (`blocksPremium/game loop v3.wav` from log+2).
        if let Ok(reader) = hound::WavReader::new(Cursor::new(&bytes)) {
            let spec = reader.spec();
            if matches!(spec.bits_per_sample, 8 | 16)
                && spec.sample_format == hound::SampleFormat::Int
            {
                let reader = hound::WavReader::new(Cursor::new(bytes)).unwrap();
                return Ok(AudioFileInner::Wave(reader));
            }
            log!(
                "AudioFile: WAVE with bits_per_sample={} sample_format={:?} cannot be served directly; \
                 transcoding via Symphonia.",
                spec.bits_per_sample,
                spec.sample_format,
            );
            // Fall through to the Symphonia path below — Symphonia's WAV
            // demuxer (`symphonia-bundle-flac`/`symphonia-format-wav`) supports
            // every PCM WAVE bit depth Apple's iPhone-OS Core Audio accepts
            // and produces the i16 stream the rest of the pipeline expects.
        }

        if is_adts_aac(&bytes) {
            if let Ok(aac) = parse_adts_aac(bytes.clone()) {
                return Ok(AudioFileInner::Aac(aac));
            }
        }

        // CAF (Apple Core Audio Format) handling is split between two paths:
        //
        // 1. For uncompressed LPCM and IMA4 ADPCM CAF files — which is what
        //    PvZ (`com.popcap.PvZ`) and most other iOS games ship for short
        //    sound effects — we decode them ourselves in
        //    `caf_decoder::decode_caf_to_pcm`. The CAF demuxer in
        //    `symphonia-format-caf 0.6.0-alpha.1` does not handle the legal
        //    CAF layout where the Audio Data chunk's `mChunkSize` is `-1`
        //    (Apple's spec explicitly allows `-1` to mean "extends to the end
        //    of the file"); on those files Symphonia walks past the audio
        //    data trying to read a chunk header and fails with
        //    `IoError(UnexpectedEof)`, which is what was leaving PvZ silent.
        //    See the CAF spec, "The Audio Data Chunk":
        //    https://developer.apple.com/library/archive/documentation/MusicAudio/Reference/CAFSpec/CAF_chunks/CAF_chunks.html
        //
        // 2. Anything else inside a CAF container (AAC, MP3, ALAC, …) and
        //    every other supported container falls through to Symphonia,
        //    which is already wired up with the right format / codec
        //    features in `Cargo.toml`. Both paths return the same
        //    `SymphoniaDecodedToPcm` shape (16-bit little-endian interleaved
        //    PCM) so the rest of the audio pipeline (AudioFile /
        //    ExtAudioFile / AudioServices / AudioQueue `decode_buffer`'s
        //    LPCM branch) handles them uniformly.
        if bytes.len() >= 4 && &bytes[..4] == b"caff" {
            // Fast path for IMA4 CAF sound effects: keep them compressed.
            // AudioQueue already knows how to decode ima4 buffers, and this
            // avoids decoding hundreds of short SFX files during PvZ's loading
            // screen.
            if matches!(caf_read_format_id(&bytes).as_ref(), Some(id) if id == b"ima4") {
                if let Ok(reader) = caf::CafPacketReader::new(Cursor::new(bytes), vec![]) {
                    log!("audio: compressed IMA4 CAF open: leaving packets compressed for AudioQueue");
                    return Ok(AudioFileInner::Caf(reader));
                }

                return Err(AudioFileOpenError::FileDecodeError);
            }

            // AAC/music CAFs remain lazy-real-decode: the first few active
            // reads decode to PCM so audio works, but later bulk preload reads
            // are guarded in read_bytes to avoid loading-screen stalls.
            if let Some((description, byte_count_hint)) = caf_lazy_info(&bytes) {
                log!(
                    "audio: lazy REAL CAF open: {} compressed bytes, hint {} decoded PCM bytes, {} Hz, {} ch",
                    bytes.len(),
                    byte_count_hint,
                    description.sample_rate,
                    description.channels_per_frame,
                );

                return Ok(AudioFileInner::LazyCaf {
                    bytes: Some(bytes),
                    decoded: None,
                    description,
                    byte_count_hint,
                });
            }

            return Err(AudioFileOpenError::FileDecodeError);
        }

        if let Ok(pcm) = symphonia_formats::decode_symphonia_to_pcm(Cursor::new(bytes)) {
            Ok(AudioFileInner::Symphonia(pcm))
        } else {
            Err(AudioFileOpenError::FileDecodeError)
        }
    }

    pub fn audio_description(&self) -> AudioDescription {
        match self.inner {
            AudioFileInner::Wave(ref wave_reader) => {
                let hound::WavSpec {
                    channels,
                    sample_rate,
                    bits_per_sample,
                    sample_format,
                } = wave_reader.spec();
                // `parse_inner` already routes anything other than 8-/16-bit
                // PCM through Symphonia, so reaching this branch with another
                // spec would mean a regression in `parse_inner`. Keep these as
                // `debug_assert!` so a release build can still serve a sensible
                // description if invariants are ever loosened.
                debug_assert!(matches!(bits_per_sample, 8 | 16));
                debug_assert!(sample_format == hound::SampleFormat::Int);
                let _ = sample_format;

                AudioDescription {
                    sample_rate: sample_rate.into(),
                    format: AudioFormat::LinearPcm {
                        is_float: false,
                        is_little_endian: true,
                    },
                    bytes_per_packet: u32::from(channels * bits_per_sample / 8),
                    frames_per_packet: 1,
                    channels_per_frame: channels.into(),
                    bits_per_channel: bits_per_sample as u32,
                }
            }
            AudioFileInner::Symphonia(symphonia_formats::SymphoniaDecodedToPcm {
                sample_rate,
                channels,
                ..
            }) => AudioDescription {
                sample_rate: f64::from(sample_rate),
                format: AudioFormat::LinearPcm {
                    is_float: false,
                    is_little_endian: true,
                },
                bytes_per_packet: channels * 2,
                frames_per_packet: 1,
                channels_per_frame: channels,
                bits_per_channel: 16,
            },
            AudioFileInner::Aac(ref aac) => AudioDescription {
                sample_rate: aac.sample_rate,
                format: AudioFormat::Mpeg4Aac,
                bytes_per_packet: 0,
                frames_per_packet: 1024,
                channels_per_frame: aac.channels_per_frame,
                bits_per_channel: 0,
            },
            AudioFileInner::Caf(ref reader) => {
                let format = match reader.audio_desc.format_id {
                    caf::FormatType::AppleIma4 => AudioFormat::AppleIma4,
                    caf::FormatType::LinearPcm => AudioFormat::LinearPcm {
                        is_float: false,
                        is_little_endian: true,
                    },
                    _ => AudioFormat::LinearPcm {
                        is_float: false,
                        is_little_endian: true,
                    },
                };

                AudioDescription {
                    sample_rate: reader.audio_desc.sample_rate,
                    format,
                    bytes_per_packet: reader.audio_desc.bytes_per_packet,
                    frames_per_packet: reader.audio_desc.frames_per_packet,
                    channels_per_frame: reader.audio_desc.channels_per_frame,
                    bits_per_channel: reader.audio_desc.bits_per_channel,
                }
            },
        
            AudioFileInner::LazyCaf {
                ref decoded,
                ref description,
                ..
            } => {
                if let Some(decoded) = decoded.as_ref() {
                    decoded.audio_description()
                } else {
                    description.clone()
                }
            }
}
    }

    fn bytes_per_sample(&self) -> u64 {
        let AudioDescription {
            format,
            bytes_per_packet,
            frames_per_packet,
            channels_per_frame,
            ..
        } = self.audio_description();
        if !matches!(format, AudioFormat::LinearPcm { .. }) {
            // Callers only invoke this for the Wave/PCM path where the
            // computation is meaningful. A compressed format here means
            // something else is calling us for a CAF/AAC track we shouldn't
            // be sampling; return a safe sentinel (1) and log so we don't
            // tear the host down.
            log!(
                "Warning: AudioFile::bytes_per_sample(): called on compressed format {:?}; returning 1.",
                format
            );
            return 1;
        }
        if frames_per_packet == 0 || channels_per_frame == 0 {
            log!(
                "Warning: AudioFile::bytes_per_sample(): degenerate description \
                 (frames_per_packet={}, channels_per_frame={}); returning 1.",
                frames_per_packet,
                channels_per_frame
            );
            return 1;
        }
        ((bytes_per_packet / frames_per_packet) / channels_per_frame).into()
    }

    pub fn byte_count(&self) -> u64 {
        match self.inner {
            AudioFileInner::Wave(ref wave_reader) => {
                let sample_count = wave_reader.len();
                u64::from(sample_count) * self.bytes_per_sample()
            }
            AudioFileInner::Symphonia(symphonia_formats::SymphoniaDecodedToPcm {
                ref bytes,
                ..
            }) => bytes.len() as u64,
            AudioFileInner::Aac(ref aac) => aac.byte_count(),
            AudioFileInner::Caf(ref reader) => {
                reader.audio_desc.bytes_per_packet as u64
                    * reader.get_packet_count().unwrap_or(0) as u64
            }
        
            AudioFileInner::LazyCaf {
                ref decoded,
                byte_count_hint,
                ..
            } => {
                if let Some(decoded) = decoded.as_ref() {
                    decoded.byte_count()
                } else {
                    byte_count_hint
                }
            }
}
    }

    pub fn packet_count(&self) -> u64 {
        match self.inner {
            AudioFileInner::Wave(_)
            | AudioFileInner::Symphonia(symphonia_formats::SymphoniaDecodedToPcm { .. }) => {
                self.byte_count() / u64::from(self.packet_size_fixed())
            }
            AudioFileInner::Aac(ref aac) => aac.packet_count(),
            AudioFileInner::Caf(ref reader) => reader.get_packet_count().unwrap_or(0) as u64,
        
            AudioFileInner::LazyCaf {
                ref decoded,
                ref description,
                byte_count_hint,
                ..
            } => {
                if let Some(decoded) = decoded.as_ref() {
                    decoded.packet_count()
                } else {
                    let packet_size = u64::from(description.bytes_per_packet.max(1));
                    byte_count_hint / packet_size
                }
            }
}
    }

    pub fn packet_size_fixed(&self) -> u32 {
        let AudioDescription {
            bytes_per_packet, ..
        } = self.audio_description();
        bytes_per_packet
    }

    pub fn packet_size_upper_bound(&self) -> u32 {
        self.packet_size_fixed()
    }

    pub fn magic_cookie(&self) -> &[u8] {
        match self.inner {
            AudioFileInner::Aac(ref aac) => &aac.magic_cookie,
            _ => &[],
        }
    }

    pub fn read_bytes(&mut self, offset: u64, buffer: &mut [u8]) -> Result<usize, ()> {
        match self.inner {
            AudioFileInner::Wave(_) => {
                let bytes_per_sample = self.bytes_per_sample();
                assert!(offset.is_multiple_of(bytes_per_sample));
                assert!(u64::try_from(buffer.len())
                    .unwrap()
                    .is_multiple_of(bytes_per_sample));
                let sample_count = u64::try_from(buffer.len()).unwrap() / bytes_per_sample;
                let sample_count: usize = sample_count.try_into().unwrap();
                let AudioFileInner::Wave(ref mut wave_reader) = self.inner else {
                    unreachable!()
                };
                let channels: u64 = wave_reader.spec().channels.into();
                wave_reader
                    .seek((offset / (bytes_per_sample * channels)).try_into().unwrap())
                    .map_err(|_| ())?;
                let mut byte_offset = 0;
                for sample in wave_reader.samples().take(sample_count) {
                    let sample: i16 = sample.map_err(|_| ())?;
                    match bytes_per_sample {
                        1 => buffer[byte_offset] = (sample + 128) as u8,
                        2 => buffer[byte_offset..][..2].copy_from_slice(&sample.to_le_bytes()),
                        other => {
                            // 8-bit and 16-bit PCM cover the vast majority of
                            // iOS WAV assets. Anything else means a broken/
                            // unusual WAVE header; surface an error to the
                            // caller rather than crashing the host.
                            log!(
                                "Warning: AudioFile::read_bytes(WAV): unsupported bytes_per_sample {}; aborting read.",
                                other
                            );
                            return Err(());
                        }
                    }
                    byte_offset += bytes_per_sample as usize;
                }
                Ok(byte_offset)
            }
            AudioFileInner::Symphonia(symphonia_formats::SymphoniaDecodedToPcm {
                ref bytes,
                ..
            }) => {
                let bytes = bytes.get(offset as usize..).ok_or(())?;
                let bytes_to_read = buffer.len().min(bytes.len());
                let bytes = &bytes[..bytes_to_read];
                buffer[..bytes_to_read].copy_from_slice(bytes);
                Ok(bytes_to_read)
            }
            AudioFileInner::Aac(ref aac) => aac.read_bytes(offset, buffer),
            AudioFileInner::Caf(ref mut reader) => {
                let bytes_per_packet = reader.audio_desc.bytes_per_packet as u64;
                if bytes_per_packet == 0 {
                    return Err(());
                }

                let start_packet = (offset / bytes_per_packet) as usize;
                let offset_in_first_packet = (offset % bytes_per_packet) as usize;

                if reader.seek_to_packet(start_packet).is_err() {
                    return Err(());
                }

                let mut bytes_read = 0;
                while bytes_read < buffer.len() {
                    let pkt_size = match reader.next_packet_size() {
                        Some(size) => size,
                        None => break, // Достигнут конец файла
                    };

                    let mut packet_data = vec![0u8; pkt_size];
                    if reader.read_packet_into(&mut packet_data).is_err() {
                        break;
                    }

                    let start_idx = if bytes_read == 0 {
                        offset_in_first_packet
                    } else {
                        0
                    };

                    if start_idx >= packet_data.len() {
                        continue;
                    }

                    let bytes_to_copy =
                        (packet_data.len() - start_idx).min(buffer.len() - bytes_read);

                    buffer[bytes_read..bytes_read + bytes_to_copy]
                        .copy_from_slice(&packet_data[start_idx..start_idx + bytes_to_copy]);

                    bytes_read += bytes_to_copy;
                }

                Ok(bytes_read)
            }
        
            AudioFileInner::LazyCaf {
                ref mut bytes,
                ref mut decoded,
                ..
            } => {
                if decoded.is_none() {
                    if let Some(caf_bytes) = bytes.as_ref() {
                        // PvZ GWE bulk-preloads many long AAC CAFs during the
                        // loading screen by requesting multi-megabyte decoded
                        // PCM buffers. Decode the first couple so startup audio
                        // works, then return silence for later bulk preload
                        // requests while preserving the compressed bytes for a
                        // future non-bulk read.
                        if caf_bytes.len() > 128 * 1024 && buffer.len() > 256 * 1024 {
                            let remaining = GWE_LARGE_CAF_DECODE_BUDGET.load(Ordering::Relaxed);
                            if remaining == 0 {
                                buffer.fill(0);
                                log!(
                                    "audio: lazy CAF bulk preload guarded: {} compressed bytes, filling {} decoded bytes with silence without consuming CAF",
                                    caf_bytes.len(),
                                    buffer.len()
                                );
                                return Ok(buffer.len());
                            }
                            GWE_LARGE_CAF_DECODE_BUDGET.fetch_sub(1, Ordering::Relaxed);
                        }
                    }

                    let caf_bytes = bytes.take().ok_or(())?;

                    log!(
                        "audio: lazy CAF decode on first read: {} compressed bytes",
                        caf_bytes.len()
                    );

                    let pcm = caf_decoder::decode_caf_to_pcm(Cursor::new(caf_bytes))
                        .map_err(|_| ())?;

                    log!(
                        "audio: lazy CAF decode finished: {} decoded PCM bytes, {} Hz, {} ch",
                        pcm.bytes.len(),
                        pcm.sample_rate,
                        pcm.channels,
                    );

                    *decoded = Some(Box::new(AudioFile {
                        raw_data: std::sync::Arc::new(Vec::new()),
                        inner: AudioFileInner::Symphonia(pcm),
                    }));
                }

                decoded.as_mut().ok_or(())?.read_bytes(offset, buffer)
            },
}
    }
}

const CAF_FORMAT_AAC_LC: &[u8; 4] = b"aac ";

fn try_parse_caf_aac(bytes: &[u8]) -> Option<AacPackets> {
    let format_id = caf_read_format_id(bytes)?;
    if &format_id != CAF_FORMAT_AAC_LC {
        return None;
    }

    let mut reader = caf::CafPacketReader::new(Cursor::new(bytes), vec![]).ok()?;

    let sample_rate = reader.audio_desc.sample_rate;
    let channels_per_frame = reader.audio_desc.channels_per_frame;
    let magic_cookie: Vec<u8> = reader
        .chunks
        .iter()
        .find_map(|chunk| {
            if let caf::chunks::CafChunk::MagicCookie(ref cookie) = chunk {
                Some(cookie.clone())
            } else {
                None
            }
        })
        .unwrap_or_default();
    let packet_count = reader.get_packet_count()?;
    let mut packet_bytes = Vec::new();
    let mut packet_offsets = Vec::with_capacity(packet_count + 1);

    reader.seek_to_packet(0).ok()?;
    for _ in 0..packet_count {
        let pkt_size = reader.next_packet_size()?;
        packet_offsets.push(packet_bytes.len());
        let start = packet_bytes.len();
        packet_bytes.resize(start + pkt_size, 0u8);
        reader.read_packet_into(&mut packet_bytes[start..]).ok()?;
    }
    packet_offsets.push(packet_bytes.len());

    Some(AacPackets {
        sample_rate,
        channels_per_frame,
        packet_bytes,
        packet_offsets,
        magic_cookie,
    })
}

fn caf_read_format_id(bytes: &[u8]) -> Option<[u8; 4]> {
    if bytes.len() < 8 {
        return None;
    }
    if &bytes[..4] != b"caff" {
        return None;
    }
    let mut pos = 8usize;
    while pos + 12 <= bytes.len() {
        let chunk_type = &bytes[pos..pos + 4];
        let chunk_size = i64::from_be_bytes(bytes[pos + 4..pos + 12].try_into().ok()?);
        pos += 12;
        if chunk_type == b"desc" && chunk_size >= 12 {
            let data = bytes.get(pos..pos + chunk_size as usize)?;
            return data[8..12].try_into().ok();
        }
        pos = pos.checked_add(chunk_size.try_into().ok()?)?;
    }
    None
}

fn is_adts_aac(bytes: &[u8]) -> bool {
    if bytes.len() < 2 {
        return false;
    }
    (bytes[0] == 0xFF) && ((bytes[1] & 0xF0) == 0xF0)
}

fn parse_adts_aac(bytes: Vec<u8>) -> Result<AacPackets, ()> {
    const SAMPLE_RATES: [u32; 13] = [
        96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350,
    ];
    let mut pos = 0usize;
    let mut sample_rate = 44100f64;
    let mut channels_per_frame = 2u32;
    let mut packet_bytes: Vec<u8> = Vec::new();
    let mut packet_offsets: Vec<usize> = Vec::new();
    let mut first = true;
    while pos + 7 <= bytes.len() {
        if bytes[pos] != 0xFF || (bytes[pos + 1] & 0xF0) != 0xF0 {
            if packet_offsets.is_empty() {
                return Err(());
            }
            break;
        }

        let protection_absent = (bytes[pos + 1] & 0x01) != 0;
        let header_size: usize = if protection_absent { 7 } else { 9 };
        if first {
            let sfi = ((bytes[pos + 2] & 0x3C) >> 2) as usize;
            if sfi < SAMPLE_RATES.len() {
                sample_rate = SAMPLE_RATES[sfi].into();
            }
            let ch_cfg = ((bytes[pos + 2] & 0x01) << 2) | ((bytes[pos + 3] & 0xC0) >> 6);
            channels_per_frame = if ch_cfg == 0 { 2 } else { u32::from(ch_cfg) };
            first = false;
        }

        let frame_length = (((bytes[pos + 3] & 0x03) as usize) << 11)
            | ((bytes[pos + 4] as usize) << 3)
            | ((bytes[pos + 5] as usize) >> 5);

        if frame_length < header_size || pos + frame_length > bytes.len() {
            break;
        }

        packet_offsets.push(packet_bytes.len());
        packet_bytes.extend_from_slice(&bytes[pos..pos + frame_length]);
        pos += frame_length;
    }

    if packet_offsets.is_empty() {
        return Err(());
    }
    packet_offsets.push(packet_bytes.len());

    Ok(AacPackets {
        sample_rate,
        channels_per_frame,
        packet_bytes,
        packet_offsets,
        magic_cookie: Vec::new(),
    })
}
