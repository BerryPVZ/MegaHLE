from pathlib import Path
import re
import shutil
import time

repo = Path.home() / "MegaHLE"
msg = repo / "src/objc/messages.rs"
app = repo / "target/release/touchHLE_apps/Break the Cookie Sports/Payload/BreakTheCookie-Olympic.app"

if not msg.exists():
    raise SystemExit(f"missing {msg}")
if not app.exists():
    raise SystemExit(f"missing {app}")

def sort_hd_first(names):
    def key(n):
        base = n.replace("-hd.", ".").replace("_hd.", ".")
        hd_rank = 0 if ("-hd" in n or "_hd" in n or "@2x" in n or "iPad" in n) else 1
        return (base.lower(), hd_rank, n.lower())
    return sorted(names, key=key)

plists = sort_hd_first([p.name for p in app.iterdir() if p.is_file() and p.name.lower().endswith(".plist")])
pngs = sort_hd_first([p.name for p in app.iterdir() if p.is_file() and p.name.lower().endswith(".png")])
pvrs = sort_hd_first([p.name for p in app.iterdir() if p.is_file() and p.name.lower().endswith(".pvr.ccz")])

def rust_list(names, indent="                "):
    if not names:
        return indent + "// none\n"
    return "".join(f'{indent}"{n}",\n' for n in names)

block = f'''    // BEGIN MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY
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
    {{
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
            "BTC PRELOAD ALL EARLY: trigger={{}} cache frames={{:?}} textures={{:?}} plists={len(plists)} pngs={len(pngs)} pvrs={len(pvrs)}",
            btc_recv_class,
            frame_cache,
            texture_cache
        );

        for plist in [
{rust_list(plists)}        ].iter() {{
            let plist = *plist;
            let cstr = env.mem.alloc_and_write_cstr(plist.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: () = msg_send_no_type_checking(env, (frame_cache, add_frames_sel, ns));
            log!("BTC PRELOAD ALL EARLY: addSpriteFramesWithFile: {{}}", plist);
        }}

        for tex in [
{rust_list(pngs)}        ].iter() {{
            let tex = *tex;
            let cstr = env.mem.alloc_and_write_cstr(tex.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: id = msg_send_no_type_checking(env, (texture_cache, add_image_sel, ns));
            log!("BTC PRELOAD ALL EARLY: CCTextureCache addImage: {{}}", tex);
        }}

        // Most .pvr.ccz files are loaded by their matching .plist above.
        // Still try addImage: too, so loose PVR textures are warmed if Cocos accepts them.
        for pvr in [
{rust_list(pvrs)}        ].iter() {{
            let pvr = *pvr;
            let cstr = env.mem.alloc_and_write_cstr(pvr.as_bytes()).cast_const();
            let ns: id = msg_send_no_type_checking(env, (ns_cls, string_sel, cstr));
            let _: id = msg_send_no_type_checking(env, (texture_cache, add_image_sel, ns));
            log!("BTC PRELOAD ALL EARLY: CCTextureCache addImage PVR/CCZ: {{}}", pvr);
        }}

        env.cpu.regs_mut()[0..4].copy_from_slice(&saved_r0_r3);
        log!("BTC PRELOAD ALL EARLY: done");
    }}
    // END MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY

'''

text = msg.read_text()

start = text.find("    // BEGIN MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY")
end = text.find("    // END MEGAHLE_BTC_PRELOAD_ALL_ASSETS_EARLY")
if start != -1 and end != -1:
    end = text.find("\n", end)
    text = text[:start] + block + text[end+1:]
else:
    marker = "    // BTC_GAMELAYER_FORCE_ATLAS_PRELOAD"
    if marker not in text:
        raise SystemExit("could not find BTC_GAMELAYER_FORCE_ATLAS_PRELOAD marker")
    text = text.replace(marker, block + marker, 1)

bak = msg.with_suffix(f".rs.bak-preload-all-{int(time.time())}")
shutil.copy2(msg, bak)
msg.write_text(text)

print(f"patched {msg}")
print(f"backup  {bak}")
print(f"plists={len(plists)} pngs={len(pngs)} pvrs={len(pvrs)}")
print("first plists:", plists[:10])
