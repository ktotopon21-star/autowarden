// ==UserScript==
// @name         ContainerDump2
// @version      1.0.0
// @description  Passive packet dump: chest open/close, inventory content/slots, item_stack_request/response, item use (eat/drink)
// @author       Ritmada
// @license      MIT
// ==/UserScript==
import { defineModule, nbt } from '@protohax/userscript';

const PREFIX = "§6[Dump]§r ";
const CHUNK = 200; // chat line length; the full line also goes to console.log
const SKIP_KEYS = new Set(["isIncoming", "isCancelled", "isInjected", "markDirty"]);

const jsonSafe = (v) => {
    try {
        return JSON.stringify(v, (k, x) => {
            if (SKIP_KEYS.has(k) || typeof x === "function") return undefined;
            if (typeof x === "bigint") return x.toString() + "n";
            if (x instanceof Uint8Array) return `<bytes ${x.length}>`;
            return x;
        });
    } catch (e) {
        return `<json error: ${e instanceof Error ? e.message : String(e)}>`;
    }
};

/** Packet fields without wrapper members and without the listed keys. */
const bodyWithout = (p, ...skip) => {
    const out = {};
    try {
        for (const k of Object.keys(p)) {
            if (SKIP_KEYS.has(k) || skip.includes(k) || typeof p[k] === "function") continue;
            out[k] = p[k];
        }
    } catch {}
    return out;
};

/** Custom name from item NBT (same extraction as the notes: display.Name). */
const nbtName = (it) => {
    try {
        const ex = it.extra;
        if (!ex || !ex.has_nbt || !ex.nbt) return "";
        const s = nbt.simplify(ex.nbt.nbt ?? ex.nbt);
        const n = s && s.display && s.display.Name;
        return typeof n === "string" ? n : "";
    } catch {
        return "";
    }
};

const filled = (it) => !!it && typeof it === "object" && typeof it.network_id === "number" && it.network_id !== 0 && it.count > 0;

/** One item, compactly: id, count, stack_id, metadata, NBT name. */
const brief = (it) => {
    if (!filled(it)) return "-";
    const sid = it.has_stack_id ? ` sid=${it.stack_id}` : "";
    const nm = nbtName(it);
    return `id${it.network_id}x${it.count}${sid} meta=${it.metadata ?? 0}${nm ? ` "${nm}"` : ""}`;
};

defineModule({
    name: "ContainerDump2"
}, {
    logContent: {
        type: "boolean",
        name: "Log inventory_content / inventory_slot",
        def: true
    },
    logUse: {
        type: "boolean",
        name: "Log item use (inventory_transaction, mob_equipment, auth-input transaction)",
        def: true
    },
    logPlayerAction: {
        type: "boolean",
        name: "Log player_action (noisy)",
        def: false
    },
    markNow: {
        type: "boolean",
        name: "Add marker now (self-resets)",
        def: false
    },
    markKey: {
        type: "keybind",
        name: "Marker key",
        def: 0
    }
}, (ctx) => {
    const session = ctx.session;
    const o = ctx.options;
    const say = (m) => session.sendChatMessage(PREFIX + m);

    let t0 = Date.now();
    let seq = 0;
    let marks = 0;

    /** Numbered, timestamped line: chat gets 200-char chunks, console.log gets the whole text. */
    const emit = (tag, text) => {
        seq++;
        const head = `#${seq} +${Date.now() - t0}мс ${tag}`;
        try { console.log("[ContainerDump2]", head, text); } catch {}
        const full = `${head} ${text}`;
        if (full.length <= CHUNK) {
            say(full);
            return;
        }
        const parts = Math.ceil(full.length / CHUNK);
        for (let i = 0; i < parts; i++) {
            say(`§7(${i + 1}/${parts} #${seq})§r ${full.slice(i * CHUNK, (i + 1) * CHUNK)}`);
        }
    };

    const mark = () => {
        marks++;
        emit("МАРКЕР", `--- ${marks} ---`);
    };

    // ---- containers ----
    ctx.onPacket("container_open", (p) => {
        if (!p.isIncoming) return;
        emit("container_open", jsonSafe(bodyWithout(p)));
    });
    ctx.onPacket("container_close", (p) => {
        emit(p.isIncoming ? "container_close(сервер->клієнт)" : "container_close(клієнт->сервер)", jsonSafe(bodyWithout(p)));
    });

    // ---- contents ----
    ctx.onPacket("inventory_content", (p) => {
        if (!p.isIncoming || !o.logContent.value) return;
        const items = Array.isArray(p.input) ? p.input : [];
        const list = [];
        for (let i = 0; i < items.length; i++) if (filled(items[i])) list.push(`${i}:${brief(items[i])}`);
        emit("inventory_content", `${jsonSafe(bodyWithout(p, "input"))} слотів=${items.length} непустих=${list.length} :: ${list.join(" | ") || "порожньо"}`);
    });
    ctx.onPacket("inventory_slot", (p) => {
        if (!p.isIncoming || !o.logContent.value) return;
        emit("inventory_slot", `${jsonSafe(bodyWithout(p, "item"))} :: ${brief(p.item)}`);
    });

    // ---- item_stack_request / response ----
    ctx.onPacket("item_stack_request", (p) => {
        if (p.isIncoming) return;
        emit("item_stack_request", jsonSafe(bodyWithout(p)));
    });
    ctx.onPacket("item_stack_response", (p) => {
        if (!p.isIncoming) return;
        emit("item_stack_response", jsonSafe(bodyWithout(p)));
    });

    // ---- item use: eating / drinking ----
    ctx.onPacket("inventory_transaction", (p) => {
        if (p.isIncoming || !o.logUse.value) return;
        emit("inventory_transaction", jsonSafe(bodyWithout(p)));
    });
    ctx.onPacket("mob_equipment", (p) => {
        if (p.isIncoming || !o.logUse.value) return;
        emit("mob_equipment", jsonSafe(bodyWithout(p)));
    });
    // Newer protocol versions can carry the transaction / stack request inside player_auth_input.
    // Only `transaction` is named in the ProtoHax docs; the other two field names are my assumption.
    ctx.onPacket("player_auth_input", (p) => {
        if (p.isIncoming || !o.logUse.value) return;
        let tx, isr, ba;
        try { tx = p.transaction; isr = p.item_stack_request; ba = p.block_action; } catch {}
        if (!tx && !isr && !ba) return;
        const body = {};
        if (tx) body.transaction = tx;
        if (isr) body.item_stack_request = isr;
        if (ba) body.block_action = ba;
        emit("player_auth_input(з предметом)", jsonSafe(body));
    });
    ctx.onPacket("player_action", (p) => {
        if (p.isIncoming || !o.logPlayerAction.value) return;
        emit("player_action", jsonSafe(bodyWithout(p)));
    });

    // ---- markers ----
    let unsub = () => {};
    ctx.onEnable(() => {
        t0 = Date.now();
        seq = 0;
        marks = 0;
        say("включено: пишу пакети цього клієнта. Мої власні (AutoWarden) пакети сюди не потрапляють, тільки ручні дії.");
        unsub = o.markNow.subscribe(() => {
            if (!o.markNow.value) return;
            o.markNow.value = false;
            mark();
        });
        o.markKey.listener = mark;
    });
    ctx.onDisable(() => {
        unsub();
        unsub = () => {};
        o.markKey.listener = undefined;
    });
});
