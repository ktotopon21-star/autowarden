// ==UserScript==
// @name         AutoWarden
// @version      10.6.0
// @description  AutoWarden: умный автолут сундуков города вардена для ProtoHax
// @author       Lunex_mcpe
// @license      MIT
// ==/UserScript==
import { defineModule, EntityCreature, EntityNetworkPlayer, moduleManager, utils, SprintIntent, nbt } from '@protohax/userscript';
import { render, h } from 'preact';

// Карта проходимости вокруг сундуков. Нужна, чтобы знать НАСТОЯЩУЮ длину пути
// между сундуками (через лестницы, стены и этажи), а не расстояние по прямой.
// Строится по кусочкам за несколько тиков, чтобы не подвешивать игру.
// Коды клеток
const C_UNKNOWN = -1; // чанк не загружен
const C_AIR = 0; // без коллизии
// 1..11 — высота коллизии в десятых долях блока
const C_FENCE = 12; // забор/стена (выше 1.1) — не перешагнуть
const C_STAIRS = 13; // ступенька — на неё заходят без прыжка
const C_CLIMB = 20; // лестница, лианы, строительные леса
const C_WATER = 21;
const C_DANGER = 30; // лава, огонь, магма и т.п.
const codeCache = new Map();
let avoidSculk = true;
/** Считать скалк-сенсоры и крикуны опасными (не наступать). */ function setAvoidSculk(v) {
    if (v === avoidSculk) return;
    avoidSculk = v;
    codeCache.clear();
}
function blockCode(b) {
    const cached = codeCache.get(b.runtimeId);
    if (cached !== undefined) return cached;
    let code;
    const n = b.name;
    if (b.isAir) code = C_AIR;
    else if (/lava|fire|magma|cactus|sweet_berry|powder_snow|wither_rose|campfire/.test(n)) code = C_DANGER;
    else if (avoidSculk && /sculk_sensor|sculk_shrieker/.test(n)) code = C_DANGER;
    else if (/ladder|vine|scaffolding/.test(n)) code = C_CLIMB;
    else if (/water|bubble_column/.test(n)) code = C_WATER;
    else if (/stairs/.test(n)) code = C_STAIRS;
    else {
        let top = 0;
        try {
            for (const bb of b.meta.collisionShape)top = Math.max(top, bb.max.y);
        } catch  {
            top = 1;
        }
        if (top <= 0.01) code = C_AIR;
        else if (top > 1.1) code = C_FENCE;
        else code = Math.max(1, Math.min(11, Math.round(top * 10)));
    }
    codeCache.set(b.runtimeId, code);
    return code;
}
const passable = (c)=>c === C_AIR || c === C_CLIMB || c === C_WATER;
const support = (c)=>c >= 9 && c <= 11 || c === C_STAIRS;
// Поля расстояний пакуются по 2 байта на клетку: 1/4 блока на единицу (до 16383 блоков).
// Так карта на десятки сундуков занимает мегабайты, а не сотни: раньше на каждый сундук
// держался свой Float32Array на все клетки (и второй такой же набор — под «видимость таймера»).
const DF_SCALE = 4;
const DF_MAX = 65535;
// Жёсткие пределы, чтобы карта не съела память на телефоне.
const MAX_GRID_VOXELS = 6500000; // больше — работаем по прямой, без карты
const FIELD_MEMORY = 20 * 1024 * 1024; // байт под поля расстояний (по запросу, с вытеснением)
const VIEW_MEMORY = 16 * 1024 * 1024; // байт под поля «видимости таймера» (нужны для «подсмотра»)
class NavGrid {
    /**
     * los — открывать только «в прямой видимости»: тогда клетки, откуда сундук закрыт
     * стеной, в зону открытия не попадают (иначе — открываем сквозь стены).
     */ constructor(session, chests, reach, view = 0, los = false){
        this.session = session;
        this.chests = chests;
        this.reach = reach;
        this.view = view;
        this.los = los;
        this.ready = false;
        this.progress = 0; // 0..1 для HUD
        this.ox = 0;
        this.oy = 0;
        this.oz = 0;
        this.sx = 0;
        this.sy = 0;
        this.sz = 0;
        this.codes = new Int8Array(0);
        this.cellOf = new Int32Array(0); // объём -> индекс клетки + 1
        this.cellV = new Int32Array(0); // клетка -> индекс объёма
        this.floorY = new Float32Array(0); // клетка -> высота пола
        this.nCells = 0;
        this.fields = [];
        this.sources = [];
        this.pairs = new Float32Array(0);
        this.phase = "scan";
        // «зона видимости таймера»: клетки, откуда уже видно, есть ли над сундуком таймер
        this.viewSources = [];
        this.vfields = [];
        this.viewReady = false;
        this.scanPos = 0;
        this.fieldIdx = 0;
        this.dj = null;
        this.unknownColumns = 0;
        this.builtAt = 0;
        let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity, z0 = Infinity, z1 = -Infinity;
        for (const c of chests){
            x0 = Math.min(x0, c.x);
            x1 = Math.max(x1, c.x);
            y0 = Math.min(y0, c.y);
            y1 = Math.max(y1, c.y);
            z0 = Math.min(z0, c.z);
            z1 = Math.max(z1, c.z);
        }
        if (!chests.length) {
            this.phase = "done";
            return;
        }
        const PAD = 18, PADY = 10;
        this.ox = x0 - PAD;
        this.oy = y0 - PADY;
        this.oz = z0 - PAD;
        this.sx = x1 - x0 + 2 * PAD + 1;
        this.sy = y1 - y0 + 2 * PADY + 1;
        this.sz = z1 - z0 + 2 * PAD + 1;
        const vol = this.sx * this.sy * this.sz;
        this.codes = new Int8Array(vol);
        this.cellOf = new Int32Array(vol);
    }
    vIdx(x, y, z) {
        const lx = x - this.ox, ly = y - this.oy, lz = z - this.oz;
        if (lx < 0 || ly < 0 || lz < 0 || lx >= this.sx || ly >= this.sy || lz >= this.sz) return -1;
        return (ly * this.sz + lz) * this.sx + lx;
    }
    code(x, y, z) {
        const v = this.vIdx(x, y, z);
        return v < 0 ? C_UNKNOWN : this.codes[v];
    }
    cell(x, y, z) {
        const v = this.vIdx(x, y, z);
        return v < 0 ? -1 : this.cellOf[v] - 1;
    }
    /** Делаем кусок работы. Возвращает true, когда всё готово. */ step(budget) {
        if (this.phase === "done") return true;
        if (this.phase === "scan") this.scan(budget);
        else if (this.phase === "cells") this.buildCells();
        else if (this.phase === "fields" || this.phase === "vfields") this.buildFields(budget);
        return this.ready;
    }
    scan(budget) {
        const level = this.session.levelState;
        const vol = this.codes.length;
        const end = Math.min(vol, this.scanPos + budget);
        let lastChunk = "", chunkOk = false;
        for(let v = this.scanPos; v < end; v++){
            const lx = v % this.sx, rest = (v - lx) / this.sx, lz = rest % this.sz, ly = (rest - lz) / this.sz;
            const x = lx + this.ox, y = ly + this.oy, z = lz + this.oz;
            const ck = `${x >> 4},${z >> 4}`;
            if (ck !== lastChunk) {
                lastChunk = ck;
                chunkOk = !!level.getChunk(x >> 4, z >> 4);
            }
            if (!chunkOk) {
                this.codes[v] = C_UNKNOWN;
                continue;
            }
            try {
                this.codes[v] = blockCode(level.getBlock(x, y, z));
            } catch  {
                this.codes[v] = C_UNKNOWN;
            }
        }
        this.scanPos = end;
        this.progress = 0.5 * end / vol;
        if (end >= vol) this.phase = "cells";
    }
    standFloor(x, y, z) {
        const c0 = this.code(x, y, z), c1 = this.code(x, y + 1, z);
        if (c0 === C_UNKNOWN || c0 === C_DANGER || c0 === C_FENCE || !passable(c1)) return NaN;
        if (c0 === C_CLIMB || c0 === C_WATER) return y;
        if (c0 === C_AIR) {
            const cb = this.code(x, y - 1, z);
            return support(cb) ? y : NaN;
        }
        if (c0 >= 1 && c0 <= 6) {
            // плита/ковёр/сенсор — стоим на нём, голове нужен ещё блок
            return passable(this.code(x, y + 2, z)) ? y + c0 / 10 : NaN;
        }
        return NaN;
    }
    buildCells() {
        const cv = [], fl = [];
        let unknown = 0;
        for(let ly = 1; ly < this.sy - 2; ly++){
            for(let lz = 0; lz < this.sz; lz++){
                for(let lx = 0; lx < this.sx; lx++){
                    const x = lx + this.ox, y = ly + this.oy, z = lz + this.oz;
                    const v = (ly * this.sz + lz) * this.sx + lx;
                    if (this.codes[v] === C_UNKNOWN) {
                        unknown++;
                        continue;
                    }
                    const f = this.standFloor(x, y, z);
                    if (Number.isNaN(f)) continue;
                    this.cellOf[v] = cv.length + 1;
                    cv.push(v);
                    fl.push(f);
                }
            }
        }
        this.unknownColumns = Math.round(unknown / Math.max(1, this.sy));
        this.cellV = Int32Array.from(cv);
        this.floorY = Float32Array.from(fl);
        this.nCells = cv.length;
        // клетки, с которых можно открыть каждый сундук (и откуда виден его таймер)
        const zone = (c, r, needLos = false)=>{
            const out = [];
            const cx = c.x + 0.5, cy = c.y + 0.5, cz = c.z + 0.5;
            const R = Math.ceil(r) + 1;
            for(let y = c.y - R - 2; y <= c.y + R; y++)for(let z = c.z - R; z <= c.z + R; z++)for(let x = c.x - R; x <= c.x + R; x++){
                const i = this.cell(x, y, z);
                if (i < 0) continue;
                const ey = this.floorY[i] + 1.62;
                if (Math.hypot(x + 0.5 - cx, ey - cy, z + 0.5 - cz) > r) continue;
                if (needLos && !this.clearLine(x + 0.5, ey, z + 0.5, c)) continue;
                out.push(i);
            }
            return out;
        };
        this.sources = this.chests.map((c)=>zone(c, this.reach, this.los));
        this.viewSources = this.view > this.reach + 2 ? this.chests.map((c)=>zone(c, this.view)) : [];
        this.phase = "fields";
        this.fieldIdx = 0;
        this.progress = 0.55;
    }
    xyz(i) {
        const v = this.cellV[i];
        const lx = v % this.sx, rest = (v - lx) / this.sx, lz = rest % this.sz, ly = (rest - lz) / this.sz;
        return [
            lx + this.ox,
            ly + this.oy,
            lz + this.oz
        ];
    }
    /** Цена перехода из клетки a в соседнюю b (в "блоках бега"), Infinity — нельзя. */ edge(a, b) {
        const [xa, ya, za] = this.xyz(a);
        const [xb, yb, zb] = this.xyz(b);
        const ca = this.code(xa, ya, za);
        if (xa === xb && za === zb) {
            if (yb === ya + 1) return ca === C_CLIMB || ca === C_WATER ? 2.3 : Infinity;
            if (yb === ya - 1) {
                const cb = this.code(xb, yb, zb);
                return cb === C_CLIMB || cb === C_WATER ? 1.6 : Infinity;
            }
            return Infinity;
        }
        const water = ca === C_WATER || this.code(xb, yb, zb) === C_WATER ? 2 : 1;
        const df = this.floorY[b] - this.floorY[a];
        if (xa !== xb && za !== zb) {
            // по диагонали — только по ровному и если углы свободны
            if (yb !== ya || Math.abs(df) > 0.6) return Infinity;
            if (!passable(this.code(xb, ya, za)) || !passable(this.code(xb, ya + 1, za)) || !passable(this.code(xa, ya, zb)) || !passable(this.code(xa, ya + 1, zb))) return Infinity;
            return 1.414 * water;
        }
        if (df > 1.3) return Infinity;
        if (df > 0.6) {
            if (!passable(this.code(xa, ya + 2, za))) return Infinity;
            const stairs = this.code(xb, yb - 1, zb) === C_STAIRS || this.code(xb, yb, zb) === C_STAIRS;
            return stairs ? 1.25 : 2.0;
        }
        if (df >= -0.6) {
            if (yb > ya && !passable(this.code(xa, ya + 2, za))) return Infinity;
            if (yb < ya && !passable(this.code(xb, yb + 2, zb))) return Infinity;
            return water;
        }
        if (df < -3.6) return Infinity;
        // падение: столб над целевой клеткой должен быть свободен до уровня головы
        for(let yy = yb + 1; yy <= ya + 1; yy++)if (!passable(this.code(xb, yy, zb))) return Infinity;
        return 1 + 0.25 * -df;
    }
    /** Перебираем соседей клетки. reverse — рёбра "в i" (нужно для пути ДО сундука). */ adj(i, reverse, cb) {
        const [x, y, z] = this.xyz(i);
        const visit = (j)=>{
            if (j < 0) return;
            const c = reverse ? this.edge(j, i) : this.edge(i, j);
            if (c < Infinity) cb(j, c);
        };
        visit(this.cell(x, y + 1, z));
        visit(this.cell(x, y - 1, z));
        for(let d = 0; d < 8; d++){
            const nx = x + DIRS[d][0], nz = z + DIRS[d][1];
            if (d >= 4) {
                visit(this.cell(nx, y, nz));
                continue;
            }
            for(let dy = -4; dy <= 2; dy++)visit(this.cell(nx, y + dy, nz));
            if (reverse) {
                visit(this.cell(nx, y + 3, nz));
                visit(this.cell(nx, y + 4, nz));
            }
        }
    }
    buildFields(budget) {
        const n = this.chests.length;
        const view = this.phase === "vfields";
        const srcs = view ? this.viewSources : this.sources;
        const out = view ? this.vfields : this.fields;
        while(budget > 0 && this.fieldIdx < n){
            if (!this.dj) {
                const dist = new Float32Array(this.nCells).fill(Infinity);
                const heap = [];
                for (const s of srcs[this.fieldIdx]){
                    dist[s] = 0;
                    heapPush(heap, dist, s);
                }
                this.dj = {
                    dist,
                    heap
                };
            }
            const { dist, heap } = this.dj;
            while(heap.length && budget-- > 0){
                const i = heapPop(heap, dist);
                const di = dist[i];
                // идём по обратным рёбрам: получаем цену пути ОТ любой клетки ДО сундука
                this.adj(i, true, (j, cost)=>{
                    const nd = di + cost;
                    if (nd < dist[j]) {
                        dist[j] = nd;
                        heapPush(heap, dist, j);
                    }
                });
            }
            if (!heap.length) {
                out[this.fieldIdx] = dist;
                this.dj = null;
                this.fieldIdx++;
                if (!view) this.progress = 0.55 + 0.45 * this.fieldIdx / n;
            }
        }
        if (view) {
            if (this.fieldIdx >= n) {
                this.phase = "done";
                this.viewReady = true;
            }
            return;
        }
        if (this.fieldIdx >= n) {
            this.pairs = new Float32Array(n * n).fill(Infinity);
            for(let a = 0; a < n; a++)for(let b = 0; b < n; b++){
                if (a === b) {
                    this.pairs[a * n + b] = 0;
                    continue;
                }
                let best = Infinity;
                for (const s of this.sources[a])best = Math.min(best, this.fields[b][s]);
                this.pairs[a * n + b] = best;
            }
            this.phase = this.viewSources.length ? "vfields" : "done";
            this.fieldIdx = 0;
            this.ready = true;
            this.progress = 1;
            this.builtAt = Date.now();
        }
    }
    /** Длина пути (в блоках) от сундука a до зоны открытия сундука b. */ pair(a, b) {
        if (!this.ready) return Infinity;
        const n=this.chests.length;
        return a>=0 && a<n && b>=0 && b<n ? this.pairs[a*n+b] : Infinity;
    }
    /** Есть ли вообще клетки, откуда можно открыть сундук. */ hasSources(i) {
        return (this.sources[i]?.length ?? 0) > 0;
    }
    /** Клетка, на которой стоит игрок (или ближайшая к нему). */ playerCell(p) {
        const bx = Math.floor(p.x), by = Math.floor(p.y + 0.05), bz = Math.floor(p.z);
        for (const dy of [
            0,
            -1,
            1,
            -2
        ])for (const [dx, dz] of NEAR){
            const i = this.cell(bx + dx, by + dy, bz + dz);
            if (i >= 0) return i;
        }
        return -1;
    }
    /** Длина пути от позиции игрока до зоны открытия сундука b. */ fromPlayer(p, b) {
        if (!this.ready) return Infinity;
        const i = this.playerCell(p);
        if (i < 0) return Infinity;
        return this.fields[b]?.[i] ?? Infinity;
    }
    /** Идём по карте «вниз по полю» f, пока stop(i) не станет true. Возвращает клетку или -1. */ follow(f, i, stop) {
        for(let k = 0; k < 4000; k++){
            if (stop(i)) return i;
            if (!(f[i] < Infinity) || f[i] === 0) return stop(i) ? i : -1;
            let best = -1, bestV = Infinity;
            this.adj(i, false, (j, cost)=>{
                const v = cost + f[j];
                if (f[j] < f[i] && v < bestV) {
                    bestV = v;
                    best = j;
                }
            });
            if (best < 0) return -1;
            i = best;
        }
        return -1;
    }
    /**
     * Стоит ли сначала «подсмотреть» таймер сундука b (подойти на дальность видимости
     * самым коротким путём), а не бежать сразу к месту, откуда его можно открыть.
     * P — путь до зоны видимости кратчайшим путём, D — путь до сундука,
     * A — сколько по пути к сундуку пройдём, пока таймер станет виден,
     * Q — путь от точки «подсмотра» до сундука (если он всё-таки готов).
     */ peekInfo(p, b) {
        if (!this.viewReady) return null;
        const f = this.fields[b], vf = this.vfields[b];
        const i = this.playerCell(p);
        if (!f || !vf || i < 0) return null;
        const D = f[i], P = vf[i];
        if (!(D < Infinity) || !(P < Infinity) || P === 0) return null;
        const k = this.follow(vf, i, (j)=>vf[j] === 0);
        const e = this.follow(f, i, (j)=>vf[j] === 0);
        if (k < 0 || e < 0) return null;
        const Q = f[k];
        if (!(Q < Infinity)) return null;
        return {
            P,
            D,
            A: D - f[e],
            Q
        };
    }
    /** Луч от глаз до центра сундука не упирается в блоки (сам сундук не считается). */ clearLine(x0, y0, z0, c) {
        const x1 = c.x + 0.5, y1 = c.y + 0.5, z1 = c.z + 0.5;
        const L = Math.hypot(x1 - x0, y1 - y0, z1 - z0);
        const n = Math.max(1, Math.ceil(L / 0.2));
        for(let k = 1; k < n; k++){
            const t = k / n;
            const px = x0 + (x1 - x0) * t, py = y0 + (y1 - y0) * t, pz = z0 + (z1 - z0) * t;
            const bx = Math.floor(px), by = Math.floor(py), bz = Math.floor(pz);
            if (bx === c.x && by === c.y && bz === c.z) continue;
            const code = this.code(bx, by, bz);
            if (code === C_FENCE || code === C_STAIRS) return false;
            if (code >= 1 && code <= 11 && py - by < code / 10) return false;
        }
        return true;
    }
    /** Клетки, с которых можно открыть сундук b: x, y — блок ног, floor — высота пола. */ zoneCells(b) {
        if (!this.ready) return [];
        return (this.sources[b] ?? []).map((i)=>{
            const [x, y, z] = this.xyz(i);
            return {
                x,
                y,
                z,
                floor: this.floorY[i]
            };
        });
    }
    /** Ближайшая по дороге клетка зоны открытия сундука b (куда приведёт карта). */ nearestZoneCell(p, b) {
        if (!this.ready) return null;
        const f = this.fields[b];
        const i = this.playerCell(p);
        if (!f || i < 0 || !(f[i] < Infinity)) return null;
        const k = this.follow(f, i, (j)=>f[j] === 0);
        if (k < 0) return null;
        const [x, y, z] = this.xyz(k);
        return {
            x,
            y,
            z,
            floor: this.floorY[k]
        };
    }
    /** Высота пола клетки под точкой (NaN — не на карте). */ floorAt(x, y, z) {
        const i = this.cell(x, y, z);
        return i < 0 ? NaN : this.floorY[i];
    }
    /**
     * Следующий шаг по карте от позиции игрока к зоне открытия сундука b —
     * для своего обхода, когда Baritone застрял (скалк-сенсоры, плиты и т.п.).
     * jump — шаг вверх выше автоподъёма, climb — лестница/вода вверх.
     */ stepToward(p, b) {
        if (!this.ready) return null;
        const f = this.fields[b];
        const i = this.playerCell(p);
        if (!f || i < 0 || !(f[i] < Infinity)) return null;
        const [xa, ya, za] = this.xyz(i);
        if (f[i] === 0) return {
            x: xa + 0.5,
            y: this.floorY[i],
            z: za + 0.5,
            jump: false,
            climb: false,
            left: 0
        };
        let best = -1, bestV = Infinity;
        this.adj(i, false, (j, cost)=>{
            const v = cost + f[j];
            if (f[j] < f[i] && v < bestV) {
                bestV = v;
                best = j;
            }
        });
        if (best < 0) return null;
        const [x, y, z] = this.xyz(best);
        const ca = this.code(xa, ya, za), cb = this.code(x, y, z);
        const climb = y > ya && (ca === C_CLIMB || ca === C_WATER || cb === C_CLIMB || cb === C_WATER);
        const jump = !climb && this.floorY[best] - this.floorY[i] > 0.55;
        return {
            x: x + 0.5,
            y: this.floorY[best],
            z: z + 0.5,
            jump,
            climb,
            left: f[best]
        };
    }
}
const DIRS = [
    [
        1,
        0
    ],
    [
        -1,
        0
    ],
    [
        0,
        1
    ],
    [
        0,
        -1
    ],
    [
        1,
        1
    ],
    [
        1,
        -1
    ],
    [
        -1,
        1
    ],
    [
        -1,
        -1
    ]
];
const NEAR = [
    [
        0,
        0
    ],
    [
        1,
        0
    ],
    [
        -1,
        0
    ],
    [
        0,
        1
    ],
    [
        0,
        -1
    ],
    [
        1,
        1
    ],
    [
        -1,
        -1
    ],
    [
        1,
        -1
    ],
    [
        -1,
        1
    ]
];
function heapPush(h, d, i) {
    h.push(i);
    let k = h.length - 1;
    while(k > 0){
        const p = k - 1 >> 1;
        if (d[h[p]] <= d[h[k]]) break;
        [h[p], h[k]] = [
            h[k],
            h[p]
        ];
        k = p;
    }
}
function heapPop(h, d) {
    const top = h[0];
    const last = h.pop();
    if (h.length) {
        h[0] = last;
        let k = 0;
        for(;;){
            const l = 2 * k + 1, r = l + 1;
            let m = k;
            if (l < h.length && d[h[l]] < d[h[m]]) m = l;
            if (r < h.length && d[h[r]] < d[h[m]]) m = r;
            if (m === k) break;
            [h[m], h[k]] = [
                h[k],
                h[m]
            ];
            k = m;
        }
    }
    return top;
}

// Названия предметов для фильтров лута. В игре у предмета есть только id
// (minecraft:arrow), а игрок пишет «стрела», «алмаз», «починка». Поэтому для
// каждого предмета собираем строку: id, id с пробелами, русское название (как в
// игре, иногда с вариантами), своё имя предмета (переименован / плагин сервера),
// эффект зелья и зачарования. Фильтр — часть этой строки.
// id без «minecraft:» = русское название (через «/» — варианты перевода)
const RU_RAW = `diamond=алмаз|emerald=изумруд|gold_ingot=золотой слиток|gold_nugget=золотой самородок|iron_ingot=железный слиток
|iron_nugget=железный самородок|copper_ingot=медный слиток|netherite_ingot=незеритовый слиток|netherite_scrap=незеритовый лом/обломок незерита
|ancient_debris=древние обломки|coal=уголь|charcoal=древесный уголь|lapis_lazuli=лазурит|redstone=редстоун/красная пыль|quartz=кварц незера
|amethyst_shard=осколок аметиста|echo_shard=осколок эха|disc_fragment_5=фрагмент пластинки|enchanted_book=зачарованная книга|book=книга
|writable_book=книга и перо|paper=бумага|experience_bottle=пузырёк опыта/бутылочка опыта/опыт|golden_apple=золотое яблоко
|enchanted_golden_apple=зачарованное золотое яблоко/чарка|appleenchanted=зачарованное золотое яблоко/чарка|apple=яблоко|golden_carrot=золотая морковь
|carrot=морковь|potato=картофель/картошка|baked_potato=печёный картофель|poisonous_potato=ядовитый картофель|bread=хлеб
|cooked_beef=стейк/жареная говядина|beef=сырая говядина|cooked_porkchop=жареная свинина|porkchop=сырая свинина|cooked_chicken=жареная курица
|chicken=сырая курица|cooked_mutton=жареная баранина|mutton=сырая баранина|cooked_rabbit=жареная крольчатина|rabbit=сырая крольчатина
|cooked_cod=жареная треска|cod=сырая треска|cooked_salmon=жареный лосось|salmon=сырой лосось|pumpkin_pie=тыквенный пирог|cookie=печенье
|melon_slice=ломтик арбуза|sweet_berries=сладкие ягоды|glow_berries=светящиеся ягоды|dried_kelp=сушёная ламинария|beetroot=свёкла
|beetroot_soup=свекольный суп|mushroom_stew=грибной суп|rabbit_stew=рагу из кролика|suspicious_stew=подозрительное рагу|honey_bottle=бутылочка мёда
|chorus_fruit=плод коруса|rotten_flesh=гнилая плоть|spider_eye=паучий глаз|totem_of_undying=тотем бессмертия|totem=тотем бессмертия|elytra=элитры
|shulker_shell=панцирь шалкера|shulker_box=шалкеровый ящик|undyed_shulker_box=шалкеровый ящик|ender_pearl=жемчуг края/эндер-жемчуг/эндер жемчуг
|ender_eye=око края|blaze_rod=стержень ифрита/огненный стержень|blaze_powder=порошок ифрита/огненный порошок|ghast_tear=слеза гаста
|nether_star=звезда незера|name_tag=бирка|saddle=седло|lead=поводок|compass=компас|recovery_compass=компас восстановления|clock=часы
|map=карта|empty_map=пустая карта|filled_map=карта|sculk_catalyst=скалковый катализатор|sculk_sensor=скалковый сенсор
|calibrated_sculk_sensor=калиброванный скалковый сенсор|sculk_shrieker=скалковый крикун|sculk_vein=скалковые жилы|sculk=скалк|candle=свеча
|snowball=снежок|arrow=стрела|tipped_arrow=стрела с эффектом|spectral_arrow=спектральная стрела|bow=лук|crossbow=арбалет|trident=трезубец
|mace=булава|shield=щит|fishing_rod=удочка|flint_and_steel=огниво|shears=ножницы|bucket=ведро|water_bucket=ведро воды|lava_bucket=ведро лавы
|milk_bucket=ведро молока|potion=зелье|splash_potion=взрывное зелье|lingering_potion=оседающее зелье|glass_bottle=пустой пузырёк/стеклянная бутылка
|string=нить|stick=палка|bone=кость|bone_meal=костная мука|gunpowder=порох|tnt=динамит|slime_ball=слизь/сгусток слизи|leather=кожа|feather=перо
|flint=кремень|wheat=пшеница|wheat_seeds=семена пшеницы|pumpkin_seeds=семена тыквы|melon_seeds=семена арбуза|beetroot_seeds=семена свёклы
|sugar=сахар|sugar_cane=сахарный тростник|egg=яйцо|ink_sac=чернильный мешок|glow_ink_sac=светящийся чернильный мешок|web=паутина|cobweb=паутина
|obsidian=обсидиан|crying_obsidian=плачущий обсидиан|diamond_block=алмазный блок|emerald_block=изумрудный блок|gold_block=золотой блок
|iron_block=железный блок|netherite_block=незеритовый блок|lapis_block=лазуритовый блок|redstone_block=блок редстоуна|coal_block=угольный блок
|amethyst_block=аметистовый блок|beacon=маяк|conduit=проводник|heart_of_the_sea=сердце моря|nautilus_shell=раковина наутилуса
|dragon_breath=драконье дыхание|dragon_egg=яйцо дракона|end_crystal=кристалл края|firework_rocket=фейерверк/ракета|goat_horn=козий рог
|spyglass=подзорная труба|brush=кисть|trial_key=ключ испытаний|ominous_trial_key=зловещий ключ испытаний|heavy_core=тяжёлое ядро
|breeze_rod=стержень вихря|wind_charge=заряд ветра|turtle_helmet=черепаший панцирь|carrot_on_a_stick=удочка с морковкой|bundle=мешок
|leather_helmet=кожаная шапка|leather_chestplate=кожаная куртка/кожаная туника|leather_leggings=кожаные штаны|experience=опыт
|anvil=наковальня|enchanting_table=стол зачарований|ender_chest=эндер-сундук/сундук края|chest=сундук|barrel=бочка|torch=факел
|lantern=фонарь|soul_lantern=фонарь душ|ladder=лестница|iron_bars=железная решётка|chain=цепь|wool=шерсть|glass=стекло|cake=торт
|honeycomb=соты|scute=щиток|armadillo_scute=щиток броненосца|wolf_armor=волчья броня|rabbit_foot=кроличья лапка|rabbit_hide=кроличья шкурка
|phantom_membrane=мембрана фантома|prismarine_shard=осколок призмарина|prismarine_crystals=кристаллы призмарина|magma_cream=магмовый крем/сгусток магмы
|fermented_spider_eye=приготовленный паучий глаз|glistering_melon_slice=сверкающий ломтик арбуза|nether_wart=адский нарост|glowstone_dust=светопыль`;
const RU = new Map();
for (const part of RU_RAW.split("|")){
    const k = part.indexOf("=");
    if (k > 0) RU.set(part.slice(0, k).trim(), part.slice(k + 1).trim().replace(/\//g, " / "));
}
// материал → прилагательное (м., ж., мн.)
const MAT = {
    diamond: [
        "алмазный",
        "алмазная",
        "алмазные"
    ],
    netherite: [
        "незеритовый",
        "незеритовая",
        "незеритовые"
    ],
    iron: [
        "железный",
        "железная",
        "железные"
    ],
    golden: [
        "золотой",
        "золотая",
        "золотые"
    ],
    gold: [
        "золотой",
        "золотая",
        "золотые"
    ],
    stone: [
        "каменный",
        "каменная",
        "каменные"
    ],
    wooden: [
        "деревянный",
        "деревянная",
        "деревянные"
    ],
    chainmail: [
        "кольчужный",
        "кольчужная",
        "кольчужные"
    ],
    leather: [
        "кожаный",
        "кожаная",
        "кожаные"
    ],
    copper: [
        "медный",
        "медная",
        "медные"
    ]
};
// вещь → название и род (0 м., 1 ж., 2 мн.)
const TOOL = {
    sword: [
        "меч",
        0
    ],
    pickaxe: [
        "кирка",
        1
    ],
    axe: [
        "топор",
        0
    ],
    shovel: [
        "лопата",
        1
    ],
    hoe: [
        "мотыга",
        1
    ],
    helmet: [
        "шлем",
        0
    ],
    chestplate: [
        "нагрудник",
        0
    ],
    leggings: [
        "поножи",
        2
    ],
    boots: [
        "ботинки",
        2
    ],
    horse_armor: [
        "конская броня",
        1
    ]
};
// зелья Bedrock: номер (metadata) → эффект (рус. / англ.)
const POT = [
    [
        0,
        0,
        "вода бутылочка воды",
        "water"
    ],
    [
        1,
        3,
        "обычное густое",
        "mundane thick"
    ],
    [
        4,
        4,
        "грубое неуклюжее",
        "awkward"
    ],
    [
        5,
        6,
        "ночного зрения",
        "night_vision"
    ],
    [
        7,
        8,
        "невидимости",
        "invisibility"
    ],
    [
        9,
        11,
        "прыгучести прыжка",
        "leaping"
    ],
    [
        12,
        13,
        "огнестойкости",
        "fire_resistance"
    ],
    [
        14,
        16,
        "скорости стремительности",
        "swiftness speed"
    ],
    [
        17,
        18,
        "замедления медлительности",
        "slowness"
    ],
    [
        19,
        20,
        "подводного дыхания",
        "water_breathing"
    ],
    [
        21,
        22,
        "лечения исцеления",
        "healing"
    ],
    [
        23,
        24,
        "урона вреда",
        "harming"
    ],
    [
        25,
        27,
        "отравления яда",
        "poison"
    ],
    [
        28,
        30,
        "регенерации",
        "regeneration"
    ],
    [
        31,
        33,
        "силы",
        "strength"
    ],
    [
        34,
        35,
        "слабости",
        "weakness"
    ],
    [
        36,
        36,
        "иссушения разложения",
        "decay wither"
    ],
    [
        37,
        39,
        "черепашьей мощи",
        "turtle_master"
    ],
    [
        40,
        41,
        "плавного падения медленного падения",
        "slow_falling"
    ],
    [
        42,
        42,
        "замедления медлительности",
        "slowness"
    ],
    [
        43,
        43,
        "ветра",
        "wind_charged"
    ],
    [
        44,
        44,
        "плетения",
        "weaving"
    ],
    [
        45,
        45,
        "слизистости",
        "oozing"
    ],
    [
        46,
        46,
        "заражения",
        "infested"
    ]
];
const potionName = (meta)=>{
    for (const [a, b, ru, en] of POT)if (meta >= a && meta <= b) return `${ru} ${en}`;
    return "";
};
// зачарования Bedrock: id → рус. и англ.
const ENCH = ("защита protection|огнеупорность fire_protection|невесомость feather_falling|взрывоустойчивость blast_protection|" + "защита от снарядов projectile_protection|шипы thorns|подводное дыхание respiration|подводная ходьба depth_strider|" + "подводник aqua_affinity|острота sharpness|небесная кара smite|бич членистоногих bane_of_arthropods|отдача knockback|" + "заговор огня fire_aspect|добыча looting|эффективность efficiency|шёлковое касание шелковое касание silk_touch|прочность unbreaking|" + "удача fortune|сила power|откидывание punch|горящая стрела flame|бесконечность infinity|морская удача luck_of_the_sea|" + "приманка lure|ледоход frost_walker|починка mending|проклятие несъёмности binding|проклятие утраты vanishing|пронзатель impaling|" + "тягун riptide|верность loyalty|громовержец channeling|тройной выстрел multishot|пронзающая стрела piercing|быстрая перезарядка quick_charge|" + "скорость души soul_speed|быстрое подкрадывание swift_sneak|порыв ветра wind_burst|плотность density|пробитие breach").split("|");
const cache = new Map();
/** Русское название по id (или ""). */ function ruName(id, meta) {
    const direct = RU.get(id);
    const out = direct ? [
        direct
    ] : [];
    const m = id.match(/^(diamond|netherite|iron|golden|gold|stone|wooden|chainmail|leather|copper)_(sword|pickaxe|axe|shovel|hoe|helmet|chestplate|leggings|boots|horse_armor)$/);
    if (m) {
        const [noun, g] = TOOL[m[2]];
        out.push(`${MAT[m[1]][g]} ${noun}`);
    }
    if (id.startsWith("music_disc")) out.push("пластинка");
    if (id.endsWith("shulker_box")) out.push("шалкеровый ящик");
    if (id.endsWith("_candle")) out.push("свеча");
    if (id.endsWith("_dye")) out.push("краситель");
    if (id.endsWith("spawn_egg")) out.push("яйцо призыва");
    if (id.endsWith("smithing_template")) out.push(id.startsWith("netherite_upgrade") ? "кузнечный шаблон незеритовое улучшение" : "кузнечный шаблон отделка брони");
    if (id.endsWith("pottery_sherd")) out.push("черепок");
    if (id.endsWith("banner_pattern")) out.push("узор флага");
    if (id.endsWith("_wool")) out.push("шерсть");
    if (id.endsWith("_log") || id.endsWith("_wood")) out.push("бревно древесина");
    if (id.endsWith("_planks")) out.push("доски");
    if (id === "potion" || id === "splash_potion" || id === "lingering_potion") out.push(potionName(meta));
    if (id === "tipped_arrow" && meta > 0) out.push(potionName(meta - 1));
    return out.join(" ");
}
/** Строка, в которой ищем слова фильтра (всё в нижнем регистре, «ё» → «е»). */ function itemSearchText(it) {
    const full = it.definition.name;
    const id = full.replace(/^minecraft:/, "");
    let nbtKey = "";
    try {
        nbtKey = String(it.nbtHash ?? "");
    } catch  {}
    const key = `${full}:${it.metadata}:${nbtKey}`;
    const hit = cache.get(key);
    if (hit !== undefined) return hit;
    const parts = [
        full,
        id,
        id.replace(/_/g, " "),
        ruName(id, it.metadata)
    ];
    try {
        const nbt = it.simplifiedNbt;
        const nm = nbt?.display?.Name;
        if (typeof nm === "string" && nm) parts.push(nm.replace(/§./g, ""));
        const ench = Array.isArray(nbt?.ench) ? nbt.ench : [];
        for (const e of ench){
            const n = ENCH[e.id];
            if (n) parts.push(n);
        }
        // зачарованные книги хранят чары в StoredEnchantments
        const st = nbt?.StoredEnchantments;
        if (Array.isArray(st)) for (const e of st){
            const n = typeof e?.id === "number" ? ENCH[e.id] : "";
            if (n) parts.push(n);
        }
    } catch  {}
    const text = parts.join(" | ").toLowerCase().replace(/ё/g, "е");
    if (cache.size > 2000) cache.clear();
    cache.set(key, text);
    return text;
}
/** Есть ли в предмете хоть одно слово из списка. Слово в кавычках — только целым словом. */ function itemMatches(it, words) {
    if (!words.length) return null;
    const t = itemSearchText(it);
    let tokens = null;
    for (const raw of words){
        let w = raw.trim().toLowerCase().replace(/ё/g, "е");
        if (!w) continue;
        const q = w.match(/^["«'](.+)["»']$/);
        if (q) {
            tokens ??= t.split(/[^0-9a-z_\u0400-\u04ff]+/).filter(Boolean);
            if (tokens.includes(q[1])) return raw;
            continue;
        }
        if (t.includes(w)) return raw;
        // «golden apple» → «golden_apple»
        w = w.replace(/\s+/g, "_");
        if (t.includes(w)) return raw;
    }
    return null;
}
/** Короткое имя для сообщений: своё имя предмета или русское название, иначе id. */ function itemLabel(it) {
    try {
        const nm = it.simplifiedNbt?.display?.Name;
        if (typeof nm === "string" && nm.trim()) return nm.replace(/§./g, "").trim();
    } catch  {}
    const id = it.definition.name.replace(/^minecraft:/, "");
    const ru = ruName(id, it.metadata).split(" / ")[0];
    return ru || id;
}

// AutoWarden — бегает между сундуками города вардена, лутает восстановленные,
// запоминает таймеры остальных и строит самый быстрый маршрут.
//
//   1. Каждый сундук из настроек ищем в мире (координаты могут быть записаны с
//      погрешностью по высоте — проверяем блок и ниже). В режиме «Авто поиск»
//      список не нужен: скрипт сам находит сундуки в загруженных чанках вокруг
//      места, где его включили.
//   2. Таймер над сундуком — сущность с именем вроде "8:10". Если игрок рядом
//      (Радиус видимости таймера), а таймера нет — сундук полон. Если таймер
//      виден — запоминаем, когда сундук восстановится. Скрипт сам учится, с какой
//      скоростью реально идут таймеры (на локальном мире они могут отставать).
//      Сундуки с надписью «Сундук испытаний» (и т.п.) не трогаем вообще.
//   3. По карте блоков считаются настоящие пути между сундуками (лестницы, этажи,
//      стены). Планировщик перебирает порядок следующих N сундуков и выбирает тот,
//      что даёт лут быстрее всего с учётом дороги и ожидания.
//   4. Baritone ведёт персонажа (лестницы, подъёмы), ломать и ставить блоки ему
//      запрещено, скалк-сенсоры и крикуны он обходит. Если Baritone застрял —
//      несколько секунд ведём сами по своей карте. Поверх — «человечный» слой
//      поворотов. Прыгаем только там, где без этого не выйти (плиты, ступеньки,
//      точки своего пути) — на бегу прыжков нет: они не ускоряли, а ломали спринт.
//   5. База: когда инвентарь почти полон — ждём, пока пройдёт блок телепорта
//      после сундука (боссбар), /home h, сдаём лут, берём еду и зелья
//      невидимости, /home w, пьём зелье и продолжаем. После смерти — то же самое
//      (на спавне ничего не открываем).
//   6. Другие игроки: у сундука встаём подальше от них, перед /home убегаем от
//      замеченных игроков, на удар игрока — реакция из настроек.
//   7. v7: таймер на нуле — сундук открываем не сразу, а через задержку, которой
//      скрипт учится сам (или заданную). Фильтр лута (белый/чёрный список, ценное
//      сразу на базу), территории города и спавна, сдача лишней еды и зелий,
//      полные сундуки базы пропускаются, бег с открытым чатом/инвентарём, помощь
//      на плитах/ступеньках и лианах, компактный настраиваемый HUD.
//   8. v7.1: карта путей больше не хранит поле на каждый сундук сразу — поля
//      считаются по запросу и живут в небольшом кэше (память в разы меньше),
//      а разбор клеток идёт порциями за тик (без фризов). Убраны «прыжки на бегу»
//      и помощь скорости: они не ускоряли бег, а ломали спринт и вызывали откаты
//      на сервере. Пока открыт твой инвентарь/сундук/форма, скрипт не двигает
//      персонажа и не трогает твои предметы.
//   9. v7.2: выбор сундуков: скрипт больше не стоит у сундука с дальним таймером. Пока
//      якорный сундук (самый ранний нуль) ждёт своего таймера, он обходит соседние
//      сундуки — у них таймер может быть меньше, а готовый заберёт по дороге, — и
//      возвращается к якорю точно к его нулю (с запасом на неточность дороги).
//      Готовый сундук по пути теперь забирается всегда (раньше мог пропускаться).
//      Пропуски перестали «залипать»: увиденный таймер снимает пропуск, выкл/вкл
//      модуля тоже его сбрасывает. Оценки дороги приводятся к одной шкале.
//      Прыжки оставлены — только чтобы забраться на плиту/ступеньку/блок, где без
//      прыжка не подняться.
//   9a. v7.4.0 отменил этот «обход» окончательно — см. п.12.
//  10. v7.3: подготовка к продаже. В режиме координат сундуков осталось два
//      понятных варианта: «Авто поиск» (скрипт сам ищет сундуки вокруг) и «Список»
//      (по записанным координатам, с автопроверкой высоты). Вариант «Стоял на
//      сундуке (Y-1)» убран: автопроверка высоты и так смотрит блок ниже.
//      В конце настроек — информация об авторе.
//  11. v7.3.1: кэш полей «видимости таймера» до 32 сундуков (16 МБ), поля карты
//      считаются втрое быстрее (3000 вершин за тик) — «подсмотр» таймера успевает.
//  12. v7.5.0: всё, что касается поиска и выбора сундуков, откачено к 7.0.7 буквально —
//      класс карты целиком (поля расстояний считаются сразу для всех сундуков, как
//      раньше), шаг карты 12 000 вершин за тик, plan / replan / goTo без единого
//      изменения, «проверка соседних сундуков» убрана. Осталась только косметика:
//      автор в настройках, режимы «Авто поиск» / «Список», без авто-прыжка, пауза
//      при открытом окне игрока.
//  13. v7.6.0: план по ранним открытиям, перебор маршрутов с приоритетом раннего лута, без якоря.
//      Старые КД проверяются вместо долгого ожидания; готовое рядом не пропускается.
//  14. v7.7.0: живой поиск вокруг игрока, ChunkStorage + chunk_load/block_update,
//      немедленное добавление, независимая сверка палитр/блок-сущностей, диагностика.
//  15. v7.8.0: ручная разведка, карта виденных сундуков и короткие разведочные переходы.
const VERSION = "10.6.0";
const AUTO_MODE = "Авто поиск";
const MODULE_NAME = "AutoWarden";
const PREFIX = "§b[AutoWarden]§r ";
const DEFAULT_CHESTS = [
    "-2008 -55 -2003",
    "-2012 -54 -2025",
    "-2018 -48 -2040",
    "-2012 -55 -2054",
    "-2052 -55 -2043",
    "-2059 -49 -2040",
    "-2060 -55 -2040",
    "-2040 -55 -1992",
    "-2043 -55 -1986",
    "-2040 -55 -2007",
    "-2043 -57 -2020",
    "-2043 -55 -2013",
    "-2032 -55 -1950",
    "-2059 -55 -1959",
    "-2052 -49 -1959",
    "-2015 -55 -1961",
    "-1996 -55 -1980",
    "-1994 -55 -2008",
    "-1986 -56 -1977",
    "-1984 -55 -2054",
    "-1979 -54 -1942",
    "-1977 -55 -1957",
    "-1972 -55 -2006",
    "-1968 -48 -1972",
    "-1967 -55 -2028",
    "-1962 -55 -1993",
    "-1959 -48 -1980",
    "-1958 -49 -1946",
    "-1951 -55 -2043",
    "-1945 -48 -2032",
    "-1943 -55 -1946"
];
// Еда по приоритету. Хоруса, гнилой плоти, паучьих глаз и т.п. нет специально.
const DEFAULT_FOODS = [
    "golden_carrot",
    "cooked_beef",
    "cooked_porkchop",
    "cooked_mutton",
    "cooked_salmon",
    "cooked_chicken",
    "cooked_rabbit",
    "cooked_cod",
    "baked_potato",
    "bread",
    "pumpkin_pie",
    "rabbit_stew",
    "mushroom_stew",
    "beetroot_soup",
    "apple",
    "carrot",
    "melon_slice",
    "sweet_berries",
    "glow_berries",
    "cookie",
    "dried_kelp",
    "beetroot",
    "potato"
];
// надписи над сундуками, которые не надо открывать (сундуки испытаний — только ключом)
const DEFAULT_SKIP_WORDS = [
    "испыта",
    "ключ",
    "\"открыт\""
];
// что не сдаём в сундук на базе (еда из списка еды и зелья невидимости не сдаются всегда)
const DEFAULT_KEEP = [
    "totem_of_undying",
    "ender_pearl"
];
// на этих блоках Baritone путается — обходим
const SCULK_AVOID = [
    "minecraft:sculk_sensor",
    "minecraft:calibrated_sculk_sensor",
    "minecraft:sculk_shrieker"
];
// свечи: на них Baritone останавливается — обходим (в древних городах их много)
const CANDLE_AVOID = [
    "minecraft:candle",
    ...[
        "white",
        "orange",
        "magenta",
        "light_blue",
        "yellow",
        "lime",
        "pink",
        "gray",
        "light_gray",
        "cyan",
        "purple",
        "blue",
        "brown",
        "green",
        "red",
        "black"
    ].map((c)=>`minecraft:${c}_candle`)
];
// реакция на удар игрока
const HIT_IGNORE = "Не реагировать", HIT_RUN = "Убежать и продолжить", HIT_RUN_HOME = "Убежать и на базу", HIT_HOME = "Сразу на базу", HIT_OFF = "Выключиться";
const INVIS_EFFECT = 14;
const LOOT_MS = 1800; // сколько в среднем занимает открыть и облутать сундук
const LOOT_GRACE_MS = 4000; // после лута таймер появляется не сразу
const REPLAN_MS = 2500;
const PRE_OPEN_MS = 300; // клик доходит до сервера не сразу — открываем чуть раньше расчётного
// когда открывать сундук, у которого таймер дошёл до нуля
const Z_LEARN = "Учиться самому", Z_FIXED = "Через заданную задержку", Z_NOW = "Сразу на нуле";
// метки чата игроков по умолчанию (начало сообщения)
const DEFAULT_CHAT_MARKS = [
    "[G]",
    "[L]",
    "[Г]",
    "[Л]",
    "Ⓖ",
    "Ⓛ",
    "[Глобальный]",
    "[Локальный]",
    "[Global]",
    "[Local]"
];
const LATE_W = 1.5; // приоритет своевременного лута внутри маршрута, но не запрет готового лута
const stateLabel = {
    idle: "Планирую",
    scouting: "Разведка",
    moving: "Бегу",
    waiting: "Жду сундук",
    aiming: "Смотрю на сундук",
    opening: "Открываю",
    looting: "Лутаю",
    full: "Инвентарь полон",
    stranded: "Не могу выйти отсюда",
    trip: "База",
    dead: "Убит — жду возрождения",
    away: "Далеко от города",
    teach: "Открой сундук — запомню",
    flee: "Убегаю от игрока"
};
function parseChests(lines) {
    const out = [];
    for (const line of lines){
        const m = line.match(/(-?\d+)[\s,;]+(-?\d+)[\s,;]+(-?\d+)/);
        if (m) out.push({
            x: +m[1],
            y: +m[2],
            z: +m[3]
        });
    }
    return out;
}
function parseZones(lines) {
    const out = [];
    for (const line of lines){
        const n = (line.match(/-?\d+(?:[.,]\d+)?/g) ?? []).map((t)=>parseFloat(t.replace(",", ".")));
        if (n.length >= 6) {
            out.push({
                x0: Math.min(n[0], n[3]),
                x1: Math.max(n[0], n[3]),
                y0: Math.min(n[1], n[4]),
                y1: Math.max(n[1], n[4]),
                z0: Math.min(n[2], n[5]),
                z1: Math.max(n[2], n[5]),
                r: 0,
                cx: 0,
                cz: 0
            });
        } else if (n.length >= 4) {
            out.push({
                x0: Math.min(n[0], n[2]),
                x1: Math.max(n[0], n[2]),
                z0: Math.min(n[1], n[3]),
                z1: Math.max(n[1], n[3]),
                y0: -Infinity,
                y1: Infinity,
                r: 0,
                cx: 0,
                cz: 0
            });
        } else if (n.length === 3 && n[2] > 0) {
            out.push({
                x0: n[0] - n[2],
                x1: n[0] + n[2],
                z0: n[1] - n[2],
                z1: n[1] + n[2],
                y0: -Infinity,
                y1: Infinity,
                r: n[2],
                cx: n[0],
                cz: n[1]
            });
        }
    }
    return out;
}
function inZones(p, zones, pad = 0) {
    for (const z of zones){
        if (z.r > 0) {
            if (Math.hypot(p.x - z.cx, p.z - z.cz) <= z.r + pad) return true;
            continue;
        }
        if (p.x >= z.x0 - pad && p.x <= z.x1 + 1 + pad && p.z >= z.z0 - pad && p.z <= z.z1 + 1 + pad && p.y >= z.y0 - pad && p.y <= z.y1 + 1 + pad) return true;
    }
    return false;
}
/** Слова-метки: обычное слово ищется как часть надписи, слово в кавычках — только целиком. */ function matchWords(text, words) {
    const t = text.replace(/§./g, "").toLowerCase();
    let tokens = null;
    for (const raw of words){
        const w = raw.trim().toLowerCase();
        if (!w) continue;
        const q = w.match(/^["«'](.+)["»']$/);
        if (q) {
            tokens ??= t.split(/[^0-9a-z_\u00c0-\u024f\u0400-\u04ff]+/).filter(Boolean);
            if (tokens.includes(q[1])) return raw;
        } else if (t.includes(w)) return raw;
    }
    return null;
}
const itemId = (s)=>{
    const t = s.trim().toLowerCase();
    return t.includes(":") ? t : `minecraft:${t}`;
};
function fmt(ms) {
    const s = Math.max(0, Math.round(ms / 1000));
    const m = Math.floor(s / 60);
    return `${m}:${String(s % 60).padStart(2, "0")}`;
}
function parseTimer(raw) {
    const name = raw.replace(/§./g, "");
    const m = name.match(/(\d{1,3}):(\d{2})(?::(\d{2}))?/);
    if (!m) return null;
    const sec = m[3] !== undefined ? +m[1] * 3600 + +m[2] * 60 + +m[3] : +m[1] * 60 + +m[2];
    return sec * 1000;
}
/** Время из текста: «0:25», «25 сек», «1 мин 5 сек», «25с», «25s». null — чисел со временем нет. */ function parseSecs(raw) {
    const t = raw.replace(/§./g, "").toLowerCase();
    const mmss = parseTimer(t);
    if (mmss !== null) return mmss;
    const mm = t.match(/(\d+)\s*(?:мин|min\b|m\b)/);
    const ss = t.match(/(\d+(?:[.,]\d+)?)\s*(?:сек|с(?![а-яё])|s(?![a-z])|sec)/);
    if (!mm && !ss) return null;
    return Math.round(((mm ? +mm[1] * 60 : 0) + (ss ? parseFloat(ss[1].replace(",", ".")) : 0)) * 1000);
}
const dist = (a, b)=>Math.hypot(a.x - b.x, a.y - b.y, a.z - b.z);
const wrap180 = (a)=>(a % 360 + 540) % 360 - 180;
const clamp = (v, lo, hi)=>Math.max(lo, Math.min(hi, v));
/** Поворот (pitch, yaw) от точки from к точке to — как в Minecraft. */ function lookAt(from, to) {
    const dx = to.x - from.x, dy = to.y - from.y, dz = to.z - from.z;
    const yaw = Math.atan2(-dx, dz) * 180 / Math.PI;
    const pitch = -Math.atan2(dy, Math.hypot(dx, dz)) * 180 / Math.PI;
    return {
        pitch,
        yaw
    };
}
defineModule({
    name: MODULE_NAME
}, {
    chests: {
        type: "string-list",
        name: "Сундуки (x y z)",
        def: DEFAULT_CHESTS
    },
    recordedY: {
        type: "enum",
        name: "Режим координат сундуков",
        values: [
            "Авто поиск",
            "Список"
        ],
        def: "Авто поиск"
    },
    search: {
        type: "group",
        name: "Автопоиск сундуков",
        options: {
            radius: {
                type: "number",
                name: "Радиус поиска (блоков)",
                def: 160,
                min: 8,
                max: 160,
                step: 4
            },
            height: {
                type: "number",
                name: "Высота поиска (бл.)",
                def: 16,
                min: 2,
                max: 64,
                step: 1
            },
            barrels: {
                type: "boolean",
                name: "Бочки тоже",
                def: false
            },
            limitCity: {
                type: "boolean",
                name: "Ограничить поиск территорией города",
                def: true
            },
            hiddenChests: {
                type: "boolean", name: "Сундуки скрыты вдали", def: false
            },
            collect: {
                type: "trigger", name: "Начать / закончить ручной скан"
            },
            autoScout: {
                type: "boolean", name: "Разведка вместо долгого ожидания", def: true
            },
            scoutRadius: {
                type: "number", name: "Радиус разведки (блоков)", def: 48, min: 16, max: 96, step: 4
            },
            scoutStep: {
                type: "number", name: "Шаг точек разведки (блоков)", def: 12, min: 4, max: 32, step: 2
            },
            chestMap: {
                type: "string-list", name: "Карта сканирования (сервер и измерение)", def: []
            },
            diagnose: {
                type: "trigger",
                name: "Диагностика поиска"
            },
            rescan: {
                type: "trigger",
                name: "Искать заново отсюда"
            },
            saveFound: {
                type: "trigger",
                name: "Заменить список"
            },
            addFound: {
                type: "trigger",
                name: "Дополнить список"
            }
        }
    },
    skip: {
        type: "group",
        name: "Испытания и пропуск",
        options: {
            trial: {
                type: "boolean",
                name: "Пропускать испытания",
                def: true
            },
            words: {
                type: "string-list",
                name: "Надписи для пропуска",
                def: DEFAULT_SKIP_WORDS
            },
            coords: {
                type: "string-list",
                name: "Координаты пропуска",
                def: ["-2060 -55 -2040", "-2022 -55 -2045", "-2010 -55 -1952", "-2044 -55 -1954", "-1956 -55 -1939"]
            }
        }
    },
    open: {
        type: "group",
        name: "Открытие сундуков",
        options: {
            distance: {
                type: "number",
                name: "Дистанция (блоки)",
                def: 5,
                min: 1,
                max: 10,
                step: 0.5
            },
            throughWalls: {
                type: "boolean",
                name: "Открывать сквозь стены",
                def: true
            },
            fast: {
                type: "boolean",
                name: "Без ожидания таймера",
                def: true
            },
            silent: {
                type: "boolean",
                name: "Скрывать окно сундука",
                def: false
            },
            timeout: {
                type: "number",
                name: "Ждать открытия (сек)",
                def: 1,
                min: 0.5,
                max: 10,
                step: 0.5
            },
            onTheGo: {
                type: "boolean",
                name: "Открывать на ходу",
                def: true
            }
        }
    },
    timers: {
        type: "group",
        name: "Таймеры",
        options: {
            visibleRadius: {
                type: "number",
                name: "Таймер виден с (блоков)",
                def: 20,
                min: 4,
                max: 32,
                step: 0.5
            },
            waitSec: {
                type: "number",
                name: "Ждать таймер (сек)",
                def: 0.3,
                min: 0.1,
                max: 5,
                step: 0.1
            },
            cdMin: {
                type: "number",
                name: "Мин. перезарядка (мин)",
                def: 8,
                min: 1,
                max: 60,
                step: 0.5
            },
            cdMax: {
                type: "number",
                name: "Макс. перезарядка (мин)",
                def: 12,
                min: 1,
                max: 60,
                step: 0.5
            },
            emptyHold: {
                type: "number",
                name: "Пустой: пауза (сек)",
                def: 20,
                min: 0,
                max: 300,
                step: 1
            }
        }
    },
    zero: {
        type: "group",
        name: "Таймер на нуле",
        options: {
            info: {
                type: "comment",
                name: "Подробности — в инструкции.",
                icon: "info"
            },
            mode: {
                type: "enum",
                name: "Когда открывать",
                values: [
                    Z_LEARN,
                    Z_FIXED,
                    Z_NOW
                ],
                def: Z_FIXED
            },
            delay: {
                type: "number",
                name: "Задержка после нуля (сек)",
                def: 1,
                min: 0,
                max: 10,
                step: 0.1
            },
            hold: {
                type: "number",
                name: "Держать открытым (сек)",
                def: 0.5,
                min: 0,
                max: 15,
                step: 0.5
            },
            reopen: {
                type: "number",
                name: "Переоткрыть через (сек)",
                def: 0.5,
                min: 0.3,
                max: 5,
                step: 0.1
            },
            tries: {
                type: "number",
                name: "Попыток после нуля",
                def: 3,
                min: 1,
                max: 20,
                step: 1
            },
            giveUp: {
                type: "number",
                name: "Предел ожидания (сек)",
                def: 3,
                min: 2,
                max: 60,
                step: 1
            },
            learned: {
                type: "number",
                name: "#Выученная задержка лута",
                def: -1,
                min: -1,
                max: 60000,
                step: 1
            },
            live: {
                type: "number",
                name: "#Лут появляется в открытом сундуке",
                def: -1,
                min: -1,
                max: 1,
                step: 1
            },
            forget: {
                type: "trigger",
                name: "Забыть задержку"
            }
        }
    },
    route: {
        type: "group",
        name: "Маршрут и движение",
        options: {
            lookahead: {
                type: "number",
                name: "Глубина маршрута",
                def: 5,
                min: 1,
                max: 5,
                step: 1
            },
            useMap: {
                type: "boolean",
                name: "Реальные пути по карте",
                def: true
            },
            speed: {
                type: "number",
                name: "Скорость (блок/сек)",
                def: 5.6,
                min: 1,
                max: 20,
                step: 0.1
            },
            sprint: {
                type: "enum",
                name: "Бег",
                values: [
                    "Всегда",
                    "Как решит Baritone",
                    "Выключен"
                ],
                def: "Всегда"
            },
            diagonal: {
                type: "boolean",
                name: "Диагональный спуск",
                def: true
            },
            parkour: {
                type: "boolean",
                name: "Разрешить паркур",
                def: true
            },
            avoidSculk: {
                type: "boolean",
                name: "Обходить скалк",
                def: true
            },
            avoidCandles: {
                type: "boolean",
                name: "Обходить свечи",
                def: true
            },
            unstick: {
                type: "boolean",
                name: "Выбираться при застрев.",
                def: true
            },
            stepAssist: {
                type: "boolean",
                name: "Прыжок на ступеньки",
                def: true
            },
            slabWalk: {
                type: "boolean",
                name: "Ходить по нижним плитам",
                def: true
            },
            vines: {
                type: "boolean",
                name: "Лазить по лианам",
                def: true
            },
            vineHold: {
                type: "boolean",
                name: "Держаться у сундука",
                def: true
            },
            screenMove: {
                type: "boolean",
                name: "Вести сами, если Baritone встал",
                def: true
            },
            pauseOnScreen: {
                type: "boolean",
                name: "Пауза при открытом окне игрока",
                def: true
            },
            switchGain: {
                type: "number",
                name: "Смена цели: выигрыш (с)",
                def: 1.5,
                min: 0,
                max: 10,
                step: 0.5
            }
        }
    },
    look: {
        type: "group",
        name: "Повороты",
        options: {
            smooth: {
                type: "boolean",
                name: "Повороты как у игрока",
                def: true
            },
            turnSpeed: {
                type: "number",
                name: "Скорость поворота (°/т)",
                def: 20,
                min: 8,
                max: 60,
                step: 1
            },
            aimChest: {
                type: "boolean",
                name: "Смотреть на сундук",
                def: true
            },
            jitter: {
                type: "boolean",
                name: "Мелкие движения прицела",
                def: true
            }
        }
    },
    human: {
        type: "group",
        name: "Имитация игрока",
        options: {
            microPause: {
                type: "boolean",
                name: "Микро-паузы (залип на экран)",
                def: true
            },
            missClicks: {
                type: "boolean",
                name: "Промахи мимо сундука",
                def: true
            },
            missChance: {
                type: "number",
                name: "Шанс промаха (%)",
                def: 4,
                min: 0,
                max: 25,
                step: 1
            },
            glanceAtPlayers: {
                type: "boolean",
                name: "Коситься на игроков рядом",
                def: true
            },
            lagSpikes: {
                type: "boolean",
                name: "Имитация пинга/лагов",
                def: true
            }
        }
    },
    loot: {
        type: "group",
        name: "Лут",
        options: {
            delay: {
                type: "number",
                name: "Задержка лута (тики)",
                def: 2,
                min: 0,
                max: 10,
                step: 1
            },
            rawMode: {
                type: "enum",
                name: "Чтение сундука",
                values: [
                    "Авто",
                    "Сырые пакеты",
                    "Клиент"
                ],
                def: "Авто"
            },
            showTransfer: {
                type: "boolean",
                name: "Показывать перенос в окне",
                def: true
            },
            confirmMs: {
                type: "number",
                name: "Ждать подтверждения (мс)",
                def: 100,
                min: 0,
                max: 1000,
                step: 50
            },
            respSec: {
                type: "number",
                name: "Ждать ответ сервера (сек)",
                def: 4,
                min: 1,
                max: 10,
                step: 1
            },
            showIds: {
                type: "boolean",
                name: "Писать предметы сундука в чат",
                def: false
            },
            info: {
                type: "comment",
                name: "Списки: idNNN (см. «Писать предметы»), часть названия или текст из имени предмета.",
                icon: "info"
            },
            white: {
                type: "string-list",
                name: "Брать только (пусто: всё)",
                def: []
            },
            black: {
                type: "string-list",
                name: "Не брать",
                def: []
            },
            valuable: {
                type: "string-list",
                name: "Ценное",
                def: []
            },
            valuableFirst: {
                type: "boolean",
                name: "Ценное забирать первым",
                def: true
            },
        }
    },
    tp: {
        type: "group",
        name: "Телепорты (дом и город)",
        options: {
            homeCmd: {
                type: "string",
                name: "Команда на базу",
                def: "/clan home h"
            },
            cityCmd: {
                type: "string",
                name: "Команда в город",
                def: "/home"
            },
            sendMode: {
                type: "enum",
                name: "Как отправлять команды",
                values: [
                    "Авто",
                    "Как команду",
                    "Как сообщение в чат"
                ],
                def: "Авто"
            },
            lockSec: {
                type: "number",
                name: "Блок телепорта (сек)",
                def: 31,
                min: 0,
                max: 180,
                step: 1
            },
            waitSec: {
                type: "number",
                name: "Ждать телепорта (сек)",
                def: 10,
                min: 3,
                max: 30,
                step: 1
            },
            cmdFormat: {
                type: "string",
                name: "#Формат команд",
                def: ""
            }
        }
    },
    reconnect: {
        type: "group",
        name: "Автовход после перезагрузки сервера",
        options: {
            enabled: {
                type: "boolean",
                name: "Включено",
                def: true
            },
            joinCmd: {
                type: "string",
                name: "Команда входа на анархию",
                def: "/an11"
            },
            delaySec: {
                type: "number",
                name: "Задержка перед входом (сек)",
                def: 3,
                min: 1,
                max: 20,
                step: 1
            },
            maxTries: {
                type: "number",
                name: "Макс. попыток команды входа",
                def: 5,
                min: 1,
                max: 15,
                step: 1
            },
            retrySec: {
                type: "number",
                name: "Повтор команды входа (сек)",
                def: 6,
                min: 2,
                max: 30,
                step: 1
            }
        }
    },
    pvp: {
        type: "group",
        name: "Другие игроки",
        options: {
            onHit: {
                type: "enum",
                name: "Если бьёт игрок",
                values: [
                    HIT_IGNORE,
                    HIT_RUN,
                    HIT_RUN_HOME,
                    HIT_HOME,
                    HIT_OFF
                ],
                def: HIT_RUN
            },
            fleeBeforeTp: {
                type: "boolean",
                name: "Убегать перед /home",
                def: true
            },
            keepAway: {
                type: "boolean",
                name: "Держаться дальше у сундука",
                def: true
            },
            fleeDist: {
                type: "number",
                name: "Убегать на (блоков)",
                def: 16,
                min: 10,
                max: 80,
                step: 2
            },
            friends: {
                type: "string-list",
                name: "Свои: ники игроков",
                def: []
            }
        }
    },
    death: {
        type: "group",
        name: "Смерть и спавн",
        options: {
            goHome: {
                type: "boolean",
                name: "После смерти: база",
                def: true
            },
            autoReturn: {
                type: "boolean",
                name: "Вернуться издалека",
                def: true
            },
            guard: {
                type: "number",
                name: "Макс. удаление (блоки)",
                def: 150,
                min: 30,
                max: 1000,
                step: 10
            },
            autoRespawn: {
                type: "boolean",
                name: "Автовозрождение (эксп.)",
                def: false
            }
        }
    },
    zones: {
        type: "group",
        name: "Территории",
        options: {
            info: {
                type: "comment",
                name: "Формат зон: в инструкции.",
                icon: "info"
            },
            city: {
                type: "string-list",
                name: "Город вардена",
                def: []
            },
            cityHere: {
                type: "trigger",
                name: "Добавить город здесь"
            },
            cityR: {
                type: "number",
                name: "Радиус города (блоки)",
                def: 200,
                min: 16,
                max: 512,
                step: 8
            },
            spawn: {
                type: "string-list",
                name: "Спавн",
                def: []
            },
            spawnHere: {
                type: "trigger",
                name: "Добавить спавн здесь"
            },
            spawnR: {
                type: "number",
                name: "Радиус спавна (блоки)",
                def: 200,
                min: 8,
                max: 512,
                step: 8
            },
            spawnCalm: {
                type: "boolean",
                name: "На спавне не убегать",
                def: true
            }
        }
    },
    chat: {
        type: "group",
        name: "Чат",
        options: {
            players: {
                type: "boolean",
                name: "Отличать чат игроков",
                def: true
            },
            marks: {
                type: "string-list",
                name: "Начало сообщений игроков",
                def: DEFAULT_CHAT_MARKS
            },
            server: {
                type: "string-list",
                name: "Префиксы сервера",
                def: []
            }
        }
    },
    placement: {
        type: "hud-placement",
        name: "Положение HUD",
        def: {
            alignment: "Top Left",
            x: 0.01,
            y: 0.25
        }
    },
    hud: {
        type: "boolean",
        name: "HUD",
        def: true,
        child: {
            style: {
                type: "enum",
                name: "Вид",
                values: [
                    "Компактный",
                    "Минимальный",
                    "Полный"
                ],
                def: "Полный"
            },
            cols: {
                type: "number",
                name: "Сундуков в строке",
                def: 5,
                min: 1,
                max: 12,
                step: 1
            },
            rows: {
                type: "number",
                name: "Строк сундуков (0 — все)",
                def: 3,
                min: 0,
                max: 20,
                step: 1
            },
            scale: {
                type: "number",
                name: "Размер (%)",
                def: 100,
                min: 50,
                max: 200,
                step: 5
            },
            bg: {
                type: "number",
                name: "Затемнение фона (%)",
                def: 45,
                min: 0,
                max: 100,
                step: 5
            },
            stats: {
                type: "boolean",
                name: "Строка статистики",
                def: true
            },
            sort: {
                type: "enum",
                name: "Порядок сундуков",
                values: [
                    "По готовности",
                    "По номеру"
                ],
                def: "По готовности"
            }
        }
    },
    reset: {
        type: "trigger",
        name: "Сбросить таймеры"
    },
    debug: {
        type: "boolean",
        name: "Отладка в чат",
        def: false
    },
    about: {
        type: "comment",
        name: "Created by Lunex_mcpe",
        icon: "info"
    }
}, (ctx)=>{
    const fixedOpt = (value)=>({
            value,
            subscribe: ()=>()=>{}
        });
    // Механики, которым нужны данные о предметах от клиента (на Geyser их нет): настройки убраны из меню,
    // код остаётся выключенным — значения ниже зафиксированы и ни на что не влияют.
    const RETIRED = {
        autoEat: {
            ...fixedOpt(false),
            child: {
                hunger: fixedOpt(18),
                swapDelay: fixedOpt(2),
                foods: fixedOpt(DEFAULT_FOODS)
            }
        },
        invis: fixedOpt(false),
        storage: {
            ...fixedOpt(false),
            child: {
                freeSlots: fixedOpt(20),
                chests: fixedOpt([]),
                learn: fixedOpt(null),
                keep: fixedOpt([])
            }
        },
        supply: {
            ...fixedOpt(false),
            child: {
                chests: fixedOpt([]),
                learn: fixedOpt(null),
                food: fixedOpt(3),
                potions: fixedOpt(0),
                foodMax: fixedOpt(64),
                potMax: fixedOpt(0)
            }
        },
        base: {
            maxDist: fixedOpt(16),
            loadWait: fixedOpt(5),
            nearestFirst: fixedOpt(true),
            resetFull: fixedOpt(null)
        }
    };
    const o = Object.assign(Object.create(ctx.options), RETIRED);
    const session = ctx.session;
    const player = session.entityState.localPlayer;
    // ---------- состояние ----------
    let chests = [];
    let state = "idle";
    let target = null;
    // «когда откроется» считается проекцией — соседний сундук может быть уже готов
    let lastPlanAt = 0;
    let lastLootedIdx = null;
    let leftChestAt = 0;
    let openSentAt = 0;
    let openTries = 0;
    let aimStartedAt = 0;
    let ourChestOpen = false; // окно сундука открыли мы
    const newLoot = (now)=>({
            lastMove: 0,
            pending: new Map(),
            reserved: new Map(),
            retries: new Map(),
            lastChange: now,
            startedAt: now,
            items: 0,
            sawItems: false,
            emptySince: 0,
            lastCount: -1,
            contentAt: 0,
            errors: 0,
            extraDelay: 0,
            cont: null,
            serverClosed: false,
            hidden: false,
            jitter: 0,
            emptySeenAt: 0,
            zero: 0,
            raw: false, // Geyser: сундук читаем и переносим сырыми пакетами
            rawReq: null, // перенос, отправленный и ещё не подтверждённый
            rawFail: "",
            rawNoInvAt: 0,
            idsShown: false
        });
    let loot = newLoot(0);
    let stats = {
        loots: 0,
        items: 0,
        startedAt: 0,
        trips: 0,
        deaths: 0,
        deposited: 0,
        unsticks: 0,
        hits: 0,
        flees: 0
    };
    let hunger = -1;
    let eat = {
        kind: "food",
        phase: "",
        wait: 0,
        tries: 0,
        hand: -1,
        src: -1,
        moved: false,
        weOpened: false,
        fails: 0,
        broken: false,
        lastTry: 0,
        hungerBefore: 20,
        done: false,
        usedAt: 0,
        attempt: 0,
        method: 0,
        failsAtStart: 0,
        handBefore: "",
        fromHand: false,
        restoreTries: 0,
        countBefore: 0,
        itemName: "",
        meta: 0,
        tidyFrom: -1,
        tidyTo: -1
    };
    // свой инвентарь, открытый нами: когда открыли, наш ли он сейчас, когда закрывали
    let invSimAt = 0, invOurs = false, invClosingAt = 0, invWasOpen = false, invCloseTries = 0;
    let infoChanged = false;
    let stranded = {
        at: 0,
        pos: null,
        saidAt: 0
    };
    const pathFails = [];
    const travel = new Map();
    let speedFactor = 1; // во сколько раз реальная дорога дольше расчётной
    let globalTimerRate = 1; // скорость таймеров относительно реального времени
    let timerSeenMax = 0; // с какого максимального расстояния реально видели таймер
    let timerSeenCount = 0;
    let tickCount = 0;
    let lastGoalAt = 0;
    let checkBaritoneAt = 0;
    let idleRepaths = 0;
    let useAdjacentGoal = false;
    let baritoneError = null;
    let lastEvent = "";
    let moveWatch = {
        at: 0,
        pos: {
            x: 0,
            y: 0,
            z: 0
        },
        stalls: 0,
        spot: null,
        nudged: false
    };
    let progress = {
        at: 0,
        d: Infinity
    };
    let leg = {
        from: null,
        start: 0,
        clean: true,
        to: -1
    };
    let grid = null;
    let gridRetryAt = 0;
    let gridSaid = false;
    // повороты и прыжки
    let aim = null;
    let aimVel = {
        yaw: 0,
        pitch: 0
    }; // угловая скорость «мышки», °/тик
    let flickGain = 1; // >1 — лёгкий перелёт при резком повороте
    let prevWant = null;
    let motion = {
        heading: null,
        speed: 0,
        last: null
    };
    let pitchBias = {
        v: 12,
        target: 12,
        next: 0
    };
    let chestAim = null;
    let hitTicks = 0;
    let reactTicks = 1;
    let keepMoving = false; // открываем сундук, не останавливаясь
    let baritoneLook = null;
    let lookTarget = null;
    let jumps = 0;
    let enabled = false;
    // v6: сундуки испытаний, база, телепорты, смерть, свой обход
    let lastOpenAttempt = {
        idx: -1,
        at: 0
    };
    let lastContainerAt = 0; // последнее открытие любого контейнера (к нему привязываем боссбар)
    let lastLootOpenAt = 0; // последнее открытие сундука вардена (от него считается блок телепорта)
    const bars = new Map();
    let lastContainerCloseAt = 0; // когда закрыли сундук (боссбар иногда появляется после закрытия)
    let learnedLockMs = 0; // сколько реально длился блок телепорта (по боссбару)
    let chatLock = {
        until: 0,
        at: 0}; // сервер написал в чат, через сколько можно телепортироваться
    let lockBarKnown = false; // сервер показывает отсчёт блока телепорта в боссбаре
    let lockHiddenAt = 0;
    let teleportAt = 0;
    let lastPos = null;
    let invisUntil = 0;
    let goalMode = "open";
    let peekInViewAt = 0, peekDoneFor = -1, waitSaid = -1, waitSaidAt = 0;
    let lastDrinkTry = 0, drinkFails = 0, drinkBroken = false;
    let wasInCity = false;
    let awaySince = 0, awaySaidAt = 0, afterDeath = false, awayByUser = false;
    let hotbarSnap = [];
    let lastCmd = {
        text: "",
        at: 0,
        chat: false
    };
    let userCmdAt = 0; // игрок сам ввёл команду
    let cmdReply = {
        at: 0,
        text: "",
        kind: "",
        secs: 0};
    // сервер просил не двигаться во время отсчёта / отсчёт сбился из-за движения — во время отсчёта стоим
    let warmStillSeen = false;
    let workingMethod = "";
    let teach = {
        kind: "",
        until: 0
    };
    let pauseUntil = 0;
    let tripCooldownUntil = 0;
    let cityFails = 0, homeFails = 0;
    // --- имитация игрока: микро-паузы, промахи, отвлечение на игроков, скачки пинга ---
    const human = {
        microUntil: 0,
        nextMicroAt: 0,
        glanceUntil: 0,
        glanceYaw: 0,
        lagUntil: 0,
        nextLagAt: 0,
        startedAt: Date.now()
    };
    const rnd = (a, b)=>a + Math.random() * (b - a);
    /** Короткая «задумался/отвлёкся» пауза. */ const humanMicroActive = (now)=>{
        if (!o.human.microPause.value) return false;
        if (now < human.microUntil) return true;
        if (!human.nextMicroAt) human.nextMicroAt = now + rnd(25000, 90000);
        if (now >= human.nextMicroAt) {
            human.microUntil = now + rnd(300, 1800);
            human.nextMicroAt = now + rnd(45000, 180000);
            return true;
        }
        return false;
    };
    /** Иногда промахиваемся мимо сундука: шлём клик по соседней грани/точке, следующий тик — по месту. */ let missArmed = false;
    const rollMiss = ()=>{
        if (!o.human.missClicks.value) return false;
        return Math.random() * 100 < o.human.missChance.value;
    };
    /** Кратковременный взгляд в сторону, когда рядом появился игрок, — люди косятся на других игроков. */ const humanGlance = (now, me)=>{
        if (!o.human.glanceAtPlayers.value) return null;
        if (now < human.glanceUntil) return {
            pitch: 2 + Math.random() * 4,
            yaw: human.glanceYaw
        };
        if (Math.random() < 0.01) {
            for (const f of foes.values()){
                if (!realFoe(f) || now - f.at > 1200) continue;
                if (dist(f.pos, me) > 20) continue;
                human.glanceYaw = lookAt(me, f.pos).yaw + rnd(-6, 6);
                human.glanceUntil = now + rnd(250, 650);
                return {
                    pitch: 2 + Math.random() * 4,
                    yaw: human.glanceYaw
                };
            }
        }
        return null;
    };
    /** Имитация скачка пинга: временно «замораживаем» отправку поворотов/кликов, как при лаге клиента. */ const humanLagActive = (now)=>{
        if (!o.human.lagSpikes.value) return false;
        if (now < human.lagUntil) return true;
        if (!human.nextLagAt) human.nextLagAt = now + rnd(60000, 240000);
        if (now >= human.nextLagAt) {
            human.lagUntil = now + rnd(120, 450);
            human.nextLagAt = now + rnd(90000, 300000);
            return true;
        }
        return false;
    };
    const newDeath = ()=>({
            dead: false,
            at: 0,
            serverReady: 0,
            readyPos: null,
            autoTries: 0,
            lastAuto: 0,
            hpZero: false,
            healthSeen: false
        });
    let death = newDeath();
    // ---------- автовход после переброса в хаб (перезагрузка сервера) ----------
    // На каждом новом спавне (local_player_initialized) шлём команду входа на анархию.
    // Если мы уже на анархии — сервер её просто проигнорирует/ответит «неизвестная команда»,
    // это безопасно и не мешает. Если мы были в хабе — она перекинет нас на сервер,
    // после чего снова придёт local_player_initialized и мы восстановим обычный цикл.
    const newRejoin = ()=>({
            active: false,
            tries: 0,
            nextCmdAt: 0,
            deadline: 0,
            movedAfterCmd: false,
            settleAt: 0,
            lastWorld: null
        });
    let rejoin = newRejoin();
    // мир (сервер+dimension+seed), в котором мы точно видели сундуки/город — "это точно анархия".
    // Запасной сигнал: worldKey может не меняться между хабом и анархией (один сервер,
    // тот же seed), поэтому основной сигнал — предмет-компас в хотбаре хаба.
    let lastKnownAnarchyWorld = null;
    const markAnarchyWorld = ()=>{
        if (knownChests() || atCity()) lastKnownAnarchyWorld = worldKey();
    };
    // ---------- детект хаба по предмету в хотбаре ("компас выбора сервера") ----------
    // На хабе в хотбаре лежит компас с именем вроде "✧ Выбор сервера ✧" — кастомные
    // символы вокруг не важны, матчим по наличию обеих частей слова независимо от регистра.
    const HUB_NAME_A = /в[ыi]б[оo]р/i, HUB_NAME_B = /сервер|server/i;
    const itemDisplayName = (it)=>{
        if (!it) return "";
        try {
            const nm = it.simplifiedNbt?.display?.Name;
            if (typeof nm === "string" && nm) return nm.replace(/§./g, "");
        } catch  {}
        return "";
    };
    /** В хотбаре (0..8) лежит предмет вида "Выбор сервера" — явный признак хаба. */ const hubCompassSeen = ()=>{
        try {
            const inv = player.inventory.content;
            for(let s = 0; s < Math.min(9, inv.length); s++){
                const name = itemDisplayName(inv[s]);
                if (name && HUB_NAME_A.test(name) && HUB_NAME_B.test(name)) return true;
            }
        } catch  {}
        return false;
    };
    /** На хабе точно: есть компас выбора сервера. */ const onHub = ()=>hubCompassSeen();
    const newTrip = ()=>({
            startPos: null,
            stepAt: 0,
            doneAt: 0,
            steps: [],
            phase: "",
            at: 0,
            why: "",
            info: "",
            cmdAt: 0,
            cmdTries: 0,
            refusals: 0,
            unknowns: 0,
            deadline: 0,
            retryAt: 0,
            sent: 0,
            list: [],
            li: 0,
            box: null,
            opens: 0,
            openAt: 0,
            aimAt: 0,
            hit: 0,
            walkAt: 0,
            goalAt: 0,
            progress: {
                d: Infinity,
                at: 0
            },
            closeSince: 0,
            x: null,
            look: null,
            shortSaid: false,
            depositedBefore: 0,
            stored: false,
            fullSaid: false,
            // перед /home: убегаем от игроков (flee — надо убегать, fled — уже убежали)
            flee: false,
            fled: false,
            fleeEnd: 0,
            fleeRuns: 0,
            attacker: "",
            lockIgnored: false,
            // «Сразу на базу»: без побега, но пока телепорт закрыт или идёт отсчёт — отбегаем от того, кто бьёт
            quick: false,
            warmAt: 0,
            warmMs: 0,
            evading: false,
            evadeAt: 0,
            evadeFrom: null,
            settleSince: 0,
            evadeCancels: 0,
            noEvade: false
        });
    let trip = newTrip();
    let walker = {
        active: false,
        c: null,
        until: 0,
        startLeft: Infinity,
        bestLeft: Infinity,
        bestAt: 0,
        wp: null,
        look: null,
        lastAt: 0,
        uses: [],
        wpKey: "",
        wpAt: 0,
        wpD: Infinity,
        hop: false
    };
    const realFoe = (f)=>f.listed || f.moved;
    const foes = new Map();
    let foeScanAt = 0;
    const swings = new Map(); // кто когда махал рукой (удар)
    let hurtAt = 0, lastHitAt = 0, lastHurtByPlayerAt = 0, lastHealth = -1;
    const newFlee = ()=>({
            active: false,
            since: 0,
            why: "",
            then: "",
            from: new Map(),
            known: new Set(),
            goalAt: 0,
            bestD: 0,
            bestAt: 0,
            safeAt: 0,
            dir: null,
            attacker: ""
        });
    let flee = newFlee();
    // у сундука стоит игрок — переходим на место подальше от него
    let dodge = {
        active: false,
        at: 0,
        checkAt: 0,
        cell: null
    };
    let goalKind = "zone";
    let goalFails = 0; // Baritone не нашёл путь к зоне — упрощаем цель
    let nudgeUntil = 0; // подпрыгнуть, чтобы сойти с плиты/ступеньки/свечи
    // открываем сундук с таймером к самому нулю; emptyMs — когда (мс после нуля) в этом окне он ещё был пуст
    const newPreOpen = (idx = -1, zero = 0)=>({
            idx,
            tries: 0,
            nextAt: 0,
            zero,
            emptyMs: null,
            lo: null,
            said: false
        });
    let preOpen = newPreOpen();
    let openIsPre = false; // текущее открытие — «к нулю таймера» (не вышло — просто ждём дальше)
    // ---------- v7 ----------
    const emptyHoldMs = ()=>o.timers.emptyHold.value * 1000;
    // таймер на нуле: через сколько мс после нуля сервер на самом деле кладёт лут (учится сам; хранится как мс + 5000)
    const storedRefill = ()=>o.zero.learned.value >= 0 ? o.zero.learned.value - 5000 : -1e9;
    let refill = {
        ms: storedRefill() > -1e8 ? storedRefill() : NaN,
        n: storedRefill() > -1e8 ? 3 : 0,
        live: 0,
        reopenFill: 0,
        los: []
    };
    const seenMax = new Map(); // самая большая стопка предмета, что видели на сервере
    const origMax = new Map(); // maxStack, который мы поднимали (вернём при выключении)
    let maxHackFailed = false;
    const fullBoxes = new Set(); // сундуки для лута на базе, которые уже полны (до перезапуска)
    let zoneCache = {
        key: "",
        city: [],
        spawn: []
    };
    let climbNow = false; // висим на лиане/лестнице (на этот тик)
    let stepStuck = 0, lastStepJumpAt = 0;
    // бег при открытом чате/инвентаре: игра может не слать движение — ведём сами
    let drive = {
        mode: "",
        inputTicks: 0,
        lastInput: 0,
        stall: 0,
        banned: false,
        corrections: [],
        dir: null,
        up: false,
        analogFailAt: 0,
        lastAt: 0
    };
    const reported = new Map();
    const say = (msg)=>session.sendChatMessage(PREFIX + msg);
    /** Ошибку пишем в чат не чаще раза в 20 с. */ const report = (what, e)=>{
        const msg = `${what}: ${e instanceof Error ? e.message : String(e ?? "неизвестная причина")}`;
        const now = Date.now();
        if ((reported.get(msg) ?? 0) > now) return;
        reported.set(msg, now + 20000);
        say("§c" + msg);
        console.error("[AutoWarden]", msg, e);
    };
    const dbg = (msg)=>{
        if (o.debug.value) say("§7" + msg);
    };
    let baritone = null;
    let savedSettings = null;
    const newChest = (idx, rec, pos)=>({
            idx,
            rec,
            pos,
            guessed: false,
            source: "unknown",
            readyAt: 0,
            lastTimerSeen: 0,
            lastTimerMs: 0,
            timerRate: null,
            timerText: "",
            timerChangedAt: 0,
            nearSince: null,
            lootedAt: 0,
            learnedCd: null,
            failCount: 0,
            blockedUntil: 0,
            blockKind: "",
            blockedFrom: null,
            loots: 0,
            emptyAt: 0,
            opens: [],
            gone: false,
            missCount: 0,
            emptyStreak: 0,
            trial: false,
            ignored: false,
            openFails: 0,
            seenAt: 0,
            zeroAt: 0,
            junkAt: 0,
            probeAt: 0
        });
    const autoMode = ()=>o.recordedY.value === AUTO_MODE;
    const newSearch = ()=>({
        anchor:null, queue:[], dirty:new Map(), byPos:new Map(), raw:new Set(), rejected:new Map(),
        loaded:new Set(), job:null, dimension:null, lastCycleAt:0, cycles:0, saidCount:-1,
        saidAt:0, added:0, errors:0, lastError:"", gridDirty:false, gridChangedAt:0, running:false
    });
    let search=newSearch();
    const buildChests = ()=>{
        chests = autoMode() ? [] : parseChests(o.chests.value).map((rec, idx)=>newChest(idx, rec, null));
        search = newSearch();
        travel.clear();
        lastLootedIdx = null;
        leftChestAt = 0;
        target = null;
        grid = null;
        gridSaid = false;
    };
    buildChests();
    o.chests.subscribe(()=>{
        if (!autoMode()) buildChests();
    });
    o.recordedY.subscribe(()=>{ collecting=false; flushMemo(Date.now(),true); resetScout(); buildChests(); });
    o.search.radius.subscribe(()=>{
        if (autoMode()) buildChests();
    });
    o.search.height.subscribe(()=>{
        if (autoMode()) buildChests();
    });
    o.search.barrels.subscribe(()=>{
        if (autoMode()) buildChests();
    });
    o.search.diagnose.subscribe(()=>searchDiagnostic());
    o.search.limitCity.subscribe(()=>{ if(autoMode()) buildChests(); });
    o.search.rescan.subscribe(()=>{
        if (!autoMode()) {
            say(`Сначала выбери режим «${AUTO_MODE}».`);
            return;
        }
        resetScout();
        stopMoving();
        state = "idle";
        buildChests();
        say("Ищу сундуки заново вокруг тебя; карта скана сохранена.");
    });
    o.search.saveFound.subscribe(()=>{
        const list = chests.filter((c)=>!c.gone && c.emptyStreak < 2).map((c)=>{
            const p = blockPos(c);
            return `${p.x} ${p.y} ${p.z}`;
        });
        if (!list.length) {
            say("Пока нечего записывать — сундуки не найдены.");
            return;
        }
        o.chests.value = list;
        say(`Записал ${list.length} сундуков в список. Чтобы бегать только по ним, выбери режим «Список».`);
    });
    o.search.addFound.subscribe(()=>{
        const found = chests.filter((c)=>!c.gone && c.emptyStreak < 2).map((c)=>blockPos(c));
        if (!found.length) {
            say(autoMode() ? "Пока нечего добавлять — сундуки не найдены." : `Сначала выбери режим «${AUTO_MODE}» и дай найти сундуки.`);
            return;
        }
        const cur = parseChests(o.chests.value);
        const add = found.filter((v)=>!cur.some((q)=>nearSame(q, v) || nearSame(v, q)));
        if (!add.length) {
            say(`Все найденные сундуки (${found.length}) уже есть в списке.`);
            return;
        }
        o.chests.value = [
            ...o.chests.value,
            ...add.map(coordText)
        ];
        say(`Добавил ${add.length} новых сундуков в список (было ${cur.length}, стало ${cur.length + add.length}).`);
    });
    o.zero.forget.subscribe(()=>{
        refill = {
            ms: NaN,
            n: 0,
            live: 0,
            reopenFill: 0,
            los: []
        };
        o.zero.learned.value = -1;
        o.zero.live.value = -1;
        say("Забыл выученную задержку лута — буду учиться заново.");
    });
    let lastZoneAddAt = 0;
    const addZoneHere = (opt, r, what)=>{
        // защита от дублей: клиент может прислать press-событие триггера
        // несколько раз подряд (двойной тап, лаг меню) — игнорируем повторы < 400мс
        const now = Date.now();
        if (now - lastZoneAddAt < 400) return;
        lastZoneAddAt = now;
        let p;
        try {
            p = player.position;
        } catch  {
            say("Сначала зайди в игру.");
            return;
        }
        const line = `${Math.round(p.x)} ${Math.round(p.z)} ${r}`;
        if (opt.value.includes(line)) {
            say(`Круг «${line}» уже есть в списке.`);
            return;
        }
        opt.value = [
            ...opt.value,
            line
        ];
        say(`Добавил ${what}: круг «${line}» (x z радиус).`);
    };
    o.zones.cityHere.subscribe(()=>addZoneHere(o.zones.city, o.zones.cityR.value, "территорию города"));
    o.zones.spawnHere.subscribe(()=>addZoneHere(o.zones.spawn, o.zones.spawnR.value, "спавн"));
    o.zones.city.subscribe(()=>{
        if (autoMode()) buildChests();
    });
    o.base.resetFull.subscribe(()=>{
        const n = fullBoxes.size;
        fullBoxes.clear();
        say(n ? `Сундуки для лута (${n}) снова считаются свободными.` : "Полных сундуков для лута не было.");
    });
    o.open.distance.subscribe(()=>{
        grid = null;
    });
    o.open.throughWalls.subscribe(()=>{
        grid = null;
    });
    o.route.avoidSculk.subscribe(()=>{
        grid = null;
    });
    o.reset.subscribe(()=>{
        for (const c of chests){
            c.source = "unknown";
            c.readyAt = 0;
            c.lootedAt = 0;
            c.learnedCd = null;
            c.timerRate = null;
            c.blockedUntil = 0;
            c.failCount = 0;
            c.lastTimerSeen = 0;
            c.emptyAt = 0;
            c.opens = [];
            c.blockKind = "";
            c.blockedFrom = null;
            c.emptyStreak = 0;
        }
        pathFails.length = 0;
        globalTimerRate = 1;
        if (state === "stranded") state = "idle";
        say("Таймеры сброшены.");
    });
    // ---------- Baritone ----------
    const getBaritone = ()=>{
        try {
            const b = session.baritone;
            if (b !== baritone) {
                baritone?.events.off("path_event", onPathEvent);
                baritone = b;
                b.events.on("path_event", onPathEvent);
            }
            return b;
        } catch (e) {
            baritoneError = e;
            return null;
        }
    };
    const applySettings = ()=>{
        const b = getBaritone();
        if (!b) return;
        if (!savedSettings) {
            const s = b.getSettings();
            savedSettings = {
                allowBreak: s.allowBreak,
                allowPlace: s.allowPlace,
                allowParkour: s.allowParkour,
                allowSprint: s.allowSprint,
                allowInventory: s.allowInventory,
                autoTool: s.autoTool,
                allowDiagonalDescend: s.allowDiagonalDescend,
                blocksToAvoid: [
                    ...s.blocksToAvoid ?? []
                ],
                allowWalkOnBottomSlab: s.allowWalkOnBottomSlab,
                assumeStep: s.assumeStep,
                allowDiagonalAscend: s.allowDiagonalAscend,
                allowVines: s.allowVines
            };
        }
        const avoid = [
            ...savedSettings.blocksToAvoid ?? []
        ];
        if (o.route.avoidSculk.value) {
            for (const n of SCULK_AVOID)if (!avoid.includes(n)) avoid.push(n);
        }
        if (o.route.avoidCandles.value) {
            for (const n of CANDLE_AVOID)if (!avoid.includes(n)) avoid.push(n);
        }
        // allowInventory/autoTool выкл: Baritone не будет переключать слоты (за это кикает).
        // Плиты и ступеньки игра проходит сама (шаг 0.5), без прыжков по диагонали вверх — на них он и застревал.
        b.setSettings({
            allowBreak: false,
            allowPlace: false,
            allowInventory: false,
            autoTool: false,
            allowParkour: o.route.parkour.value,
            allowSprint: o.route.sprint.value !== "Выключен",
            allowDiagonalDescend: o.route.diagonal.value,
            blocksToAvoid: avoid,
            allowWalkOnBottomSlab: o.route.slabWalk.value,
            assumeStep: false,
            allowDiagonalAscend: false,
            allowVines: o.route.vines.value
        });
    };
    const stopMoving = ()=>{
        if (session.hasBaritone) session.baritone.cancel();
    };
    const eye = ()=>player.eyePosition;
    const blockPos = (c)=>c.pos ?? c.rec;
    const center = (c)=>{
        const p = blockPos(c);
        return {
            x: p.x + 0.5,
            y: p.y + 0.5,
            z: p.z + 0.5
        };
    };
    const isChestBlock = (name)=>name.includes("chest") || name.includes("barrel");
    const resolveChest = (c)=>{
        if (c.pos && !c.guessed) return;
        const level = session.levelState;
        if (!level.getChunk(c.rec.x >> 4, c.rec.z >> 4)) return;
        const ys = autoMode() ? [
            -1,
            -2
        ] : [
            0,
            -1,
            -2
        ];
        for (const dy of ys){
            for (const [dx, dz] of [
                [
                    0,
                    0
                ],
                [
                    1,
                    0
                ],
                [
                    -1,
                    0
                ],
                [
                    0,
                    1
                ],
                [
                    0,
                    -1
                ]
            ]){
                const x = c.rec.x + dx, y = c.rec.y + dy, z = c.rec.z + dz;
                try {
                    if (isChestBlock(level.getBlock(x, y, z).name)) {
                        c.pos = {
                            x,
                            y,
                            z
                        };
                        c.guessed = false;
                        grid = null; // позиция уточнилась — карту пересчитаем
                        return;
                    }
                } catch  {}
            }
        }
        c.pos = c.rec;
        c.guessed = true;
    };
    // ---------- таймер на нуле: когда сервер реально кладёт лут ----------
    /** Сервер докладывает лут прямо в открытое окно сундука? 1 — да, 0 — нет, -1 — ещё не знаем (запоминается). */ const liveKnown = ()=>Math.round(o.zero.live.value);
    const zeroDelayMs = ()=>{
        const m = o.zero.mode.value;
        if (m === Z_NOW) return 0;
        if (m === Z_FIXED || !Number.isFinite(refill.ms)) return o.zero.delay.value * 1000;
        // лут появляется прямо в окне — открываем чуть раньше и держим окно, пока не положат
        return liveKnown() === 1 ? Math.max(0, refill.ms - 400) : refill.ms;
    };
    /** Таймер только что дошёл до нуля (или вот-вот дойдёт): открываем «к нулю» и, если пусто, ждём лут. */ const inZeroWin = (c, now)=>c.zeroAt > 0 && (c.source === "timer" || c.source === "ready") && now - c.zeroAt > -2500 && now - c.zeroAt < o.zero.giveUp.value * 1000;
    /** Сколько держать открытым пустой сундук на нуле. Сервер не докладывает лут в открытое окно — не держим, а переоткрываем. */ const holdMs = ()=>liveKnown() === 0 ? 0 : o.zero.hold.value * 1000;
    /**
         * Учимся задержке лута после нуля:
         *  lower — через ms было ещё пусто; upper — лут уже лежал (first — с первой попытки);
         *  exact — видели, как он появился в открытом окне.
         */ const learnRefill = (kind, ms, first = false)=>{
        if (o.zero.mode.value !== Z_LEARN) return;
        if (!Number.isFinite(ms) || ms < -3e3 || ms > 60000) return; // мусор (таймер сменился и т.п.)
        const cur = refill.ms, known = Number.isFinite(cur);
        const maxLo = refill.los.length ? Math.max(...refill.los) : null;
        let next = known ? cur : o.zero.delay.value * 1000;
        if (kind === "exact") {
            next = known ? cur * 0.6 + ms * 0.4 : ms;
            refill.live++;
            if (liveKnown() !== 1) {
                o.zero.live.value = 1;
                dbg("Сервер кладёт лут прямо в открытый сундук — держу пустой сундук открытым");
            }
        } else if (kind === "lower") {
            refill.los.push(ms);
            if (refill.los.length > 8) refill.los.shift();
            preOpen.lo = preOpen.lo === null ? ms : Math.max(preOpen.lo, ms);
            if (next < ms + 150) next = ms + 150;
        } else {
            const lo = preOpen.lo;
            if (lo !== null && !first) {
                // в этом окне было пусто в lo, а к ms лут уже лежал — настоящая задержка между ними
                next = clamp(Math.max(next, lo + (ms - lo) * 0.35 + 150), lo + 150, Math.max(lo + 150, ms));
                refill.reopenFill++;
                if (refill.live === 0 && refill.reopenFill >= 2 && liveKnown() === -1) {
                    o.zero.live.value = 0;
                    dbg("Сервер не кладёт лут в уже открытый сундук — пустой не держу, а сразу переоткрываю");
                }
            } else {
                if (next > ms) next = ms;
                // лут лежал с первой попытки — в следующий раз пробуем раньше (быстрее, если далеко от «ещё пусто»)
                if (first) {
                    const gap = maxLo === null ? 600 : next - maxLo;
                    next -= gap > 250 ? gap * 0.25 : 25;
                }
            }
        }
        refill.ms = Math.round(clamp(next, -1500, 30000));
        refill.n++;
        const store = refill.ms + 5000;
        if (Math.abs(o.zero.learned.value - store) >= 50) o.zero.learned.value = store;
        dbg(`Лут после нуля: ${kind === "exact" ? "появился через" : kind === "lower" ? "ещё пусто через" : "уже лежал через"} ${(ms / 1000).toFixed(2)} с → открываю через ${(refill.ms / 1000).toFixed(2)} с`);
    };
    const cooldownMs = (c)=>c.learnedCd ?? (o.timers.cdMin.value + o.timers.cdMax.value) / 2 * 60000;
    const timerRate = (c)=>c.timerRate ?? globalTimerRate;
    /** Когда сундук, скорее всего, будет готов. */ const effectiveReadyAt = (c, now)=>{
        if (c.emptyAt && now - c.emptyAt < emptyHoldMs() && c.source !== "timer") return c.emptyAt + emptyHoldMs();
        switch(c.source){
            case "unknown":
                return 0;
            case "ready":
                // таймер только что дошёл до нуля — лут появится через выученную задержку
                return inZeroWin(c, now) ? Math.max(0, c.zeroAt + zeroDelayMs()) : 0;
            case "timer":
                return c.readyAt + zeroDelayMs();
            case "estimate":
                return c.lootedAt + cooldownMs(c);
        }
    };
    // ---------- пропуски сундуков ----------
    /** Пропуск из-за "нет пути" действует, только пока игрок рядом с тем местом. */ const isBlocked = (c, now)=>{
        if (c.gone || c.ignored || !autoEligible(c)) return true;
        if (c.blockedUntil <= now) return false;
        if (c.blockKind === "path" && c.blockedFrom && dist(player.position, c.blockedFrom) > 4) {
            c.blockedUntil = 0;
            c.blockKind = "";
            c.blockedFrom = null;
            return false;
        }
        return true;
    };
    const block = (c, now, ms, kind)=>{
        c.blockedUntil = now + ms;
        c.blockKind = kind;
        const p = player.position;
        c.blockedFrom = {
            x: p.x,
            y: p.y,
            z: p.z
        };
    };
    const clearPathBlocks = ()=>{
        for (const c of chests){
            if (c.blockKind === "path") {
                c.blockedUntil = 0;
                c.blockKind = "";
                c.blockedFrom = null;
            }
            c.failCount = 0;
        }
        pathFails.length = 0;
        useAdjacentGoal = false;
        idleRepaths = 0;
    };
    /** Путь не строится. Если так с несколькими сундуками из одного места — дело в месте. */ const pathFailed = (c, why)=>{
        const now = Date.now();
        const p = player.position;
        const here = {
            x: p.x,
            y: p.y,
            z: p.z
        };
        pathFails.push({
            idx: c.idx,
            at: now,
            pos: here
        });
        while(pathFails.length && now - pathFails[0].at > 45000)pathFails.shift();
        const local = new Set(pathFails.filter((f)=>dist(f.pos, here) < 3).map((f)=>f.idx));
        target = null;
        leg.clean = false;
        if (local.size >= 3) {
            stopMoving();
            state = "stranded";
            const quiet = now - stranded.saidAt < 60000;
            stranded = {
                at: now,
                pos: here,
                saidAt: quiet ? stranded.saidAt : now
            };
            if (!quiet) say("Отсюда Baritone не может дойти ни до одного сундука. Отойди на нормальное место (пол, без воды и лестниц) — продолжу сам.");
            return;
        }
        c.failCount++;
        const sec = 15 * Math.min(4, c.failCount);
        block(c, now, sec * 1000, "path");
        if (now - stranded.saidAt > 60000) say(`${why} к сундуку #${c.idx + 1}, пропускаю на ${sec} с (или пока не отойдёшь).`);
        state = "idle";
    };
    // ---------- списки координат (пропуск, база) ----------
    const skipList = ()=>parseChests(o.skip.coords.value);
    const storageList = ()=>parseChests(o.storage.child.chests.value);
    const supplyList = ()=>parseChests(o.supply.child.chests.value);
    /** Та же клетка или соседняя (двойной сундук); в списке может быть и «стоял на сундуке» (y+1). */ const nearSame = (q, b)=>(q.y === b.y || q.y === b.y + 1) && Math.abs(q.x - b.x) + Math.abs(q.z - b.z) <= 1;
    const coordText = (v)=>`${v.x} ${v.y} ${v.z}`;
    const addCoord = (opt, v)=>{
        if (parseChests(opt.value).some((q)=>q.x === v.x && q.y === v.y && q.z === v.z)) return false;
        opt.value = [
            ...opt.value,
            coordText(v)
        ];
        return true;
    };
    /** Сундук испытаний: больше не трогаем и дописываем в «Не трогать сундуки». */ const markTrial = (c, why)=>{
        c.trial = true;
        c.ignored = true;
        c.nearSince = null;
        infoChanged = true;
        if (target === c && state !== "looting") {
            if (state === "opening") ourChestOpen = false;
            if (state === "moving" || keepMoving) stopMoving();
            keepMoving = false;
            target = null;
            state = "idle";
        }
        const p = blockPos(c);
        const added = !skipList().some((q)=>nearSame(q, p)) && addCoord(o.skip.coords, p);
        say(`Сундук #${c.idx + 1} (${coordText(p)}) — сундук испытаний (${why}), не трогаю${added ? ". Добавил в «Не трогать сундуки»" : ""}.`);
    };
    const disableSelf = ()=>{
        const self = moduleManager.getModule(`script:${MODULE_NAME}`);
        if (self) self.state.value = false;
    };
    // ---------- карта и время в пути ----------
    const gridSlot = (idx)=>grid?.slots ? (grid.slots.get(idx) ?? -1) : idx;
    const gridTick = (now)=>{
        if (!o.route.useMap.value) return;
        if (!grid) {
            if (now < gridRetryAt) return;
            // ждём, пока найдутся все сундуки, которые вообще можно найти
            let mapped=chests;
            if (autoMode()) {
                // История находок за пределами радиуса не раздувает навигационную карту.
                // При превышении бюджета остальные цели по-прежнему доступны Baritone.
                const me=player.position;
                const nearby=chests.filter((c)=>!c.gone && !c.ignored && autoEligible(c) && !isHiddenTarget(c))
                    .map((c)=>({c,d:dist(me,center(c))})).sort((a,b)=>a.d-b.d || a.c.idx-b.c.idx);
                mapped=[];
                let x0=Infinity,y0=Infinity,z0=Infinity,x1=-Infinity,y1=-Infinity,z1=-Infinity;
                for(const {c} of nearby) {
                    const p=blockPos(c);
                    const xx0=Math.min(x0,p.x), yy0=Math.min(y0,p.y), zz0=Math.min(z0,p.z);
                    const xx1=Math.max(x1,p.x), yy1=Math.max(y1,p.y), zz1=Math.max(z1,p.z);
                    if((xx1-xx0+37)*(yy1-yy0+21)*(zz1-zz0+37)>1500000) continue;
                    mapped.push(c);
                    x0=xx0;y0=yy0;z0=zz0;x1=xx1;y1=yy1;z1=zz1;
                    if(mapped.length>=48) break;
                }
            }
            if (!mapped.length || mapped.some((c)=>!c.pos)) return;
            setAvoidSculk(o.route.avoidSculk.value);
            grid = new NavGrid(session, mapped.map(blockPos), o.open.distance.value - 0.4, Math.max(0, o.timers.visibleRadius.value - 1.5), !o.open.throughWalls.value);
            if (autoMode()) grid.slots=new Map(mapped.map((c,i)=>[c.idx,i]));
        }
        if (grid.ready) {
            // после основной карты достраиваем зоны видимости таймеров (для «подсмотра»)
            if (!grid.viewReady && grid.view > 0) {
                try {
                    grid.step(8000);
                } catch (e) {
                    report("Ошибка карты", e);
                }
            }
            return;
        }
        try {
            if (grid.step(12000)) {
                const missing = chests.filter((c)=>!grid.hasSources(gridSlot(c.idx))).length;
                dbg(`Карта готова: не найдено подходов к ${missing} сундукам, незагруженных колонок ${grid.unknownColumns}`);
                if (!gridSaid) {
                    gridSaid = true;
                    say(`Карта путей построена${missing ? ` (без ${missing} сундуков — для них считаю по прямой)` : ""}.`);
                }
                if (grid.unknownColumns > 50) gridRetryAt = now + 60000; // часть чанков не прогрузилась — перестроим позже
            }
        } catch (e) {
            report("Ошибка карты", e);
            grid = null;
            gridRetryAt = now + 60000;
        }
    };
    const gridRebuildDue = (now)=>grid?.ready && gridRetryAt && now > gridRetryAt;
    // ---------- живой автопоиск: API 0.6, chunkStorage + события + сверка палитр ----------
    const posKey = (v)=>`${v.x},${v.y},${v.z}`;
    const isLootBlock = (name)=>name === "minecraft:chest" || name === "minecraft:trapped_chest" || o.search.barrels.value && name === "minecraft:barrel";
    const searchCenter = ()=>({ x:player.position.x, y:player.position.y, z:player.position.z });
    const searchBounds = ()=>{
        const a=searchCenter(), R=o.search.radius.value, H=o.search.height.value;
        return { x0:a.x-R, x1:a.x+R, z0:a.z-R, z1:a.z+R, y0:Math.floor(a.y-H), y1:Math.floor(a.y+H) };
    };
    const inSearchArea = (v)=>{
        const a=player.position;
        return Math.hypot(v.x+0.5-a.x, v.z+0.5-a.z) <= o.search.radius.value &&
            Math.abs(v.y-a.y) <= o.search.height.value;
    };
    const searchExcluded = (v)=>{
        if (!inSearchArea(v)) return "радиус/высота";
        if (o.search.limitCity.value && inCityZone(v, 1) === false) return "территория";
        if (skipList().some((q)=>nearSame(q,v))) return "список пропуска";
        // Только сами записанные сундуки базы/припасов, НЕ сфера 24 блока вокруг.
        if (storageList().concat(supplyList()).some((q)=>nearSame(q,v))) return "сундук базы";
        return "";
    };
    const loadedAt = (v)=>!!session.levelState.getChunk(Math.floor(v.x/16), Math.floor(v.z/16));
    const autoVisible=(c)=>c.loaded!==false && loadedAt(blockPos(c));
    const isHiddenTarget=(c)=>autoMode() && o.search.hiddenChests.value && !autoVisible(c);
    const autoEligible=(c)=>!autoMode() || !searchExcluded(blockPos(c)) && (autoVisible(c) || o.search.hiddenChests.value);
    const refreshHiddenTarget=(c,now)=>{
        if(!isHiddenTarget(c)) return false;
        const p=blockPos(c), me=player.position;
        if(loadedAt(p)) {
            const block=session.levelState.getBlock(p.x,p.y,p.z);
            if(isLootBlock(block?.name)) {
                foundBlock(p,block,now);
                c.closeCheckSince=null;
                return false;
            }
        }
        const close=Math.hypot(me.x-p.x-0.5,me.z-p.z-0.5)<=2.25 && Math.abs(me.y-p.y)<=2;
        if(!close) { c.closeCheckSince=null; return false; }
        // Даем серверу время показать блок, не отправляя взаимодействие по невидимому блоку.
        if(c.closeCheckSince==null) { c.closeCheckSince=now; stopMoving(); }
        if(now-c.closeCheckSince>=2200) {
            c.closeCheckSince=null;
            block(c,now,90000,"hidden");
            dbg(`Сундук #${c.idx+1} не появился рядом — отложил проверку на 90 с, координату сохранил`);
            walkerStop(false); stopMoving(); target=null; state="idle"; lastPlanAt=0;
        }
        return true;
    };
    // ---------- карта показанных сервером сундуков ----------
    let collecting=false, memoDirtyAt=0;
    const memoByWorld=new Map();
    const dimensionKey=()=>[session.levelState.dimensionId ?? null,session.levelState.dimension?.handle ?? null];
    const serverKey=()=>String(player.serverAddress ?? "").trim().toLowerCase();
    const worldKey=()=>JSON.stringify([serverKey(),dimensionKey(),String(session.levelState.seed ?? "")]);
    const memoFor=(key)=>{
        let memo=memoByWorld.get(key);
        if(memo) return memo;
        memo=new Map();
        memoByWorld.set(key,memo);
        if(!serverKey()) return memo; // без адреса не смешиваем разные подключения в настройках
        const prefix=key+" ";
        for(const line of o.search.chestMap.value ?? []) {
            if(!line.startsWith(prefix)) continue;
            const m=/^(-?\d+) (-?\d+) (-?\d+)$/.exec(line.slice(prefix.length));
            if(!m) continue;
            const v={x:+m[1],y:+m[2],z:+m[3]};
            if([v.x,v.y,v.z].every(Number.isSafeInteger)) memo.set(posKey(v),v);
        }
        return memo;
    };
    const dirtyMemoWorlds=new Set();
    const flushMemo=(now,force=false)=>{
        if(!dirtyMemoWorlds.size || !force && now-memoDirtyAt<1500) return;
        const dirty=new Set(dirtyMemoWorlds);
        const lines=(o.search.chestMap.value ?? []).filter((line)=>!dirty.has(line.replace(/ -?\d+ -?\d+ -?\d+$/, "")));
        for(const key of dirty) for(const v of memoByWorld.get(key).values()) lines.push(key+" "+coordText(v));
        o.search.chestMap.value=lines;
        dirtyMemoWorlds.clear();
    };
    const rememberChest=(v,now)=>{
        if(!o.search.hiddenChests.value && !collecting) return;
        const key=worldKey(), memo=memoFor(key), pos=posKey(v);
        if(memo.has(pos)) return;
        memo.set(pos,{x:v.x,y:v.y,z:v.z});
        if(serverKey()) {
            if(!dirtyMemoWorlds.size) memoDirtyAt=now;
            dirtyMemoWorlds.add(key);
        }
    };
    const restoreNearby=()=>{
        if(!o.search.hiddenChests.value) return;
        for(const [key,v] of memoFor(worldKey())) {
            if(search.byPos.has(key) || searchExcluded(v)) continue;
            const c=newChest(chests.length,v,v);
            c.loaded=false;
            chests.push(c);
            search.byPos.set(key,c);
            infoChanged=true;
        }
    };
    const toggleCollecting=()=>{
        if(!enabled || !autoMode() || !player.isInitialized) {
            say("Включи модуль в режиме «Авто поиск», чтобы начать сканирование.");
            return;
        }
        if(!collecting && !["idle","moving","waiting","scouting","stranded","full"].includes(state)) {
            say("Дождись завершения текущего действия и запусти сканирование снова.");
            return;
        }
        collecting=!collecting;
        if(collecting) {
            o.search.hiddenChests.value=true;
            if(state==="scouting") stopScout();
            walkerStop(false); stopMoving(); driveStop("ручной скан");
            target=null; state="idle"; keepMoving=false; lookTarget=null;
            for(const c of chests) if(!c.gone && autoVisible(c)) rememberChest(c.rec,Date.now());
            resetScout();
            say("Сканирование: пройди рядом с сундуками. Я запоминаю только показанные сервером блоки, не бегу и не открываю их. Нажми эту же кнопку, чтобы продолжить автолут.");
        } else {
            flushMemo(Date.now(),true);
            lastPlanAt=0;
            say(`Сканирование закончено: в карте ${memoFor(worldKey()).size} координат. Автолут продолжится в режиме «Авто поиск». ${serverKey() ? "Чтобы сохранить карту после перезапуска клиента, сохрани конфиг ProtoHax." : "Без адреса сервера карта действует только в этой сессии."}`);
        }
    };
    o.search.collect.subscribe(()=>toggleCollecting());
    // ---------- короткие разведочные переходы ----------
    let scout={anchor:null,goal:null,points:[],step:0,radius:0,nextPlan:0,dwellUntil:0};
    const stopScout=()=>{
        scout.goal=null;
        scout.dwellUntil=0;
        if(state!=="scouting") return;
        state="idle";
        stopMoving();
        lastPlanAt=0;
    };
    const resetScout=()=>{
        stopScout();
        scout={anchor:null,goal:null,points:[],step:0,radius:0,nextPlan:0,dwellUntil:0};
    };
    const scoutEnabled=()=>autoMode() && o.search.hiddenChests.value && o.search.autoScout.value;
    const scoutDistance=(p,q)=>Math.hypot(p.x-q.x,p.z-q.z);
    const mapScoutPoints=()=>{
        const step=Math.max(4,Math.round(o.search.scoutStep.value));
        const radius=Math.min(o.search.radius.value,o.search.scoutRadius.value);
        if(!scout.anchor || scout.step!==step || scout.radius!==radius || state!=="scouting" && scoutDistance(player.position,scout.anchor)>radius+4) {
            resetScout();
            const p=player.position;
            scout.anchor={x:Math.floor(p.x)+0.5,y:Math.floor(p.y),z:Math.floor(p.z)+0.5};
            scout.step=step; scout.radius=radius;
            const n=Math.floor(radius/step);
            for(let x=-n;x<=n;x++) for(let z=-n;z<=n;z++) {
                if(Math.hypot(x*step,z*step)>radius) continue;
                const q={x:scout.anchor.x+x*step,y:scout.anchor.y,z:scout.anchor.z+z*step,done:false,failedUntil:0};
                if(!o.search.limitCity.value || inCityZone(q,1)!==false) scout.points.push(q);
            }
        }
        const me=player.position;
        if(Math.abs(me.y-scout.anchor.y)<=4) for(const q of scout.points) {
            // Считаем только фактически пройденную точку (в том числе при обычном луте).
            if(!q.done && scoutDistance(me,q)<=2.25) q.done=true;
        }
    };
    const scoutETA=(d)=>blocksToMs(d*1.35)+1600;
    const scoutTick=(now)=>{
        if(!scoutEnabled() || eatActive() || userBusy()) {
            if(state==="scouting") stopScout();
            return false;
        }
        if(now<scout.nextPlan && state!=="scouting") return false;
        mapScoutPoints();
        const me=player.position;
        if(scoutDistance(me,scout.anchor)>scout.radius+4 || Math.abs(me.y-scout.anchor.y)>7 ||
                o.search.limitCity.value && inCityZone(me,1)===false) {
            stopScout(); scout.nextPlan=now+1200; return false;
        }
        if(state!=="scouting") scout.goal=null;
        const active=scout.goal;
        if(active) {
            if(active.q.done || active.arrived && Math.abs(me.y-active.q.y)<=4 && scoutDistance(me,active.q)<3) {
                active.q.done=true;
                scout.goal=null;
                scout.dwellUntil=now+650;
                // Повторно читаем ближайшие чанки, даже если раскрытие не дало block_update.
                const cx=Math.floor(me.x/16), cz=Math.floor(me.z/16);
                queueSearchChunk(cx,cz);
                for(let dx=-1;dx<=1;dx++) for(let dz=-1;dz<=1;dz++) {
                    if(dx || dz) queueSearchChunk(cx+dx,cz+dz);
                }
                stopMoving();
                return true;
            }
            if(scoutDistance(me,active.last)>0.8 || Math.abs(me.y-active.last.y)>0.8) {
                active.last={x:me.x,y:me.y,z:me.z}; active.movedAt=now;
            }
            if(active.failed || active.arrived || now-active.movedAt>5000 || now>active.until) {
                active.q.failedUntil=now+90000;
                stopScout(); scout.nextPlan=now+250;
                return false;
            }
            if(!infoChanged && now<scout.nextPlan) return true;
        }
        scout.nextPlan=now+750;
        const actions=routeActions(now);
        const next=actions[0]?.finish ?? Infinity;
        // Разведка не мешает готовой/непроверенной цели и не заменяет короткие ожидания.
        if(next-now<=16000 || actions.some((r)=>r.probe || r.ready<=now+r.travelMs)) {
            if(state==="scouting") stopScout();
            return false;
        }
        if(now<scout.dwellUntil) return true;
        if(active) {
            if(scoutETA(scoutDistance(me,active.q))+3000<next-now) return true;
            stopScout();
            return false;
        }
        let q=null,best=Infinity;
        for(const p of scout.points) {
            if(p.done || now<p.failedUntil) continue;
            const d=scoutDistance(me,p);
            if(d<best && scoutETA(d)+3000<next-now) { q=p; best=d; }
        }
        if(!q || !search.cycles && !chests.length) { if(state==="scouting") stopScout(); return false; }
        const b=getBaritone();
        if(!b) { if(state==="scouting") stopScout(); return false; }
        walkerStop(false); stopMoving();
        target=null; state="scouting"; dodge.active=false;
        scout.goal={q,until:now+Math.max(9000,scoutETA(best)*2.4),movedAt:now,last:{x:me.x,y:me.y,z:me.z}};
        try {
            applySettings();
            b.setGoalAndPath({type:"xz",x:Math.floor(q.x),z:Math.floor(q.z)});
            dbg(`Разведка: ${Math.floor(q.x)} ${Math.floor(q.z)}, осталось ${scout.points.filter((p)=>!p.done).length} точек`);
            return true;
        } catch(e) {
            q.failedUntil=now+90000;
            stopScout(); report("Маршрут разведки",e);
            return false;
        }
    };
    const markMissing = (c, removed=false)=>{
        const wasVisible=c.loaded!==false;
        c.loaded = false;
        if (removed) { c.gone=true; search.raw.delete(posKey(c.rec)); }
        if (!removed && o.search.hiddenChests.value) {
            if (!wasVisible) return;
            if (c.source==="ready") c.source="unknown";
            c.closeCheckSince=null;
            if(c.blockKind==="hidden") { c.blockedUntil=0; c.blockKind=""; c.blockedFrom=null; }
            infoChanged=true; lastPlanAt=0;
            if(target===c && state==="waiting") c.reapproach=true;
            return;
        }
        c.nearSince=null;
        infoChanged=true;
        lastPlanAt=0;
        if (target===c && (state==="moving" || state==="waiting")) {
            walkerStop(false); stopMoving(); target=null; state="idle";
        }
    };
    const foundBlock = (v, block, now)=>{
        if (!isLootBlock(block?.name) || !Number.isInteger(v.x) || !Number.isInteger(v.y) || !Number.isInteger(v.z)) return;
        const key=posKey(v);
        search.raw.add(key);
        const why=searchExcluded(v);
        if (why) { search.rejected.set(key,why); return; }
        search.rejected.delete(key);
        rememberChest(v,now);
        let c=search.byPos.get(key);
        if (!c) {
            c=newChest(chests.length,{...v},{...v});
            chests.push(c);
            // Добавляем сразу, не ждём обхода сотен остальных чанков.
            search.added++;
            search.gridDirty=true;
            infoChanged=true;
            lastPlanAt=0;
            search.byPos.set(key,c);
        }
        if (c.gone || c.loaded===false) {
            c.gone=false; c.nearSince=null;
            if (c.source==="ready") c.source="unknown";
            infoChanged=true;
        }
        c.loaded=true;
        c.missCount=0;
        c.discoveredAt=now;
    };
    // Один генератор — один чанк. Yield ограничивает работу за тик даже при ошибке палитры.
    function* scanChunk(cx,cz) {
        const level=session.levelState, chunk=level.getChunk(cx,cz);
        if (!chunk) return;
        search.loaded.add(`${cx},${cz}`);
        const sb=searchBounds();
        const minH=Number.isFinite(level.dimension?.min_height) ? level.dimension.min_height : -64;
        const bottom=minH;
        const subs=chunk.subChunks ?? [];
        for (let i=0;i<subs.length;i++) {
            const sc=subs[i];
            if (!sc) continue;
            const baseY=bottom+(Number.isInteger(sc.verticalIndex) ? sc.verticalIndex : i)*16;
            if (baseY+15<sb.y0 || baseY>sb.y1) continue;
            let failed=false;
            try {
                const layer=sc.defaultLayer;
                if (!layer?.palette || typeof layer.positions!=="function" || typeof sc.fromIndex!=="function") failed=true;
                else for (const block of layer.palette) {
                    if (!isLootBlock(block?.name)) continue;
                    for (const idx of layer.positions(block)) {
                        const p=sc.fromIndex(idx);
                        const v={x:cx*16+p.x,y:baseY+p.y,z:cz*16+p.z};
                        // Job может пережить block_update: проверяем текущее состояние блока.
                        foundBlock(v,level.getBlock(v.x,v.y,v.z),Date.now());
                        yield;
                    }
                }
            } catch(e) {
                failed=true;
                search.errors++;
                search.lastError=String(e?.message ?? e);
            }
            if (failed) {
                // Документированный getBlock — независимый резерв, если палитра не читается.
                for (let y=Math.max(0,sb.y0-baseY);y<=Math.min(15,sb.y1-baseY);y++) for(let x=0;x<16;x++) {
                    for(let z=0;z<16;z++) {
                        try {
                            const block=typeof sc.getBlock==="function" ? sc.getBlock(x,y,z) : level.getBlock(cx*16+x,baseY+y,cz*16+z);
                            if (isLootBlock(block?.name)) foundBlock({x:cx*16+x,y:baseY+y,z:cz*16+z},block,Date.now());
                        } catch(e) { search.errors++; search.lastError=String(e?.message ?? e); }
                    }
                    yield;
                }
            }
            yield;
        }
        // Не зависит от успешности чтения палитр. Обычные и ловушки определяет сам блок.
        for (const be of chunk.blockEntities ?? []) {
            if (!Number.isInteger(be?.x) || !Number.isInteger(be.y) || !Number.isInteger(be.z)) continue;
            try { foundBlock({x:be.x,y:be.y,z:be.z},level.getBlock(be.x,be.y,be.z),Date.now()); }
            catch(e) { search.errors++; search.lastError=String(e?.message ?? e); }
            yield;
        }
        // Отсутствие в частично полученной палитре — НЕ доказательство удаления.
        // Исчезновение проверяем по реальному блоку дважды, только в загруженном чанке.
        for (const c of chests) {
            if (Math.floor(c.rec.x/16)!==cx || Math.floor(c.rec.z/16)!==cz || !inSearchArea(c.rec)) continue;
            try {
                const block=level.getBlock(c.rec.x,c.rec.y,c.rec.z);
                if (isLootBlock(block?.name)) {
                    c.missCount=0;
                    if (c.loaded===false || c.gone) foundBlock(c.rec,block,Date.now());
                } else if (!c.gone && ++c.missCount>=2) markMissing(c,!o.search.hiddenChests.value);
            } catch(e) { search.errors++; search.lastError=String(e?.message ?? e); }
        }
    }
    const queueSearchChunk=(x,z)=>{
        if (!Number.isInteger(x) || !Number.isInteger(z)) return;
        const b=searchBounds();
        if ((x+1)*16<b.x0 || x*16>b.x1 || (z+1)*16<b.z0 || z*16>b.z1) return;
        search.dirty.set(`${x},${z}`,[x,z]);
    };
    // Точные сигнатуры GameSessionEvents из @protohax/userscript@0.6.0.
    ctx.on("chunk_load",(x,z,y,subchunk)=>{
        if (enabled && autoMode()) queueSearchChunk(x,z);
    });
    ctx.on("chunk_unload",(x,z)=>{
        if (!enabled || !autoMode()) return;
        search.dirty.delete(`${x},${z}`);
        for(const c of chests) if(Math.floor(c.rec.x/16)===x && Math.floor(c.rec.z/16)===z) {
            markMissing(c);
        }
    });
    ctx.on("block_update",(x,y,z,layer,block)=>{
        if (!enabled || !autoMode() || layer!==0) return;
        const v={x,y,z};
        if (isLootBlock(block?.name)) foundBlock(v,block,Date.now());
        else {
            const c=search.byPos.get(posKey(v));
            if(c) markMissing(c,!o.search.hiddenChests.value);
        }
    });
    const searchDiagnostic=()=>{
        const rejected={};
        for(const why of search.rejected.values()) rejected[why]=(rejected[why]??0)+1;
        const now=Date.now();
        const available=chests.filter((c)=>!c.gone && autoEligible(c));
        const eligible=available.filter((c)=>!isBlocked(c,now));
        say(`Поиск: центр ${Math.floor(player.position.x)} ${Math.floor(player.position.y)} ${Math.floor(player.position.z)}; R=${o.search.radius.value}, ±Y=${o.search.height.value}; чанков ${search.loaded.size}, блоков сундуков ${search.raw.size}, целей ${eligible.length}/${chests.length}; очередь ${search.queue.length+search.dirty.size}${search.job?" + сканирование":""}.`);
        if(Object.keys(rejected).length) say(`Отсев: ${Object.entries(rejected).map(([k,v])=>`${k}: ${v}`).join(", ")}.`);
        if(o.search.hiddenChests.value) say(`Карта: ${memoFor(worldKey()).size}; скрытых рядом: ${available.filter(isHiddenTarget).length}${collecting ? " · ручной скан" : ""}.`);
        if(search.errors) say(`Ошибок чтения ${search.errors}; последняя: ${search.lastError}`);
        if(eligible.length) {
            const actions=routeActions(now);
            const stateText=(r)=>r.probe ? "проверка старого КД" : r.c.source==="unknown" ? "не проверен" : r.ready<=now ? "готов" : `КД ${Math.ceil((r.ready-now)/1000)} с`;
            say(`Ближайшие по времени: ${actions.slice(0,3).map(r=>`#${r.c.idx+1} (${coordText(blockPos(r.c))}): ${stateText(r)}, дорога ~${(r.travelMs/1000).toFixed(1)} с`).join(" | ")}`);
        }
        if(available.length!==eligible.length) say(`В радиусе временно пропущено/заблокировано: ${available.length-eligible.length}.`);
        if(target) say(`Цель #${target.idx+1}: ${target.source}, до готовности ${Math.max(0,Math.round((effectiveReadyAt(target,Date.now())-Date.now())/1000))} с, таймер видели ${target.lastTimerSeen?Math.round((Date.now()-target.lastTimerSeen)/1000)+" с назад":"никогда"}.`);
    };
    const searchTick=(now)=>{
        if (!autoMode()) return;
        const dim=worldKey();
        if (search.dimension!==null && search.dimension!==dim) {
            walkerStop(false); stopMoving();
            if (state==="aiming" || state==="opening" || state==="looting") closeChest();
            if (!["trip","dead","flee","teach"].includes(state)) state="idle";
            if(collecting) { collecting=false; flushMemo(now,true); }
            resetScout();
            buildChests();
        }
        search.dimension=dim;
        const me=searchCenter();
        const shifted=!search.anchor || Math.hypot(me.x-search.anchor.x,me.z-search.anchor.z)>8 || Math.abs(me.y-search.anchor.y)>4;
        if (!search.running && (shifted || now-search.lastCycleAt>=1500)) {
            search.anchor=me;
            restoreNearby();
            search.queue=[];
            search.job=null;
            search.raw=new Set();
            search.rejected=new Map();
            search.loaded=new Set();
            const sb=searchBounds(), seen=new Set();
            const add=(x,z)=>{
                if (!Number.isInteger(x) || !Number.isInteger(z)) return;
                if ((x+1)*16<sb.x0 || x*16>sb.x1 || (z+1)*16<sb.z0 || z*16>sb.z1) return;
                const key=`${x},${z}`;
                if (!seen.has(key)) { seen.add(key); search.queue.push([x,z]); }
            };
            const storage=session.levelState.chunkStorage;
            if (storage && typeof storage.values==="function") {
                for(const chunk of storage.values()) add(chunk.x,chunk.z);
            } else {
                // Совместимость со старым клиентом без ChunkStorage: те же координаты API.
                for(let x=Math.floor(sb.x0/16);x<=Math.floor(sb.x1/16);x++) for(let z=Math.floor(sb.z0/16);z<=Math.floor(sb.z1/16);z++)
                    if(session.levelState.getChunk(x,z)) add(x,z);
            }
            search.queue.sort((a,b)=>Math.hypot(a[0]*16+8-me.x,a[1]*16+8-me.z)-Math.hypot(b[0]*16+8-me.x,b[1]*16+8-me.z));
            search.running=true;
        }
        // Не ждём конца круга. До 96 небольших шагов, с проверкой бюджета времени.
        const started=Date.now();
        for(let steps=0;steps<96;steps++) {
            if (steps>0 && Date.now()-started>=3) break;
            if (!search.job) {
                let q=null;
                if(search.dirty.size && (!search.queue.length || steps % 4 !== 3)) {
                    const first=search.dirty.entries().next().value;
                    search.dirty.delete(first[0]); q=first[1];
                    const dup=search.queue.findIndex(([x,z])=>x===q[0] && z===q[1]);
                    if(dup>=0) search.queue.splice(dup,1);
                } else q=search.queue.shift();
                if(!q) break;
                search.job=scanChunk(q[0],q[1]);
            }
            try { if(search.job.next().done) search.job=null; }
            catch(e) { search.errors++; search.lastError=String(e?.message ?? e); search.job=null; }
        }
        if(search.running && !search.queue.length && !search.job && !search.dirty.size) {
            search.running=false; search.cycles++; search.lastCycleAt=now;
        }
        flushMemo(now);
        if(search.gridDirty && now-search.gridChangedAt>=1500) {
            grid=null; gridSaid=false; search.gridDirty=false; search.gridChangedAt=now;
        }
        if(search.added && now-search.saidAt>=1500 || search.saidCount<0 && search.cycles>0) {
            const active=chests.filter((c)=>!c.gone && autoEligible(c)).length;
            say(active?`Автопоиск: ${active} доступных сундуков вокруг игрока (радиус ${o.search.radius.value}, высота ±${o.search.height.value}).`:"В загруженных чанках пока нет подходящих сундуков. «Диагностика поиска» покажет границы и причины отсева.");
            search.added=0; search.saidAt=now; search.saidCount=active;
        }
    };
    const blocksToMs = (blocks)=>blocks / o.route.speed.value * 1000 * speedFactor + 250;
    const straightMs = (from, to)=>{
        const d = Math.max(0, dist(from, center(to)) - o.open.distance.value * 0.6);
        const dy = Math.abs(from.y - center(to).y);
        return blocksToMs(d * 1.5 + dy * 1.5);
    };
    const pairMs = (a, b)=>{
        const learned = travel.get(`${a}-${b.idx}`);
        const g = grid?.ready ? grid.pair(gridSlot(a), gridSlot(b.idx)) : Infinity;
        const est = g < Infinity ? blocksToMs(g) : straightMs(center(chests[a]), b);
        return learned !== undefined ? learned * 0.6 + est * 0.4 : est;
    };
    const fromHereMs = (b)=>{
        const g = grid?.ready ? grid.fromPlayer(player.position, gridSlot(b.idx)) : Infinity;
        return g < Infinity ? blocksToMs(g) : straightMs(player.position, b);
    };
    /** Учимся, сколько реально занимает дорога (только «чистые» переходы). */ const learnTravel = (c, now)=>{
        if (leg.from === null || !leg.clean || leg.to !== c.idx || leg.from === c.idx) {
            leg.from = null;
            return;
        }
        const measured = now - leg.start;
        const key = `${leg.from}-${c.idx}`;
        const prev = travel.get(key);
        const est = (()=>{
            const g = grid?.ready ? grid.pair(gridSlot(leg.from), gridSlot(c.idx)) : Infinity;
            return g < Infinity ? g : null;
        })();
        // отбрасываем явные выбросы (застревания и т.п.)
        if (est !== null && measured > (blocksToMs(est) - 250) * 3 + 3000) {
            leg.from = null;
            return;
        }
        travel.set(key, prev === undefined ? measured : prev * 0.6 + measured * 0.4);
        if (est !== null && est > 4) {
            const sample = clamp(measured / (est / o.route.speed.value * 1000 + 250), 0.6, 2.5);
            speedFactor = clamp(speedFactor * 0.8 + sample * 0.2, 0.6, 2.5);
        }
        leg.from = null;
    };
    // ---------- планировщик ----------
    /**
     * Пропускная способность: доступное действие раньше ожидания. Таймер — не обязательство.
     * Неизвестное состояние — повод подойти и прочитать таймер, а не ждать у другого.
     * Свежие таймеры не перепроверяем; старые проверяем только вместо долгого простоя.
     */
    const routeActions = (now)=>{
        const guard = autoMode() ? Math.hypot(o.search.radius.value + 1, o.search.height.value + 1) : o.death.guard.value;
        const available = chests.filter((c)=>!isBlocked(c, now) && dist(player.position, center(c)) <= guard);
        const rows = available.map((c)=>{
            const travelMs = canOpen(c) ? 0 : fromHereMs(c);
            const ready = effectiveReadyAt(c, now);
            const empty = c.emptyAt && now - c.emptyAt < emptyHoldMs();
            const unknown = c.source === "unknown" && !empty;
            return { c, travelMs, ready, probe: false,
                finish: Math.max(now + travelMs, ready) + LOOT_MS + (unknown ? o.timers.waitSec.value * 1000 : 0) };
        });
        const next = rows.reduce((m, r)=>Math.min(m, r.finish), Infinity);
        // Данные сервера могли измениться за пределами видимости. Не требуем возвращения
        // к прежней цели: после каждого наблюдения строим новый план с нуля.
        if (next - now > (autoMode() ? 12000 : 15000)) for (const r of rows) {
            const c = r.c;
            const probing = target === c && state === "moving" && now - c.probeAt < 45000 && c.lastTimerSeen < c.probeAt;
            const stale = c.source === "timer" ? now - c.lastTimerSeen > (autoMode() ? 10000 : 20000) :
                c.source === "estimate" && now - c.lootedAt > Math.min(cooldownMs(c) * 0.5, 45000);
            const checked = Math.max(c.probeAt || 0, c.emptyAt, c.lastTimerSeen, c.lootedAt);
            const finish = now + r.travelMs + o.timers.waitSec.value * 1000 + LOOT_MS;
            if (probing || stale && now - checked >= (autoMode() ? 15000 : 30000) && finish + 2500 < next) {
                r.probe = true;
                r.finish = finish;
            }
        }
        rows.sort((a,b)=>a.finish-b.finish || a.c.idx-b.c.idx);
        // Ограничиваем работу, а не полноту поиска: все сундуки участвуют в отборе.
        const pool = rows.slice(0, 18);
        if (target && !pool.some((r)=>r.c === target)) {
            const keep = rows.find((r)=>r.c === target);
            if (keep) pool.push(keep);
        }
        return pool;
    };
    /** Перебор порядков: минимизируем взвешенную сумму времён следующих N лутов. */ const plan = (now, forceFirst = null)=>{
        const actions = routeActions(now);
        const actionMap = new Map(actions.map((r)=>[r.c, r]));
        const soon = actions.filter((r)=>r.probe || r.ready <= now + r.travelMs).reduce((m,r)=>Math.min(m,r.finish), Infinity);
        let cands = actions.map((r)=>r.c);
        if (cands.length === 0) return {
            first: null,
            cost: Infinity
        };
        if (cands.length > 18) {
            // много сундуков (автопоиск) — перебираем только самые выгодные, иначе перебор слишком долгий
            const score = (c)=>actionMap.get(c).finish;
            cands = cands.map((c)=>({
                    c,
                    s: score(c)
                })).sort((a, b)=>a.s - b.s).slice(0, 18).map((x)=>x.c);
            if (forceFirst && !cands.includes(forceFirst) && !isBlocked(forceFirst, now)) cands.push(forceFirst);
        }
        const depth = Math.min(Math.round(o.route.lookahead.value), cands.length);
        const startIdx = target === null && lastLootedIdx !== null && now - leftChestAt < 2500 ? lastLootedIdx : null;
        const ready = new Map();
        for (const c of cands)ready.set(c.idx, effectiveReadyAt(c, now));
        const first = new Map();
        for (const c of cands)first.set(c.idx, startIdx !== null ? pairMs(startIdx, c) : fromHereMs(c));
        let best = Infinity, bestFirst = null, bestFirstFinish = Infinity;
        const pairMemo=new Map(cands.map((c)=>[c.idx,new Map()]));
        const between=(a,b)=>{
            const row=pairMemo.get(a);
            if(!row.has(b.idx)) row.set(b.idx,pairMs(a,b));
            return row.get(b.idx);
        };
        const used = new Array(chests.length).fill(false);
        const dfs = (level, fromIdx, t, acc, f, ff)=>{
            if (level === depth) {
                if (acc < best || acc === best && ff < bestFirstFinish) {
                    best = acc;
                    bestFirst = f;
                    bestFirstFinish = ff;
                }
                return;
            }
            for (const c of cands){
                if (used[c.idx]) continue;
                if (level === 0 && forceFirst && c !== forceFirst) continue;
                const action = actionMap.get(c);
                if (level === 0 && !forceFirst && action && !action.probe && action.ready > now + action.travelMs && action.finish > soon + 1500) continue;
                const tr = fromIdx === null ? first.get(c.idx) : between(fromIdx, c);
                // Проверка старого КД — только первое действие. Дальше считаем
                // настоящий известный таймер, а не обещаем неподтверждённый лут.
                const rd = level === 0 && action?.probe ? now : ready.get(c.idx);
                const finish = Math.max(t + tr, rd) + LOOT_MS;
                // к сундуку с таймером лучше прийти заранее: дорога бывает дольше расчёта, а опоздаешь
                // на пару секунд — его облутает кто-то другой. Опоздание (с запасом) штрафуем.
                const late = rd > now ? t + tr * 1.1 + 1500 - rd : 0;
                const pen = late > 0 ? late * (c.source === "timer" ? LATE_W : LATE_W / 3) : 0;
                const nextAcc = acc + (finish - now + pen) * (depth - level);
                if (nextAcc >= best) continue;
                used[c.idx] = true;
                dfs(level + 1, c.idx, finish, nextAcc, f ?? c, level === 0 ? finish : ff);
                used[c.idx] = false;
            }
        };
        dfs(0, null, now, 0, null, Infinity);
        return {
            first: bestFirst,
            cost: best,
            finish: bestFirstFinish,
            probe: actionMap.get(bestFirst)?.probe ?? false
        };
    };
    const adjacentGoal = (c)=>{
        const p = blockPos(c);
        return {
            type: "get_to_block",
            x: p.x,
            y: p.y,
            z: p.z
        };
    };
    const cellFoot = (q)=>({
            x: q.x + 0.5,
            y: q.floor,
            z: q.z + 0.5
        });
    const blockGoal = (q)=>({
            type: "block",
            x: q.x,
            y: q.y,
            z: q.z
        });
    /** Игроки рядом с точкой (видны сейчас). */ const foesNear = (p, r, now)=>{
        const out = [];
        for (const f of foes.values())if (realFoe(f) && now - f.at < 1500 && dist(f.pos, p) <= r) out.push(f);
        return out;
    };
    const awayScore = (p, near)=>{
        let m = Infinity;
        for (const f of near)m = Math.min(m, Math.hypot(f.pos.x - p.x, f.pos.z - p.z) + Math.abs(f.pos.y - p.y) * 0.5);
        return m;
    };
    /**
         * Клетки, откуда дотягиваемся до сундука (по карте, сквозь стены — если разрешено):
         * ближайшие к нам по дороге, а если у сундука стоит игрок — самые далёкие от него.
         */ const zonePick = (c, now)=>{
        if (!grid?.ready) return [];
        const raw = grid.zoneCells(gridSlot(c.idx));
        if (!raw.length) return [];
        // клетка — это «где-то в блоке»: берём с запасом, чтобы с любого её места дотянуться
        const m = center(c);
        const safe = raw.filter((q)=>Math.hypot(q.x + 0.5 - m.x, q.floor + 1.62 - m.y, q.z + 0.5 - m.z) <= o.open.distance.value - 1.0);
        const all0 = safe.length >= 3 ? safe : raw;
        // не висеть на лиане/лестнице и не стоять в воде, если есть нормальный пол
        const hang = (q)=>{
            const k = codeAt(q.x, q.y, q.z);
            return k === C_CLIMB || k === C_WATER || !solidFloor(codeAt(q.x, q.y - 1, q.z)) && codeAt(q.x, q.y - 1, q.z) !== C_STAIRS && (codeAt(q.x, q.y, q.z) < 1 || codeAt(q.x, q.y, q.z) > 11);
        };
        const firm = all0.filter((q)=>!hang(q));
        const all = firm.length ? firm : all0;
        const me = player.position;
        const near = o.pvp.keepAway.value ? foesNear(center(c), o.open.distance.value + 7, now) : [];
        if (near.length) {
            return all.map((q)=>({
                    q,
                    s: awayScore(cellFoot(q), near) - 0.1 * dist(cellFoot(q), me)
                })).sort((a, b)=>b.s - a.s).slice(0, 5).map((x)=>x.q);
        }
        const first = grid.nearestZoneCell(me, gridSlot(c.idx));
        const d = (q)=>dist(cellFoot(q), me) + 2 * Math.abs(q.floor - me.y);
        return all.map((q)=>({
                q,
                s: (first && Math.abs(q.x - first.x) + Math.abs(q.z - first.z) + Math.abs(q.y - first.y) <= 2 ? -1e3 : 0) + d(q)
            })).sort((a, b)=>a.s - b.s).slice(0, 16).map((x)=>x.q);
    };
    /**
         * Куда идти, чтобы открыть сундук. Сначала — клетки зоны открытия по карте (сквозь стену
         * подходим к ближайшей стене, а не обегаем здание до входа). Если Baritone туда пути не
         * нашёл — «рядом с сундуком», потом — вплотную.
         */ const goalFor = (c)=>{
        const p = blockPos(c);
        if (goalFails < 1) {
            const cells = zonePick(c, Date.now());
            if (cells.length) {
                goalKind = "zone";
                return cells.length === 1 ? blockGoal(cells[0]) : {
                    type: "composite",
                    goals: cells.map(blockGoal)
                };
            }
        }
        if (o.open.throughWalls.value && goalFails < 2) {
            goalKind = "near";
            return {
                type: "near",
                x: p.x,
                y: p.y,
                z: p.z,
                range: Math.max(1, Math.floor(o.open.distance.value - 1.5))
            };
        }
        goalKind = "adj";
        return {
            type: "get_to_block",
            x: p.x,
            y: p.y,
            z: p.z
        };
    };
    // ---------- «подсмотр» таймера ----------
    // Таймер над сундуком виден издалека (~19 блоков). Если состояние сундука давно не
    // проверяли, а до зоны видимости по карте намного ближе, чем по пути к сундуку
    // (например, сундук за стеной, а вход с другой стороны), — сначала подходим
    // на дальность видимости. Таймер есть — сразу выбираем другой сундук.
    /** Вероятность, что сундук готов; null — состояние известно точно. */ const readyChance = (c, now)=>{
        if (now - c.seenAt < 15000) return null;
        switch(c.source){
            case "unknown":
                return 0.5;
            case "ready":
                return clamp(0.95 - (now - c.seenAt) / 600000, 0.5, 0.95);
            case "timer":
                return c.readyAt > now + 3000 ? null : 0.85;
            case "estimate":
                {
                    const lo = c.lootedAt + (c.learnedCd ?? o.timers.cdMin.value * 60000);
                    const hi = c.lootedAt + (c.learnedCd ?? o.timers.cdMax.value * 60000);
                    return now >= hi ? 0.85 : now <= lo ? 0.15 : 0.15 + 0.7 * (now - lo) / Math.max(1, hi - lo);
                }
        }
    };
    const peekGoal = (c, now)=>{
        if (!grid?.viewReady || peekDoneFor === c.idx) return null;
        const pr = readyChance(c, now);
        if (pr === null) return null;
        const vis = Math.min(grid.view, effVisNow() - 1);
        if (vis < o.open.distance.value + 3) return null;
        const info = grid.peekInfo(player.position, gridSlot(c.idx));
        if (!info) return null;
        // выигрыш, если таймер есть, минус крюк, если сундук всё-таки готов
        const gain = (1 - pr) * (info.A - info.P) - pr * Math.max(0, info.P + info.Q - info.D);
        if (gain < 3) return null;
        const p = blockPos(c);
        dbg(`Подсмотрю таймер #${c.idx + 1}: до зоны видимости ${info.P.toFixed(0)} бл. вместо ${info.A.toFixed(0)} (выгода ~${gain.toFixed(0)} бл.)`);
        return {
            type: "near",
            x: p.x,
            y: p.y,
            z: p.z,
            range: Math.max(3, vis - 0.5)
        };
    };
    const setGoal = (c)=>{
        if (walker.active) {
            if (walker.c === c) return; // сейчас ведём сами
            walkerStop(false);
        }
        const b = getBaritone();
        if (!b) return;
        lastGoalAt = Date.now();
        try {
            applySettings();
            b.cancel();
            const hidden=isHiddenTarget(c);
            const pk = useAdjacentGoal || hidden ? null : peekGoal(c, Date.now());
            goalMode = pk ? "peek" : "open";
            peekInViewAt = 0;
            dodge.active = false;
            if (pk) goalKind = "peek";
            else if (hidden || useAdjacentGoal) goalKind = "adj";
            b.setGoalAndPath(pk ?? (hidden || useAdjacentGoal ? adjacentGoal(c) : goalFor(c)));
        } catch (e) {
            report("Baritone не принял цель", e);
            if (!useAdjacentGoal) {
                useAdjacentGoal = true;
                try {
                    b.setGoalAndPath(adjacentGoal(c));
                } catch (e2) {
                    report("Baritone не принял цель", e2);
                }
            }
        }
    };
    const goTo = (c)=>{
        const b = getBaritone();
        if (!b) {
            report("Baritone недоступен", baritoneError);
            return;
        }
        const now = Date.now();
        if (target !== c) {
            // начинаем новый переход: если стоим у только что облутанного сундука — меряем время
            const fromChest = lastLootedIdx !== null && now - leftChestAt < 2500 ? lastLootedIdx : null;
            leg = {
                from: fromChest,
                start: now,
                clean: fromChest !== null,
                to: c.idx
            };
            peekDoneFor = -1;
            waitSaid = -1;
            goalFails = 0;
        }
        target = c;
        state = "moving";
        progress = {
            at: now,
            d: Infinity
        };
        moveWatch = {
            at: now,
            pos: {
                ...player.position
            },
            stalls: 0,
            spot: null,
            nudged: false
        };
        setGoal(c);
    };
    const replan = (now)=>{
        lastPlanAt = now;
        const best = plan(now);
        if (!best.first) {
            if (target) { walkerStop(false); stopMoving(); }
            target = null;
            state = "idle";
            return;
        }
        if (target && best.first !== target && !isBlocked(target, now)) {
            const keep = plan(now, target);
            const wait = Math.max(0, effectiveReadyAt(target, now) - now - (canOpen(target) ? 0 : fromHereMs(target)));
            const actionRows=routeActions(now);
            const newAction=actionRows.find((r)=>r.c===best.first);
            const productive=newAction && (newAction.probe || newAction.ready <= now+newAction.travelMs);
            const escapesWait = autoMode() ? wait > 1500 && productive && newAction.finish + 1500 < now + (canOpen(target) ? 0 : fromHereMs(target)) + wait + LOOT_MS :
                wait > 5000 && (best.probe || best.finish + 1500 < keep.finish);
            // Гистерезис только между сопоставимыми целями. Он никогда
            // не заставляет стоять у КД, когда другое действие заканчивается раньше.
            if (!escapesWait && (state === "moving" || state === "waiting") && keep.cost <= best.cost + o.route.switchGain.value * 1000) return;
            dbg(`Маршрут: #${target.idx + 1} → #${best.first.idx + 1}; ${best.probe ? "проверка старого КД" : "ранний лут"}, ~${((best.finish-now)/1000).toFixed(1)} с`);
        }
        if (best.first !== target || state === "idle") {
            if (best.probe) best.first.probeAt = now;
            goTo(best.first);
        }
    };
    const onPathEvent = (event)=>{
        lastEvent = event;
        if (state==="scouting" && scout.goal) {
            if(event==="AT_GOAL") scout.goal.arrived=true;
            if(event==="CALC_FAILED") scout.goal.failed=true;
            return;
        }
        if (flee.active) {
            // убегаем: пути нет — значит, бежать некуда
            if (event === "CALC_FAILED") flee.bestAt = Math.min(flee.bestAt, Date.now() - 4500);
            return;
        }
        if (!target || walker.active) return;
        if (event === "CALC_FAILED") {
            if (state !== "moving") return;
            if (goalMode === "peek") {
                peekDoneFor = target.idx;
                setGoal(target);
                return;
            }
            // к клеткам зоны Baritone пути не видит — цель попроще (рядом с сундуком, потом вплотную)
            if (goalKind !== "adj" && goalFails < 2) {
                goalFails++;
                dbg(`Baritone не нашёл путь (${goalKind}) к #${target.idx + 1} — упрощаю цель`);
                setGoal(target);
                return;
            }
            // Baritone не видит пути (часто стоим на скалке/сенсоре) — пробуем выбраться сами
            if (!startWalker(target, "Baritone не нашёл путь")) pathFailed(target, "Не нашёл путь");
        } else if (event === "AT_GOAL" && state === "moving" && goalMode === "peek") {
            // дошли до зоны видимости таймера — дальше к самому сундуку (таймер увидим по дороге)
            peekDoneFor = target.idx;
            setGoal(target);
        } else if (event === "AT_GOAL" && state === "moving" && !canOpen(target)) {
            if (goalKind === "zone" && goalFails < 2) {
                goalFails++;
                setGoal(target);
                return;
            }
            if (!o.open.throughWalls.value || goalKind === "near") {
                goalKind = "adj";
                try {
                    getBaritone()?.setGoalAndPath(adjacentGoal(target));
                } catch (e) {
                    report("Baritone не принял цель", e);
                }
            }
        }
    };
    // ---------- наблюдение ----------
    const lineOfSight = (c)=>{
        const from = eye();
        const to = center(c);
        const dir = new utils.Vector3(to.x - from.x, to.y - from.y, to.z - from.z);
        const len = dir.length();
        if (len < 0.01) return true;
        const hit = session.levelState.rayTrace(from, dir.normalize(), len + 0.5);
        if (!hit) return true;
        const p = blockPos(c);
        return Math.floor(hit.blockPosition.x) === p.x && Math.floor(hit.blockPosition.y) === p.y && Math.floor(hit.blockPosition.z) === p.z;
    };
    const inReach = (c)=>dist(eye(), center(c)) <= o.open.distance.value - 0.2;
    const canOpen = (c)=>{
        if(!inReach(c)) return false;
        if(autoMode() && o.search.hiddenChests.value) {
            const p=blockPos(c);
            if(!loadedAt(p) || !isLootBlock(session.levelState.getBlock(p.x,p.y,p.z)?.name)) return false;
        }
        return o.open.throughWalls.value || lineOfSight(c);
    };
    /** Дальность, на которой отсутствию таймера можно верить (учится сама, но не больше настройки). */ const effVisNow = ()=>{
        const vis = o.timers.visibleRadius.value;
        return timerSeenCount >= 5 ? Math.min(vis, Math.max(4.5, timerSeenMax - 0.5)) : vis;
    };
    const tm_x = (t)=>t.pos.x;
    const tm_z = (t)=>t.pos.z;
    const observe = (now)=>{
        const timers = [];
        const labels = [];
        for (const e of session.entityState.entities.values()){
            if (e === player || e instanceof EntityNetworkPlayer) continue;
            let name;
            try {
                name = e.name;
            } catch  {
                continue;
            }
            if (!name) continue;
            labels.push({
                pos: e.position,
                text: name
            });
            if (!name.includes(":")) continue;
            const ms = parseTimer(name);
            if (ms !== null) timers.push({
                pos: e.position,
                ms,
                text: name.replace(/§./g, "").trim()
            });
        }
        const waitMs = o.timers.waitSec.value * 1000;
        const me = eye();
        const skipL = skipList();
        const words = o.skip.trial.value ? o.skip.words.value : [];
        const overChest = (q, p)=>Math.abs(q.x - (p.x + 0.5)) <= 1.3 && Math.abs(q.z - (p.z + 0.5)) <= 1.3 && q.y - p.y >= -0.5 && q.y - p.y <= 3.5;
        const observed=autoMode() ? chests.filter((c)=>!c.gone && c.loaded!==false && inSearchArea(c.rec) && loadedAt(c.rec)) : chests;
        for (const c of observed) resolveChest(c);
        const timersByChest=new Map();
        if (autoMode()) for (const tm of timers) {
            let best=null,bestDist=Infinity;
            for (const c of observed) {
                const p=blockPos(c);
                if(!overChest(tm.pos,p)) continue;
                const d=(tm.pos.x-p.x-0.5)**2+(tm.pos.z-p.z-0.5)**2+0.35*(tm.pos.y-p.y-1.4)**2;
                if(d<bestDist) {best=c;bestDist=d;}
            }
            if(best && bestDist<(timersByChest.get(best)?.d ?? Infinity)) timersByChest.set(best,{tm,d:bestDist});
        }
        for (const c of observed){
            const p = blockPos(c);
            // сундук испытаний (открывается только ключом) — не трогаем совсем
            if (!c.trial && words.length) {
                for (const l of labels){
                    if (!overChest(l.pos, p)) continue;
                    const w = matchWords(l.text, words);
                    if (w) {
                        markTrial(c, `над ним «${l.text.replace(/§./g, "").replace(/\s+/g, " ").trim().slice(0, 40)}»`);
                        break;
                    }
                }
            }
            c.ignored = c.trial || skipL.some((q)=>nearSame(q, p) || nearSame(q, c.rec)) || (!autoMode() || o.search.limitCity.value) && inCityZone(p, 1) === false;
            if (c.ignored) {
                c.nearSince = null;
                continue;
            }
            const t = autoMode() ? timersByChest.get(c)?.tm : timers.find((tm)=>overChest(tm.pos,p));
            if (t) {
                // учимся реальной скорости таймера: сравниваем с тем, что он показывал раньше
                const gap = now - c.lastTimerSeen;
                // только в пределах одного цикла (после лута таймер начинается заново) и на коротком отрезке
                const sameCycle = c.lastTimerSeen > c.lootedAt && c.lastTimerSeen > c.emptyAt;
                if (c.lastTimerSeen && sameCycle && gap >= 8000 && gap <= 180000 && c.lastTimerMs > t.ms) {
                    const raw = (c.lastTimerMs - t.ms) / gap;
                    if (raw >= 0.5 && raw <= 1.5) {
                        const sample = clamp(raw, 0.5, 1.1);
                        c.timerRate = c.timerRate === null ? sample : c.timerRate * 0.5 + sample * 0.5;
                        globalTimerRate = clamp(globalTimerRate * 0.8 + sample * 0.2, 0.5, 1.1);
                    }
                }
                const maxWait = o.timers.cdMax.value * 60000 * 1.5;
                // Сервер может перестать обновлять надпись, когда мы далеко, — тогда она «замерзает»
                // на старом значении. Отсчитываем от момента, когда текст последний раз менялся,
                // иначе далёкие сундуки навсегда казались бы на долгой перезарядке.
                if (t.text !== c.timerText || !c.timerChangedAt || c.lastTimerSeen < now - 3000) c.timerChangedAt = now;
                const fresh = now - c.timerChangedAt < 2500;
                const readyAt = c.timerChangedAt + Math.min(maxWait, t.ms / timerRate(c));
                if (c.source !== "timer" || Math.abs(c.readyAt - readyAt) > 5000) infoChanged = true;
                if (fresh && c.lootedAt && now - c.lootedAt < 60000 && c.learnedCd === null) {
                    const cd = now - c.lootedAt + t.ms / timerRate(c);
                    const lo = o.timers.cdMin.value * 60000 * 0.5, hi = o.timers.cdMax.value * 60000 * 3;
                    if (cd >= lo && cd <= hi) c.learnedCd = cd;
                }
                const seenD = dist(me, {
                    x: tm_x(t),
                    y: t.pos.y,
                    z: tm_z(t)
                });
                if (fresh) {
                    timerSeenCount++;
                    if (seenD > timerSeenMax) timerSeenMax = seenD;
                    c.seenAt = now;
                    // Таймер видим — сундук точно «варденский». Снимаем возможный пропуск,
                    // иначе настоящий сундук мог остаться проигнорированным (таймер не прочитался раньше).
                    if (c.blockedUntil > now || c.emptyStreak) {
                        c.blockedUntil = 0;
                        c.blockKind = "";
                        c.blockedFrom = null;
                        c.emptyStreak = 0;
                    }
                }
                c.nearSince = null;
                c.source = "timer";
                c.readyAt = readyAt;
                c.zeroAt = readyAt;
                c.lastTimerSeen = now;
                c.lastTimerMs = t.ms;
                c.timerText = t.text;
                continue;
            }
            const d = dist(me, center(c));
            // реальная дальность видимости таймеров (учится сама), но не больше настройки
            const effVis = effVisNow();
            // если таймер раньше видели и до конца ещё далеко — пропажа таймера издалека
            // ничего не значит (он мог просто не прогрузиться), верим только вблизи
            const trustAbsence = c.source !== "timer" || c.readyAt - now < 20000 || d <= 4.5;
            if (d <= effVis && trustAbsence) {
                c.nearSince ??= now;
                // таймер только что дошёл до нуля и пропал — долго не ждём, иначе другие успеют раньше
                const w = c.zeroAt > 0 && Math.abs(now - c.zeroAt) < 4000 && d <= o.open.distance.value + 2 ? Math.min(waitMs, 150) : waitMs;
                const junk = c.junkAt > 0 && c.lastTimerSeen < c.junkAt && now - c.junkAt < cooldownMs(c);
                if (now - c.nearSince >= w && now - c.lastTimerSeen >= w && now - c.lootedAt >= LOOT_GRACE_MS && now - c.emptyAt >= emptyHoldMs() && !junk) {
                    if (c.source !== "ready") {
                        c.source = "ready";
                        c.readyAt = now;
                        infoChanged = true;
                    }
                    c.seenAt = now;
                }
            } else {
                c.nearSince = null;
            }
        }
    };
    // ---------- открытие и лут ----------
    /**
         * Окно — свой инвентарь? В ProtoHax открытый инвентарь в openContainer может быть
         * отдельным объектом (не player.inventory), поэтому смотрим ещё на тип и номер окна.
         */ const isOwnInv = (c)=>{
        if (!c) return false;
        if (c === player.inventory) return true;
        try {
            const k = c;
            const t = String(k.type), id = String(k.id);
            return t === "inventory" || t === "-1" || id === "inventory" || id === "0";
        } catch  {
            return false;
        }
    };
    /** Свой инвентарь сейчас открыт нами (для еды/зелья), а не игроком. */ const invOursNow = ()=>invOurs || eat.weOpened || invClosingAt > 0 && Date.now() - invClosingAt < 6000;
    /** Игрок сам открыл свой инвентарь, другой контейнер или форму — сундуки не трогаем. */ const userBusy = ()=>{
        const st = session.itemState;
        if (st.openForm) return true;
        const c = st.openContainer;
        if (!c) return false;
        if (isOwnInv(c)) return !invOursNow();
        return !ourChestOpen;
    };
    const faceToward = (c)=>{
        const e = eye(), m = center(c);
        const dx = e.x - m.x, dy = e.y - m.y, dz = e.z - m.z;
        const ax = Math.abs(dx), ay = Math.abs(dy), az = Math.abs(dz);
        if (ay >= ax && ay >= az) return dy > 0 ? 1 : 0;
        if (ax >= az) return dx > 0 ? 5 : 4;
        return dz > 0 ? 3 : 2;
    };
    const FACE_POINT = {
        0: {
            x: 0.5,
            y: 0,
            z: 0.5
        },
        1: {
            x: 0.5,
            y: 1,
            z: 0.5
        },
        2: {
            x: 0.5,
            y: 0.5,
            z: 0
        },
        3: {
            x: 0.5,
            y: 0.5,
            z: 1
        },
        4: {
            x: 0,
            y: 0.5,
            z: 0.5
        },
        5: {
            x: 1,
            y: 0.5,
            z: 0.5
        }
    };
    // ---------- куда смотрим на сундуке ----------
    const chestBox = (c)=>{
        const p = blockPos(c);
        let full = false;
        try {
            full = session.levelState.getBlock(p.x, p.y, p.z).name.includes("barrel");
        } catch  {}
        return full ? {
            x0: p.x,
            y0: p.y,
            z0: p.z,
            x1: p.x + 1,
            y1: p.y + 1,
            z1: p.z + 1
        } : {
            x0: p.x + 0.0625,
            y0: p.y,
            z0: p.z + 0.0625,
            x1: p.x + 0.9375,
            y1: p.y + 0.875,
            z1: p.z + 0.9375
        };
    };
    /** Случайная точка на видимой грани сундука — не всегда в одно и то же место. */ const pickAimPoint = (c)=>{
        const b = chestBox(c), f = faceToward(c);
        const r = (lo, hi)=>lo + (hi - lo) * (0.3 + Math.random() * 0.4);
        const mx = r(b.x0, b.x1), my = r(b.y0, b.y1), mz = r(b.z0, b.z1);
        switch(f){
            case 1:
                return {
                    x: mx,
                    y: b.y1,
                    z: mz
                };
            case 0:
                return {
                    x: mx,
                    y: b.y0,
                    z: mz
                };
            case 2:
                return {
                    x: mx,
                    y: my,
                    z: b.z0
                };
            case 3:
                return {
                    x: mx,
                    y: my,
                    z: b.z1
                };
            case 4:
                return {
                    x: b.x0,
                    y: my,
                    z: mz
                };
            default:
                return {
                    x: b.x1,
                    y: my,
                    z: mz
                };
        }
    };
    const chestPoint = (c)=>{
        if (!chestAim || chestAim.idx !== c.idx) chestAim = {
            idx: c.idx,
            point: pickAimPoint(c)
        };
        return chestAim.point;
    };
    /** Попадает ли прицел (луч из глаз) в сундук. Возвращает грань и точку клика. */ const rayHit = (c, rot)=>{
        const e = eye(), b = chestBox(c);
        const ya = rot.yaw * Math.PI / 180, pa = rot.pitch * Math.PI / 180;
        const d = {
            x: -Math.sin(ya) * Math.cos(pa),
            y: -Math.sin(pa),
            z: Math.cos(ya) * Math.cos(pa)
        };
        let t0 = -Infinity, t1 = Infinity, axis = -1;
        const lo = [
            b.x0,
            b.y0,
            b.z0
        ], hi = [
            b.x1,
            b.y1,
            b.z1
        ], o3 = [
            e.x,
            e.y,
            e.z
        ], d3 = [
            d.x,
            d.y,
            d.z
        ];
        for(let k = 0; k < 3; k++){
            if (Math.abs(d3[k]) < 1e-9) {
                if (o3[k] < lo[k] || o3[k] > hi[k]) return null;
                continue;
            }
            let a = (lo[k] - o3[k]) / d3[k], bb = (hi[k] - o3[k]) / d3[k];
            if (a > bb) [a, bb] = [
                bb,
                a
            ];
            if (a > t0) {
                t0 = a;
                axis = k;
            }
            t1 = Math.min(t1, bb);
        }
        if (t0 > t1 || t1 < 0 || t0 > o.open.distance.value + 0.5 || axis < 0) return null;
        const at = {
            x: e.x + d.x * t0,
            y: e.y + d.y * t0,
            z: e.z + d.z * t0
        };
        const face = axis === 0 ? d.x > 0 ? 4 : 5 : axis === 1 ? d.y < 0 ? 1 : 0 : d.z > 0 ? 2 : 3;
        return {
            face,
            at
        };
    };
    const sentRot = ()=>{
        const r = player.serverSideRotation;
        return {
            pitch: r.x,
            yaw: r.y
        };
    };
    /** Подготовка к открытию: доводим прицел до сундука (по возможности — не останавливаясь). */ /** Пора открывать сундук с таймером «к нулю»: чуть раньше и несколько секунд после. */ const preOpenDue = (c, now)=>{
        if (!inZeroWin(c, now)) return false;
        if (now - c.zeroAt < zeroDelayMs() - PRE_OPEN_MS) return false;
        if (preOpen.idx !== c.idx || Math.abs(preOpen.zero - c.zeroAt) > 2500) preOpen = newPreOpen(c.idx, c.zeroAt);
        return preOpen.tries < o.zero.tries.value && now >= preOpen.nextAt;
    };
    const startOpen = (c, now, pre = false)=>{
        target = c;
        openIsPre = pre;
        const b = session.hasBaritone ? session.baritone : null;
        const moving = !!b && b.isPathing && motion.speed > 0.08 && motion.heading !== null;
        const ahead = moving && Math.abs(wrap180(lookAt(eye(), center(c)).yaw - motion.heading)) < 55;
        keepMoving = o.open.onTheGo.value && o.look.smooth.value && ahead && !climbNow;
        if (!keepMoving) stopMoving();
        if (o.look.smooth.value && o.look.aimChest.value) {
            state = "aiming";
            aimStartedAt = now;
            hitTicks = 0;
            reactTicks = Math.random() < 0.35 ? 2 : 1; // «реакция» 50–100 мс
            lookTarget = chestPoint(c);
            return;
        }
        sendOpen(c, now);
    };
    /** Клик по сундуку: по грани и точке, куда реально смотрит прицел (если смотрит). */ const clickChest = (c)=>{
        const p = blockPos(c);
        const hit = o.look.smooth.value ? rayHit(c, sentRot()) : null;
        const face = hit ? hit.face : faceToward(c);
        const click = hit ? {
            x: clamp(hit.at.x - p.x, 0, 1),
            y: clamp(hit.at.y - p.y, 0, 1),
            z: clamp(hit.at.z - p.z, 0, 1)
        } : FACE_POINT[face];
        // иногда «мажем» мимо: кликаем по воздуху/неполной точке рядом, сундук не откроется —
        // в следующий тик startOpen вызовется заново и попадёт нормально
        if (!missArmed && rollMiss()) {
            missArmed = true;
            const off = {
                x: clamp(click.x + rnd(-0.35, 0.35), 0, 1),
                y: clamp(click.y + rnd(-0.1, 0.25), 0, 1),
                z: clamp(click.z + rnd(-0.35, 0.35), 0, 1)
            };
            player.interactBlock(new utils.Vector3(p.x, p.y + 1, p.z), face, true, false, off);
            return;
        }
        missArmed = false;
        player.interactBlock(new utils.Vector3(p.x, p.y, p.z), face, true, false, click);
    };
    const sendOpen = (c, now)=>{
        if(autoMode() && o.search.hiddenChests.value && !canOpen(c)) {
            if(keepMoving) stopMoving();
            keepMoving=false; ourChestOpen=false; target=null; state="idle";
            return;
        }
        state = "opening";
        loot = newLoot(now);
        // ноль таймера, к которому открываем, — запоминаем сейчас: после открытия таймер может смениться
        loot.zero = openIsPre ? preOpen.idx === c.idx && preOpen.zero ? preOpen.zero : c.zeroAt : 0;
        openSentAt = now;
        openTries++;
        ourChestOpen = true;
        lastOpenAttempt = {
            idx: c.idx,
            at: now
        };
        clickChest(c);
    };
    const containerMatches = (cont, c)=>{
        if (isOwnInv(cont)) return false;
        const p = blockPos(c);
        try {
            const k = cont.coordinates;
            return !k || Math.abs(k.x - p.x) <= 1.5 && Math.abs(k.y - p.y) <= 1.5 && Math.abs(k.z - p.z) <= 1.5;
        } catch  {
            return true;
        }
    };
    const findDest = (stack)=>findInvDest(stack, stack.amount, loot.reserved, Date.now());
    // ---------- Geyser: сундук и инвентарь читаем сырыми пакетами ----------
    // Сервер за Geyser: реестр session.itemState.items пуст, клиент не строит ItemStack (нет .definition),
    // поэтому cont.content и player.inventory.content для таких предметов пусты. Читаем inventory_content /
    // inventory_slot сами, а переносим пакетом item_stack_request (форма снята с живого ручного переноса).
    const RAW = {
        invWindow: "inventory", // window_id своего инвентаря (дамп)
        invSize: 36, // хотбар 9 + основной 27
        srcContainer: "container", // container_id сундука (дамп)
        // container_id назначения в своём инвентаре: значение из списка в notes; именно для направления
        // «сундук → инвентарь» отдельно не подтверждено — если сервер отклонит первый же перенос, смотри сюда.
        dstContainer: "hotbar_and_inventory"
    };
    const wkey = (v)=>String(v === "first" ? 1 : v);
    const rawName = (nid)=>{
        try {
            const d = session.itemState.items.get(nid);
            if (d && typeof d.name === "string" && d.name) return d.name;
        } catch  {}
        return `id${nid}`; // id сервер-залежні: ресурс без NBT опознаётся как id419, id-739 и т.п.
    };
    const rawNbtOf = (raw)=>{
        try {
            const ex = raw.extra;
            if (!ex || !ex.has_nbt || !ex.nbt) return undefined;
            return nbt.simplify(ex.nbt.nbt ?? ex.nbt);
        } catch  {
            return undefined;
        }
    };
    const rawHash = (v)=>{
        if (v === undefined) return 0;
        let str = "";
        try {
            str = JSON.stringify(v, (_k, x)=>typeof x === "bigint" ? x.toString() : x) ?? "";
        } catch  {
            return 1;
        }
        let h = 5381;
        for(let i = 0; i < str.length; i++)h = (h * 33 ^ str.charCodeAt(i)) | 0;
        return h;
    };
    /** Предмет из сырого пакета в том виде, который понимают itemMatches / itemLabel / noteStack. */ class RawStack {
        constructor(raw){
            this.raw = raw;
            this.definition = {
                name: rawName(raw.network_id),
                runtimeId: raw.network_id,
                maxStack: 64
            };
            this.amount = raw.count;
            this.metadata = raw.metadata ?? 0;
            this._nbt = undefined;
            this._nbtDone = false;
            this._hash = undefined;
        }
        get simplifiedNbt() {
            if (!this._nbtDone) {
                this._nbt = rawNbtOf(this.raw);
                this._nbtDone = true;
            }
            return this._nbt;
        }
        get nbtHash() {
            if (this._hash === undefined) this._hash = rawHash(this.simplifiedNbt);
            return this._hash;
        }
        get stackId() {
            return this.raw.has_stack_id ? this.raw.stack_id : 0;
        }
    }
    const mkStack = (raw)=>raw && typeof raw.network_id === "number" && raw.network_id !== 0 && raw.count > 0 ? new RawStack(raw) : undefined;
    const rawInv = {
        seen: false,
        slots: new Array(RAW.invSize).fill(undefined),
        stamp: new Array(RAW.invSize).fill(0),
        srv: new Array(RAW.invSize).fill(0) // когда слот последний раз пришёл ОТ СЕРВЕРА (клиент про него знает)
    };
    const rawChest = {
        windowId: null,
        type: "",
        coords: null,
        open: false,
        seen: false,
        slots: [],
        stamp: [],
        srv: [],
        size: 0
    };
    // Клиент не знает про наши запросы и игнорирует ответы на них — поэтому окно «не двигается».
    // Шлём ему inventory_slot сами (sendIncomingPacket), но только для слотов, которых сервер клиенту не присылал.
    const rawTpl = {
        slot: {
            inv: null,
            chest: null
        },
        content: {
            inv: null,
            chest: null
        },
        empty: null
    };
    let rawEchoOn = true;
    let rawEchoing = false;
    const rawBody = (packet)=>{
        const b = {};
        for (const k of Object.keys(packet)){
            if (typeof packet[k] === "function" || k === "isIncoming" || k === "isInjected") continue;
            b[k] = packet[k];
        }
        return b;
    };
    const rawSetInv = (slot, raw, now)=>{
        if (!(slot >= 0 && slot < RAW.invSize)) return;
        rawInv.slots[slot] = mkStack(raw);
        rawInv.stamp[slot] = now;
    };
    const rawSetChest = (slot, raw, now)=>{
        if (!(slot >= 0 && slot < 256)) return;
        rawChest.slots[slot] = mkStack(raw);
        rawChest.stamp[slot] = now;
        rawChest.size = Math.max(rawChest.size, slot + 1);
    };
    const rawOnContent = (packet, now)=>{
        const wid = wkey(packet.window_id);
        const items = Array.isArray(packet.input) ? packet.input : [];
        if (!rawTpl.empty) rawTpl.empty = items.find((it)=>it && it.network_id === 0) ?? null;
        if (wid === RAW.invWindow) {
            rawTpl.content.inv = rawBody(packet);
            for(let i = 0; i < RAW.invSize; i++){
                rawSetInv(i, items[i], now);
                rawInv.srv[i] = now;
            }
            // меньше 36 записей — полной картины нет, свободные слоты считать нельзя
            if (items.length >= RAW.invSize) rawInv.seen = true;
            else dbg(`inventory_content своего инвентаря короткий (${items.length}) — не использую`);
            return;
        }
        if (rawChest.open && wid === wkey(rawChest.windowId)) {
            rawTpl.content.chest = rawBody(packet);
            rawChest.slots = [];
            rawChest.stamp = [];
            rawChest.srv = [];
            rawChest.size = items.length;
            for(let i = 0; i < items.length; i++){
                rawSetChest(i, items[i], now);
                rawChest.srv[i] = now;
            }
            rawChest.seen = true;
        }
    };
    const rawChestMatches = (c)=>{
        if (!rawChest.open) return false;
        const k = rawChest.coords;
        if (!k) return true;
        const p = blockPos(c);
        return Math.abs(k.x - p.x) <= 1.5 && Math.abs(k.y - p.y) <= 1.5 && Math.abs(k.z - p.z) <= 1.5;
    };
    /** Читать сундук сырыми пакетами: реестр предметов пуст, либо клиент не построил ни одного предмета, а в окне они есть. */ const rawMode = (trackerContent)=>{
        const m = o.loot.rawMode.value;
        if (m === "Сырые пакеты") return true;
        if (m === "Клиент") return false;
        try {
            if (session.itemState.items.size === 0) return true;
        } catch  {}
        return rawChest.seen && rawChest.slots.some(Boolean) && !trackerContent.some(Boolean);
    };
    /** Куда положить: только пустой слот по свежему сырому состоянию (руку не трогаем). null — места нет, undefined — состояние инвентаря неизвестно. */ const rawFindDest = ()=>{
        if (!rawInv.seen) return undefined;
        const hand = player.inventory.selectedSlot;
        const order = [];
        for(let s = 9; s < RAW.invSize; s++)order.push(s);
        for(let s = 0; s < 9; s++)order.push(s);
        for (const s of order){
            if (s === hand) continue;
            if (!rawInv.slots[s]) return {
                slot: s,
                amount: 0
            };
        }
        return null;
    };
    // id запросов: отрицательные нечётные (-1, -3, ...); идём ниже всего, что уже отправил реальный клиент
    let rawReqId = -1;
    const rawSendMove = (chestSlot, stack, invSlot, now)=>{
        const id = rawReqId;
        rawReqId -= 2;
        session.connection.sendOutgoingPacket("item_stack_request", {
            requests: [
                {
                    request_id: id,
                    actions: [
                        {
                            type_id: "place",
                            legacy_type_id: 1,
                            count: stack.amount,
                            source: {
                                slot_type: {
                                    container_id: RAW.srcContainer
                                },
                                slot: chestSlot,
                                stack_id: stack.stackId
                            },
                            destination: {
                                slot_type: {
                                    container_id: RAW.dstContainer
                                },
                                slot: invSlot,
                                stack_id: 0 // слот пустой — подтверждено дампом
                            }
                        }
                    ],
                    custom_names: [],
                    cause: -1
                }
            ]
        });
        return {
            id,
            chestSlot,
            invSlot,
            count: stack.amount,
            nid: stack.definition.runtimeId,
            raw: stack.raw,
            sentAt: now,
            okAt: 0
        };
    };
    /** Разбор item_stack_response по нашему запросу; подробности по слотам — только если пришли в ожидаемой форме. */ const rawOnResponse = (r, rq, now)=>{
        if (r.status !== "ok") {
            loot.rawFail = `статус ${String(r.status)}`;
            return;
        }
        rq.okAt = now;
        try {
            for (const cn of Array.isArray(r.containers) ? r.containers : []){
                const cid = String(cn?.slot_type?.container_id ?? "");
                for (const sl of Array.isArray(cn?.slots) ? cn.slots : []){
                    const slot = Number(sl.slot), cnt = Number(sl.count);
                    if (!Number.isFinite(slot) || !Number.isFinite(cnt)) continue;
                    const sid = sl.item_stack_id ?? sl.stack_id;
                    if (cid === RAW.srcContainer) {
                        const cur = rawChest.slots[slot];
                        if (cnt <= 0) rawSetChest(slot, undefined, now);
                        else if (cur) rawSetChest(slot, {
                            ...cur.raw,
                            count: cnt
                        }, now);
                    } else if (cid === RAW.dstContainer || cid === "hotbar") {
                        const base = rawInv.slots[slot]?.raw ?? (slot === rq.invSlot ? rq.raw : undefined);
                        if (base && cnt > 0) rawSetInv(slot, {
                            ...base,
                            count: cnt,
                            has_stack_id: sid !== undefined ? true : base.has_stack_id,
                            stack_id: sid !== undefined ? sid : base.stack_id
                        }, now);
                    }
                }
            }
        } catch (e) {
            dbg(`Не разобрал containers в item_stack_response: ${e instanceof Error ? e.message : String(e)}`);
        }
    };
    /** Показать клиенту состояние слота (kind: "inv" | "chest"). */ const rawEcho = (kind, slot, stack)=>{
        if (!rawEchoOn || !o.loot.showTransfer.value) return;
        const t = rawTpl.slot[kind], cont = rawTpl.content[kind];
        let body;
        if (t) body = {
            ...t
        };
        else if (cont) {
            body = {
                ...cont
            };
            delete body.input;
        } else {
            dbg(`Клиенту слот ${kind}:${slot} не показан: нет шаблона пакета`);
            return;
        }
        if (kind === "chest") body.window_id = rawChest.windowId; // шаблон мог прийти от прошлого сундука
        body.slot = slot;
        body.item = stack ? stack.raw : rawTpl.empty ?? {
            network_id: 0
        };
        try {
            rawEchoing = true;
            session.connection.sendIncomingPacket("inventory_slot", body);
        } catch (e) {
            rawEchoOn = false;
            dbg(`sendIncomingPacket(inventory_slot) не удался, показ отключён: ${e instanceof Error ? e.message : String(e)}`);
        } finally{
            rawEchoing = false;
        }
    };
    const rawClose = ()=>{
        try {
            session.connection.sendOutgoingPacket("container_close", {
                window_id: rawChest.windowId,
                window_type: rawChest.type || "container",
                server: false
            });
        } catch (e) {
            dbg(`container_close не отправился: ${e instanceof Error ? e.message : String(e)}`);
        }
        rawChest.open = false;
    };
    const closeChest = ()=>{
        if (!ourChestOpen) return;
        ourChestOpen = false;
        try {
            const c = session.itemState.openContainer;
            if (c && !isOwnInv(c)) session.itemState.closeContainer();
            else if (!c && !loot.cont && rawChest.open) rawClose();
        } catch  {}
    };
    const finishLoot = (c, now)=>{
        closeChest();
        chestAim = null;
        c.loots++;
        c.lootedAt = now;
        c.zeroAt = 0;
        openIsPre = false;
        c.source = "estimate";
        c.readyAt = now + cooldownMs(c);
        c.nearSince = null;
        c.failCount = 0;
        c.emptyAt = 0;
        c.opens = [];
        c.emptyStreak = 0;
        stats.loots++;
        lastLootedIdx = c.idx;
        leftChestAt = now;
        target = null;
        state = "idle";
    };
    const countItems = (content)=>content.reduce((n, it)=>n + (it ? it.amount : 0), 0);
    /** Сундук открылся, но пустой — он ещё на перезарядке, ждём его таймер. */ const markEmpty = (c, now)=>{
        closeChest();
        chestAim = null;
        c.emptyAt = now;
        // автопоиск: пустой сундук, над которым ни разу не было таймера, — скорее всего, не сундук вардена.
        // Пропускаем его мягче, чем раньше: таймер мог не прочитаться (далеко/не прогрузился), а из-за
        // жёсткого пропуска скрипт переставал видеть настоящий сундук. Увидели таймер — пропуск снят.
        if (autoMode() && c.loots === 0 && c.lastTimerSeen === 0) {
            c.emptyStreak++;
            if (c.emptyStreak >= 3) {
                const min = Math.min(10, 2 * c.emptyStreak - 2); // 4, 6, 8, 10 мин
                block(c, now, min * 60000, "other");
                (c.emptyStreak === 3 ? say : dbg)(`Сундук #${c.idx + 1} пустой и без таймера — похоже, не сундук вардена, пропускаю на ${min} мин.`);
            }
        }
        if (c.source === "ready" || c.source === "unknown") c.source = "unknown";
        target = null;
        state = "idle";
    };
    /** Фильтр лута: 0 — не берём, 1 — берём, 2 — ценное. */ const lootFilter = ()=>{
        const list = (v)=>v.filter((t)=>t.trim());
        const white = list(o.loot.white.value), black = list(o.loot.black.value), val = list(o.loot.valuable.value);
        if (!white.length && !black.length && !val.length) return (_)=>1;
        return (it)=>{
            if (black.length && itemMatches(it, black)) return 0;
            if (val.length && itemMatches(it, val)) return 2;
            if (white.length && !itemMatches(it, white)) return 0;
            return 1;
        };
    };
    const lootTick = (c, now)=>{
        let cont = session.itemState.openContainer;
        // скрытое окно: клиент мог «закрыть» его у себя, а на сервере оно ещё открыто
        if (!cont && loot.hidden && loot.cont && !loot.serverClosed && now - loot.startedAt < 8000) cont = loot.cont;
        const zero = loot.zero || c.zeroAt || (preOpen.idx === c.idx ? preOpen.zero : 0);
        // Geyser: объекта окна у клиента может не быть, но сырое окно сундука открыто
        const rawOnly = !cont && rawChest.open && rawChestMatches(c);
        if (!cont && !rawOnly || cont && isOwnInv(cont)) {
            ourChestOpen = false;
            if (loot.items > 0) finishLoot(c, now);
            else if (openIsPre) {
                // открыли к нулю, а окно закрылось (сервер закрыл?) — ждём и открываем снова
                if (loot.contentAt && !loot.sawItems && zero) {
                    learnRefill("lower", loot.contentAt - 50 - zero);
                    preOpen.emptyMs = now - zero;
                }
                openIsPre = false;
                preOpen.nextAt = Math.max(preOpen.nextAt, now + o.zero.reopen.value * 1000);
                target = c;
                state = "waiting";
            } else {
                dbg(`Окно сундука #${c.idx + 1} закрылось само (сервер закрыл: ${loot.serverClosed ? "да" : "нет"})`);
                block(c, now, 5000, "other");
                target = null;
                state = "idle";
            }
            return;
        }
        const trackerContent = cont ? cont.content : [];
        if (!loot.raw && rawMode(trackerContent)) {
            loot.raw = true;
            dbg(`#${c.idx + 1}: реестр предметов клиента пуст (Geyser) — читаю и переношу сырыми пакетами`);
        }
        const content = loot.raw ? rawChest.slots : trackerContent;
        const total = countItems(content);
        if (total > 0 && !loot.sawItems && openIsPre && zero) {
            // лут появился — запоминаем, через сколько после нуля его кладёт сервер
            if (loot.emptySeenAt) learnRefill("exact", (loot.contentAt > loot.emptySeenAt ? loot.contentAt : now - 25) - zero);
            else learnRefill("upper", (loot.contentAt || now) - zero, preOpen.tries <= 1);
        }
        if (total > 0) loot.sawItems = true;
        if (loot.lastCount >= 0 && total < loot.lastCount) {
            const taken = loot.lastCount - total;
            loot.items += taken;
            stats.items += taken;
            loot.lastChange = now;
            loot.pending.clear();
        }
        loot.lastCount = total;
        // что берём: фильтр лута, ценное — первым
        const filt = lootFilter();
        const kinds = new Map();
        let wanted = 0;
        for(let slot = 0; slot < content.length; slot++){
            const it = content[slot];
            if (!it) continue;
            noteStack(it);
            const k = filt(it);
            kinds.set(slot, k);
            if (k) wanted += it.amount;
        }
        if (o.loot.showIds.value && !loot.idsShown && total > 0) {
            loot.idsShown = true;
            const sum = new Map();
            for (const it of content){
                if (!it) continue;
                const k = it.definition.name.replace(/^minecraft:/, "");
                const lbl = itemLabel(it);
                const key = lbl === k ? k : `${k} (${lbl})`;
                sum.set(key, (sum.get(key) ?? 0) + it.amount);
            }
            say(`Сундук #${c.idx + 1}: ${[...sum].slice(0, 15).map(([k, n])=>`${k} ×${n}`).join(", ")}${sum.size > 15 ? ", …" : ""}`);
        }
        if (loot.raw) {
            // один перенос за раз: следующий — только после ok И подтверждения фактом (слот инвентаря обновился)
            const rq = loot.rawReq;
            if (!loot.rawFail && rq) {
                if (!rq.okAt) {
                    if (now - rq.sentAt > o.loot.respSec.value * 1000) loot.rawFail = "нет item_stack_response";
                    else return;
                } else {
                    const inv = rawInv.slots[rq.invSlot];
                    const seenInv = !!inv && inv.definition.runtimeId === rq.nid && rawInv.stamp[rq.invSlot] >= rq.sentAt;
                    if (!seenInv && now - rq.okAt < o.loot.confirmMs.value) return;
                    if (!seenInv) {
                        // inventory_slot не пришёл: принимаем по ok, слот помечаем занятым (stack_id новой стопки неизвестен)
                        rawSetInv(rq.invSlot, {
                            ...rq.raw,
                            count: rq.count,
                            has_stack_id: false,
                            stack_id: 0
                        }, now);
                    }
                    dbg(`#${c.idx + 1}: перенос ${rq.chestSlot} → ${rq.invSlot} ${seenInv ? "подтверждён inventory_slot" : `принят по ok (inventory_slot не пришёл за ${o.loot.confirmMs.value} мс)`}`);
                    const ch = rawChest.slots[rq.chestSlot];
                    if (ch && ch.definition.runtimeId === rq.nid && (rawChest.stamp[rq.chestSlot] ?? 0) < rq.sentAt) rawSetChest(rq.chestSlot, undefined, now);
                    // клиент про перенос не знает — показываем его, если сервер сам этих слотов клиенту не присылал
                    if ((rawChest.srv[rq.chestSlot] ?? 0) < rq.sentAt) rawEcho("chest", rq.chestSlot, rawChest.slots[rq.chestSlot]);
                    if ((rawInv.srv[rq.invSlot] ?? 0) < rq.sentAt) rawEcho("inv", rq.invSlot, rawInv.slots[rq.invSlot]);
                    loot.rawReq = null;
                    loot.lastChange = now;
                    return; // пересчитаем сундук уже по обновлённому состоянию
                }
            }
            if (loot.rawFail) {
                const q = loot.rawReq;
                report(`Сервер не принял перенос из сундука #${c.idx + 1}`, `${loot.rawFail}; слот сундука ${q ? q.chestSlot : "?"}, слот инвентаря ${q ? q.invSlot : "?"}, container_id назначения "${RAW.dstContainer}"`);
                loot.rawReq = null;
                loot.errors++;
                if (loot.items > 0) finishLoot(c, now);
                else {
                    closeChest();
                    block(c, now, 60000, "other");
                    target = null;
                    state = "idle";
                }
                return;
            }
        }
        if (total === 0 && !loot.sawItems) {
            if (loot.contentAt && !loot.emptySeenAt) loot.emptySeenAt = now;
            let waitFor = loot.contentAt ? 400 : 1500;
            if (openIsPre) {
                // пока держали окно, над сундуком снова длинный таймер — его залутал кто-то другой
                // (только когда содержимое уже пришло: некоторые серверы сбрасывают таймер сразу при открытии)
                if (loot.contentAt && c.source === "timer" && c.lastTimerSeen > loot.startedAt && c.zeroAt - now > 5000) {
                    openIsPre = false;
                    closeChest();
                    dbg(`#${c.idx + 1}: сундук успел залутать кто-то другой — ищу следующий`);
                    target = null;
                    state = "idle";
                    return;
                }
                // открыли к нулю таймера — лут может появиться прямо в открытом окне: держим его
                const giveUpAt = zero + o.zero.giveUp.value * 1000;
                const holdUntil = Math.min(giveUpAt, loot.startedAt + holdMs());
                waitFor = Math.max(waitFor, holdUntil - loot.startedAt);
            }
            if (now - loot.startedAt < waitFor) return;
            if (openIsPre) {
                if (loot.contentAt && zero) {
                    learnRefill("lower", loot.contentAt - 50 - zero);
                    preOpen.emptyMs = now - zero;
                }
                openIsPre = false;
                closeChest();
                preOpen.nextAt = now + o.zero.reopen.value * 1000;
                target = c;
                state = "waiting";
                dbg(`#${c.idx + 1} открыл к нулю таймера, но лута ещё нет — открою снова через ${o.zero.reopen.value} с`);
                return;
            }
            markEmpty(c, now);
            return;
        }
        if (total === 0 || wanted === 0) {
            // всё нужное забрали (осталось только то, что не берём)
            if (!loot.emptySince) loot.emptySince = now;
            if (now - loot.emptySince >= 250) {
                if (total > 0) {
                    c.junkAt = now;
                    dbg(`#${c.idx + 1}: оставил ${total} шт. ненужного`);
                }
                finishLoot(c, now);
            }
            return;
        }
        loot.emptySince = 0;
        const baseDelay = o.loot.delay.value + loot.extraDelay;
        const delay = baseDelay > 0 ? Math.max(1, baseDelay + loot.jitter) : 0;
        if (now - loot.lastMove < delay * 50) return;
        // как человек: обычно по порядку, но иногда «перескакивает» на соседний предмет
        const cands = [], vals = [];
        for(let slot = 0; slot < content.length; slot++){
            const k = kinds.get(slot);
            if (!k) continue;
            if ((loot.pending.get(slot) ?? 0) > now) continue;
            if ((loot.retries.get(slot) ?? 0) >= 4) continue;
            if (k === 2 && o.loot.valuableFirst.value) vals.push(slot);
            else if (cands.length < 4) cands.push(slot);
        }
        if (cands.length > 1 && Math.random() < 0.3) {
            const k = 1 + Math.floor(Math.random() * (cands.length - 1));
            [cands[0], cands[k]] = [
                cands[k],
                cands[0]
            ];
        }
        for (const slot of vals.concat(cands).slice(0, 1)){
            const stack = content[slot];
            const dest = loot.raw ? rawFindDest() : findDest(stack);
            if (dest === undefined) {
                // Geyser: своё содержимое инвентаря неизвестно (inventory_content пришёл до включения скрипта)
                if (!loot.rawNoInvAt) loot.rawNoInvAt = now;
                if (now - loot.rawNoInvAt < 3000) return;
                report("Не знаю свободные слоты инвентаря", "inventory_content не приходил после включения скрипта — включи AutoWarden до входа на сервер или перезайди");
                closeChest();
                block(c, now, 60000, "other");
                target = null;
                state = "idle";
                return;
            }
            if (!dest) {
                finishLoot(c, now);
                state = "full";
                stopMoving();
                say("Инвентарь полон — останавливаюсь.");
                disableSelf();
                return;
            }
            let moved = 0;
            try {
                if (loot.raw) {
                    loot.rawReq = rawSendMove(slot, stack, dest.slot, now);
                    moved = stack.amount;
                    dbg(`#${c.idx + 1}: слот сундука ${slot} → инвентарь ${dest.slot}: ${itemLabel(stack)}`);
                } else moved = safeMove(cont, slot, player.inventory, dest.slot, dest.amount);
            } catch (e) {
                loot.errors++;
                report("Не получилось взять предмет", e);
                if (loot.raw) loot.rawFail = e instanceof Error ? e.message : String(e);
            }
            // по частям (большая стопка) — это не повтор
            if (!(moved > 0 && moved < stack.amount)) loot.retries.set(slot, (loot.retries.get(slot) ?? 0) + 1);
            loot.pending.set(slot, now + 600);
            loot.reserved.set(dest.slot, now + 600);
            loot.lastMove = now;
            loot.jitter = [
                -1,
                0,
                0,
                1
            ][Math.floor(Math.random() * 4)]; // в среднем та же задержка
            return;
        }
        if (now - loot.lastChange > 3000) {
            report(`Не получается забрать предметы из сундука #${c.idx + 1}`, `ошибок сервера ${loot.errors}, осталось ${total} шт.`);
            if (loot.items > 0) finishLoot(c, now);
            else {
                closeChest();
                block(c, now, 60000, "other");
                target = null;
                state = "idle";
            }
        }
    };
    // ---------- авто-еда (параллельно с бегом) ----------
    // Слот в хотбаре НЕ переключаем (за это кикает). Как в Auto Perl FT: тихо
    // открываем инвентарь, меняем еду местами с предметом в руке, закрываем,
    // едим, затем возвращаем всё на места. Персонаж при этом продолжает бежать.
    const foodRank = (it)=>{
        if (!it) return -1;
        const prefs = o.autoEat.child.foods.value.map((f)=>(f.includes(":") ? f : `minecraft:${f}`).trim());
        return prefs.indexOf(it.definition.name);
    };
    const isFood = (it)=>foodRank(it) >= 0;
    const nameOf = (it)=>it ? `${it.definition.name}:${it.metadata ?? 0}` : "";
    const foodSlot = ()=>{
        const inv = player.inventory.content;
        const hand = player.inventory.selectedSlot;
        if (isFood(inv[hand])) return hand;
        let best = -1, bestRank = Infinity;
        for(let s = 0; s < Math.min(36, inv.length); s++){
            const r = foodRank(inv[s]);
            if (r >= 0 && r < bestRank) {
                best = s;
                bestRank = r;
            }
        }
        return best;
    };
    // ---------- инвентарь: свободные слоты, еда, зелья, что сдавать ----------
    const invSlots = ()=>Math.min(36, player.inventory.content.length);
    /** Свободные слоты (кроме слота в руке — руку держим свободной). */ const freeSlots = ()=>{
        const inv = player.inventory.content, hand = player.inventory.selectedSlot;
        let n = 0;
        for(let s = 0; s < invSlots(); s++)if (!inv[s] && s !== hand) n++;
        return n;
    };
    /** Зелье невидимости (обычное 3:00 или долгое 8:00); взрывные не берём — их не выпить. */ const isInvisPotion = (it)=>!!it && it.definition.name === "minecraft:potion" && (it.metadata === 7 || it.metadata === 8);
    const countWhere = (f)=>{
        const inv = player.inventory.content;
        let n = 0;
        for(let s = 0; s < invSlots(); s++){
            const it = inv[s];
            if (it && f(it)) n += it.amount;
        }
        return n;
    };
    const foodCount = ()=>countWhere((it)=>isFood(it));
    const potionCount = ()=>countWhere((it)=>isInvisPotion(it));
    const potionSlot = ()=>{
        const inv = player.inventory.content;
        const hand = player.inventory.selectedSlot;
        if (isInvisPotion(inv[hand])) return hand;
        for(let s = 0; s < invSlots(); s++)if (isInvisPotion(inv[s])) return s;
        return -1;
    };
    /** Невидимость ещё действует (с запасом 4 с, чтобы успеть выпить следующее зелье). */ const invisActive = (now)=>invisUntil > now + 4000;
    const keepNames = ()=>new Set(o.storage.child.keep.value.filter((t)=>t.trim()).map(itemId));
    /** Что НЕ сдаём: еду, зелья невидимости, «Не сдавать» и то, что лежало в хотбаре при включении. */ const depositSlots = ()=>{
        const inv = player.inventory.content, keep = keepNames(), out = [];
        for(let s = 0; s < invSlots(); s++){
            const it = inv[s];
            if (!it || isFood(it) || isInvisPotion(it) || keep.has(it.definition.name)) continue;
            if (s < 9 && hotbarSnap[s] === it.definition.name) continue;
            out.push(s);
        }
        return out;
    };
    const anyDeposit = ()=>depositSlots().length > 0;
    /** Куда положить предмет в свой инвентарь: сначала в такие же стопки, потом в пустые (хотбар — в последнюю очередь). */ const findInvDest = (stack, want, reserved, now)=>{
        const inv = player.inventory.content, n = invSlots();
        const free = (s)=>(reserved.get(s) ?? 0) <= now;
        // в слот руки ничего не кладём (если при включении он был пустой — и не докладываем)
        const hand = player.inventory.selectedSlot, handFree = !hotbarSnap[hand];
        noteStack(stack);
        for(let s = 0; s < n; s++){
            const it = inv[s];
            if (s === hand && handFree) continue;
            if (!it) continue;
            noteStack(it);
            const max = effMax(it);
            if (free(s) && it.canStackWith(stack) && it.amount < max) return {
                slot: s,
                amount: Math.min(want, max - it.amount)
            };
        }
        const order = [
            ...Array(n).keys()
        ].filter((s)=>s >= 9).concat([
            ...Array(Math.min(9, n)).keys()
        ]);
        for (const s of order)if (s !== hand && inv[s] === undefined && free(s)) return {
            slot: s,
            amount: want
        };
        return null;
    };
    // ---------- перенос предметов без «Cannot add amount more than maxStack» ----------
    // На некоторых серверах зелья и т.п. лежат стопками, а клиент считает, что больше 1 нельзя.
    const noteStack = (it)=>{
        if (!it) return;
        const n = it.definition.name;
        if (it.amount > (seenMax.get(n) ?? 0)) seenMax.set(n, it.amount);
    };
    const baseMax = (d)=>origMax.get(d) ?? d.maxStack;
    /** Сколько реально влезает в стопку: по клиенту или сколько видели на сервере. */ const effMax = (it)=>maxHackFailed ? baseMax(it.definition) : Math.max(baseMax(it.definition), seenMax.get(it.definition.name) ?? 0);
    const raiseMax = (d, n)=>{
        if (n <= d.maxStack || maxHackFailed) return;
        try {
            if (!origMax.has(d)) origMax.set(d, d.maxStack);
            d.maxStack = n;
            if (d.maxStack !== n) maxHackFailed = true;
        } catch  {
            maxHackFailed = true;
        }
    };
    const restoreMax = ()=>{
        for (const [d, m] of origMax){
            try {
                d.maxStack = m;
            } catch  {}
        }
        origMax.clear();
    };
    /** moveItem для любых стопок. Возвращает, сколько переносили (0 — нечего). */ const safeMove = (from, fromSlot, to, toSlot, amount)=>{
        const it = from.content[fromSlot];
        if (!it) return 0;
        noteStack(it);
        const dst = to.content[toSlot];
        noteStack(dst);
        const want = Math.min(amount ?? it.amount, it.amount);
        const merge = dst && dst.canStackWith(it) ? dst.amount : 0;
        raiseMax(it.definition, want + merge);
        if (dst && !merge) raiseMax(dst.definition, dst.amount);
        const ctl = session.itemState.controller;
        // maxStack у клиента поднять нельзя — сразу переносим «клиентскую» стопку в пустой слот
        const lim0 = baseMax(it.definition);
        if (maxHackFailed && !dst && want > lim0) {
            ctl.moveItem(from, fromSlot, to, toSlot, lim0);
            return lim0;
        }
        try {
            ctl.moveItem(from, fromSlot, to, toSlot, amount === undefined ? undefined : want);
            return want;
        } catch (e) {
            const lim = baseMax(it.definition);
            if (!/max\s*stack/i.test(String(e))) throw e;
            maxHackFailed = true; // дальше кладём только в пустые слоты, по «клиентской» стопке
            if (dst || want <= lim) throw e;
            // поднять maxStack не дали — переносим по частям (по одной стопке «как у клиента»)
            maxHackFailed = true;
            ctl.moveItem(from, fromSlot, to, toSlot, lim);
            return lim;
        }
    };
    const itemV4 = (it)=>({
            network_id: it.definition.runtimeId,
            count: it.amount || 1,
            metadata: it.metadata || 0,
            block_runtime_id: 0,
            extra: {
                has_nbt: false,
                can_place_on: [],
                can_destroy: []
            }
        });
    const sendUseItem = (hotbar)=>{
        const item = player.inventory.content[hotbar];
        if (!item) return false;
        const p = player.position;
        session.connection.sendOutgoingPacket("inventory_transaction", {
            transaction: {
                legacy: {
                    legacy_request_id: 0
                },
                transaction_type: "item_use",
                actions: [],
                transaction_data: {
                    action_type: "click_air",
                    trigger_type: "player_input",
                    block_position: {
                        x: 0,
                        y: 0,
                        z: 0
                    },
                    face: 255,
                    hotbar_slot: hotbar,
                    held_item: itemV4(item),
                    player_pos: {
                        x: p.x,
                        y: p.y,
                        z: p.z
                    },
                    click_pos: {
                        x: 0,
                        y: 0,
                        z: 0
                    },
                    block_runtime_id: 0,
                    client_prediction: "success"
                }
            }
        });
        return true;
    };
    const eatActive = ()=>eat.phase !== "";
    const eatingNow = ()=>eat.phase === "using";
    /** В поездке можно поесть, пока ждём разрешения на телепорт (не во время отсчёта и не у сундуков базы). */ const tripCanEat = (now)=>{
        const s = trip.steps[0];
        return (s === "home" || s === "city") && trip.phase === "lock" && Math.max(lockLeft(now), trip.retryAt - now) > 3000;
    };
    const wantsToEat = (now)=>o.autoEat.value && !eat.broken && !eatActive() && hunger >= 0 && hunger <= o.autoEat.child.hunger.value && now - eat.lastTry > 5000 && (state === "idle" || state === "moving" || state === "waiting" || state === "trip" && tripCanEat(now)) && !session.itemState.openForm && !userBusy();
    const wantsToDrink = (now)=>o.invis.value && !drinkBroken && !eatActive() && now - lastDrinkTry > 8000 && (state === "idle" || state === "moving" || state === "waiting") && !invisActive(now) && potionCount() > 0 && !session.itemState.openForm && !userBusy();
    const startEat = (now, kind = "food")=>{
        const slot = kind === "food" ? foodSlot() : potionSlot();
        if (slot < 0) {
            if (kind === "potion") {
                lastDrinkTry = now + 52000;
                return;
            }
            eat.lastTry = now + 295000;
            if (state !== "trip") say("Голод низкий, а еды в инвентаре нет.");
            return;
        }
        leg.clean = false;
        eat.kind = kind;
        if (kind === "potion") {
            lastDrinkTry = now;
            dbg("Пью зелье невидимости");
        } else eat.lastTry = now;
        eat.failsAtStart = eat.fails;
        eat.hungerBefore = hunger;
        eat.done = false;
        eat.attempt = 0;
        eat.tries = 0;
        eat.weOpened = false;
        eat.hand = player.inventory.selectedSlot;
        eat.src = slot;
        eat.moved = false;
        eat.fromHand = slot === eat.hand;
        eat.handBefore = nameOf(player.inventory.content[eat.hand]);
        eat.restoreTries = 0;
        eat.phase = slot === eat.hand ? "use" : "open";
        eat.wait = 1;
    };
    /**
         * Открыть свой инвентарь (тихо, на сервере). true — можно перекладывать.
         * Как в AutoPerl: после открытия пару тиков ждём, а если окно так и не появилось
         * в openContainer — всё равно доверяем ему ~1 с.
         */ const openOwnInventory = ()=>{
        const st = session.itemState;
        if (st.openForm) return false;
        const c = st.openContainer;
        const now = Date.now();
        if (c && isOwnInv(c)) {
            // только что закрывали — дождёмся закрытия и откроем заново
            if (invClosingAt && now - invClosingAt < 1500) return false;
            if (invOursNow()) {
                eat.weOpened = true;
                invOurs = true;
                invClosingAt = 0;
                return true; // открыт нами — можно пользоваться
            }
            // инвентарь открыл сам игрок — не трогаем его слоты и ничего не переключаем
            return false;
        }
        if (c) return false; // открыт сундук — подождём
        if (eat.weOpened && now - invSimAt < 1200) return now - invSimAt >= 350;
        try {
            st.simulateOpenInventory();
        } catch (e) {
            report("Открытие инвентаря", e);
            return false;
        }
        eat.weOpened = true;
        invOurs = true;
        invSimAt = now;
        invClosingAt = 0;
        return false;
    };
    /** Закрыть инвентарь, если открывали мы (как в AutoPerl — без проверки, что окно уже видно). */ const closeOwnInventory = ()=>{
        if (!eat.weOpened && !invOurs) return;
        eat.weOpened = false;
        const c = session.itemState.openContainer;
        if (c && !isOwnInv(c)) {
            invOurs = false;
            return;
        } // открыт сундук — его не трогаем
        try {
            session.itemState.closeContainer();
        } catch  {}
        if (!c) {
            invOurs = true;
            return;
        } // окно ещё не появилось — закроем, когда появится (invTick)
        invOurs = false;
        invClosingAt = Date.now();
        invCloseTries = 0;
    };
    /**
         * Следим за своим инвентарём каждый тик: если окно, открытое нами, осталось висеть
         * (закрытие ушло раньше, чем сервер его открыл, и т.п.) — закрываем сами,
         * чтобы не приходилось открывать и закрывать инвентарь руками.
         */ const invTick = (now)=>{
        const c = session.itemState.openContainer;
        const own = !!c && isOwnInv(c);
        if (own && !invWasOpen && !eat.weOpened && !invOurs && !(invClosingAt && now - invClosingAt < 6000) && now - invSimAt > 3000) {
            // открылся без нас — это игрок
            invClosingAt = 0;
        }
        if (!own) {
            if (invClosingAt) invClosingAt = 0;
            if (invOurs && !eat.weOpened && now - invSimAt > 3000) invOurs = false;
        }
        invWasOpen = own;
        if (eatActive()) return;
        if (own && (invOurs || eat.weOpened)) {
            // еда закончилась, а окно наше всё ещё открыто
            closeOwnInventory();
            dbg("Закрыл свой инвентарь, оставшийся открытым после еды");
            return;
        }
        if (own && (invOurs || eat.weOpened) && invClosingAt && now - invClosingAt > 1500 * (invCloseTries + 1) && invCloseTries < 3) {
            invCloseTries++;
            try {
                session.itemState.closeContainer();
            } catch  {}
        }
    };
    const endEat = (ok, why = "")=>{
        closeOwnInventory();
        eat.phase = "";
        if (eat.kind === "potion") {
            // у зелий свой счётчик ошибок — авто-еду из-за них не выключаем
            const failed = !ok || eat.fails > eat.failsAtStart;
            eat.fails = eat.failsAtStart;
            if (!failed) {
                drinkFails = 0;
                return;
            }
            drinkFails++;
            if (why) report("Зелье невидимости", why);
            if (drinkFails >= 3) {
                drinkBroken = true;
                say("Зелье невидимости трижды не выпилось — больше не пью до перезапуска модуля.");
            }
            return;
        }
        if (ok) {
            eat.fails = 0;
            return;
        }
        eat.fails++;
        if (why) report("Авто-еда", why);
        if (eat.fails >= 3) {
            eat.broken = true;
            say("Авто-еда трижды не сработала — выключаю её до перезапуска модуля. Поешь вручную.");
        }
    };
    const usable = (it)=>eat.kind === "food" ? isFood(it) : isInvisPotion(it);
    const isBottle = (it)=>!!it && it.definition.name === "minecraft:glass_bottle";
    /** Место в основном инвентаре (не в хотбаре) для этой стопки целиком; -1 — нет. */ const mainSlotFor = (stack)=>{
        const inv = player.inventory.content, n = invSlots();
        for(let s = 9; s < n; s++){
            const it = inv[s];
            if (it && it.canStackWith(stack) && it.amount + stack.amount <= effMax(it)) return s;
        }
        for(let s = 9; s < n; s++)if (!inv[s]) return s;
        return -1;
    };
    const eatLabel = ()=>eat.kind === "food" ? "Авто-еда" : "Зелье невидимости";
    const eatTick = (now)=>{
        if (eat.wait > 0) {
            eat.wait--;
            return;
        }
        const inv = player.inventory;
        const d = Math.max(1, Math.round(o.autoEat.child.swapDelay.value));
        switch(eat.phase){
            case "open":
                if (!openOwnInventory()) {
                    if (++eat.tries > 40) endEat(false, "не удалось открыть инвентарь");
                    eat.wait = 1;
                    return;
                }
                eat.phase = "move";
                eat.wait = d;
                eat.tries = 0;
                return;
            case "move":
                if (!usable(inv.content[eat.src])) {
                    endEat(false, "предмет пропал из слота");
                    return;
                }
                safeMove(inv, eat.src, inv, eat.hand);
                eat.moved = true;
                eat.phase = "verify";
                eat.wait = d;
                eat.tries = 0;
                return;
            case "verify":
                if (usable(inv.content[eat.hand])) {
                    closeOwnInventory();
                    eat.phase = "use";
                    eat.wait = 3;
                    eat.tries = 0;
                    return;
                }
                if (++eat.tries > 15) {
                    eat.fails++;
                    report(eatLabel(), "предмет не появился в руке");
                    // ничего не переложилось — и возвращать нечего
                    eat.phase = nameOf(inv.content[eat.hand]) === eat.handBefore ? "close" : "restoreOpen";
                    return;
                }
                if (eat.tries % 5 === 0 && openOwnInventory()) safeMove(inv, eat.src, inv, eat.hand);
                eat.wait = 1;
                return;
            case "use":
                {
                    // окно инвентаря ещё закрывается — едим/пьём только после закрытия
                    if (eat.moved && isOwnInv(session.itemState.openContainer) && eat.tries < 20) {
                        if (++eat.tries % 6 === 0) {
                            invOurs = true;
                            closeOwnInventory();
                        }
                        eat.wait = 1;
                        return;
                    }
                    eat.tries = 0;
                    const it = inv.content[eat.hand];
                    if (!usable(it)) {
                        endEat(false, eat.kind === "food" ? "в руке не еда" : "в руке не зелье");
                        return;
                    }
                    eat.itemName = it.definition.name;
                    eat.meta = it.metadata ?? 0;
                    eat.countBefore = it.amount;
                    if (!sendUseItem(eat.hand)) {
                        endEat(false, "не удалось использовать предмет");
                        return;
                    }
                    eat.usedAt = now;
                    eat.phase = "using";
                    return;
                }
            case "using":
                {
                    if (eat.method === 1 && now - eat.usedAt < 1800) player.addInputData("start_using_item");
                    const h = inv.content[eat.hand];
                    const consumed = eat.done || (eat.kind === "food" ? hunger > eat.hungerBefore || (h ? h.definition.name === eat.itemName && h.amount < eat.countBefore : eat.countBefore === 1) : invisUntil > eat.usedAt || isBottle(h));
                    if (consumed) {
                        // эффект не пришёл пакетом — считаем сами (3 мин или 8 мин у долгого)
                        if (eat.kind === "potion" && invisUntil <= now) invisUntil = now + (eat.meta === 8 ? 480000 : 180000);
                        eat.phase = eat.moved ? "restoreOpen" : "tidy";
                        eat.wait = 4; // даём серверу дописать инвентарь после еды
                        return;
                    }
                    if (now - eat.usedAt > 2600) {
                        eat.attempt++;
                        eat.method = 1 - eat.method; // пробуем другой способ
                        if (eat.attempt < 2 && usable(inv.content[eat.hand])) {
                            eat.phase = "use";
                            return;
                        }
                        eat.fails++;
                        report(eatLabel(), "сервер не засчитал");
                        if (eat.moved) eat.phase = "restoreOpen";
                        else endEat(eat.fails < 3);
                    }
                    return;
                }
            case "restoreOpen":
                if (!openOwnInventory()) {
                    if (++eat.tries > 40) {
                        report(eatLabel(), "не удалось открыть инвентарь, чтобы освободить руку");
                        endEat(false);
                    }
                    eat.wait = 1;
                    return;
                }
                eat.phase = "restore";
                eat.wait = d;
                eat.tries = 0;
                return;
            case "restore":
                // как в AutoPerl: обратный перенос рука → исходный слот (вернёт и то, что было в руке)
                if (inv.content[eat.hand]) safeMove(inv, eat.hand, inv, eat.src);
                else if (inv.content[eat.src]) safeMove(inv, eat.src, inv, eat.hand);
                eat.phase = "restoreCheck";
                eat.wait = d + 3;
                return;
            case "restoreCheck":
                if (nameOf(inv.content[eat.hand]) === eat.handBefore) {
                    eat.phase = "tidy";
                    return;
                }
                // сервер мог не принять перенос (инвентарь ещё обновлялся) — повторяем
                if (++eat.restoreTries <= 3) {
                    eat.phase = "restoreOpen";
                    eat.wait = 5 * eat.restoreTries;
                    return;
                }
                report(eatLabel(), "не получилось вернуть руку как было");
                eat.phase = "close";
                return;
            case "tidy":
                {
                    // пустую бутылку — из хотбара в инвентарь; еду/зелье, оказавшиеся в пустой руке, — тоже
                    let from = -1;
                    if (eat.kind === "potion") {
                        for (const sl of [
                            eat.src,
                            eat.hand
                        ])if (sl >= 0 && sl < 9 && isBottle(inv.content[sl])) {
                            from = sl;
                            break;
                        }
                    }
                    const h = inv.content[eat.hand];
                    if (from < 0 && eat.fromHand && !hotbarSnap[eat.hand] && h && (usable(h) || isBottle(h))) from = eat.hand;
                    const dest = from >= 0 ? mainSlotFor(inv.content[from]) : -1;
                    if (from < 0 || dest < 0) {
                        eat.phase = "close";
                        return;
                    }
                    if (!openOwnInventory()) {
                        if (++eat.tries > 40) eat.phase = "close";
                        eat.wait = 1;
                        return;
                    }
                    eat.tidyFrom = from;
                    eat.tidyTo = dest;
                    eat.tries = 0;
                    eat.phase = "tidyMove";
                    eat.wait = d;
                    return;
                }
            case "tidyMove":
                safeMove(inv, eat.tidyFrom, inv, eat.tidyTo);
                eat.phase = "tidyCheck";
                eat.wait = d + 3;
                return;
            case "tidyCheck":
                {
                    const it = inv.content[eat.tidyFrom];
                    if (!it || !(isBottle(it) || usable(it))) {
                        eat.phase = "close";
                        return;
                    }
                    if (++eat.tries <= 2) {
                        eat.phase = "tidyMove";
                        eat.wait = 5;
                        return;
                    }
                    eat.phase = "close";
                    return;
                }
            case "close":
                endEat(eat.fails < 3);
                return;
            default:
                endEat(true);
        }
    };
    // ---------- пакеты ----------
    ctx.onPacket("update_attributes", (packet)=>{
        if (packet.runtime_entity_id !== player.runtimeId) return;
        const a = packet.attributes.find((x)=>x.name === "minecraft:player.hunger");
        if (a) hunger = a.current;
        const hp = packet.attributes.find((x)=>x.name === "minecraft:health");
        if (hp && typeof hp.current === "number") {
            if (lastHealth > 0 && hp.current > 0 && hp.current < lastHealth - 0.01) onHurt(Date.now(), "здоровье");
            lastHealth = hp.current;
        }
    });
    ctx.onPacket("inventory_content", (packet)=>{
        if (packet.isIncoming === false || packet.isInjected || rawEchoing) return;
        rawOnContent(packet, Date.now());
        const cont = session.itemState.openContainer ?? loot.cont;
        if (state === "looting" && (cont && String(packet.window_id) === String(cont.id) || rawChest.open && wkey(packet.window_id) === wkey(rawChest.windowId))) loot.contentAt = Date.now();
    });
    ctx.onPacket("inventory_slot", (packet)=>{
        if (packet.isIncoming === false || packet.isInjected || rawEchoing) return;
        const now = Date.now(), wid = wkey(packet.window_id), slot = Number(packet.slot);
        if (wid === RAW.invWindow) {
            rawTpl.slot.inv = rawBody(packet);
            rawSetInv(slot, packet.item, now);
            if (slot >= 0 && slot < RAW.invSize) rawInv.srv[slot] = now;
        } else if (rawChest.open && wid === wkey(rawChest.windowId)) {
            rawTpl.slot.chest = rawBody(packet);
            rawSetChest(slot, packet.item, now);
            rawChest.srv[slot] = now;
        }
    });
    // свои id запросов держим ниже тех, что уже слал реальный клиент
    ctx.onPacket("item_stack_request", (packet)=>{
        if (packet.isIncoming) return;
        for (const rq of packet.requests ?? []){
            if (typeof rq.request_id !== "number") continue;
            const odd = rq.request_id % 2 === 0 ? rq.request_id - 1 : rq.request_id;
            if (odd - 2 < rawReqId) rawReqId = odd - 2;
        }
    });
    ctx.onPacket("container_open", (packet)=>{
        if (!packet.isIncoming) return;
        const now = Date.now();
        if (String(packet.window_type) !== "inventory") {
            const k = packet.coordinates;
            rawChest.windowId = packet.window_id;
            rawChest.type = String(packet.window_type);
            rawChest.coords = k && typeof k.x === "number" ? {
                x: k.x,
                y: k.y,
                z: k.z
            } : null;
            rawChest.open = true;
            rawChest.seen = false;
            rawChest.slots = [];
            rawChest.stamp = [];
            rawChest.srv = [];
            rawChest.size = 0;
        }
        if (String(packet.window_type) !== "inventory") {
            lastContainerAt = now;
            if (state === "opening" && target) lastLootOpenAt = now;
            // «Запомнить сундук»: игрок открыл его руками
            if (teach.kind && now < teach.until && state === "teach") {
                learnBox(packet.coordinates);
                return;
            }
        }
        // прячем окно как можно раньше, пока клиент его не показал
        if (state !== "opening" || !o.open.silent.value || !target) return;
        const cont = session.itemState.openContainer;
        if (cont && containerMatches(cont, target)) {
            try {
                if (!cont.isHidden && cont.canHide()) {
                    cont.hide();
                    loot.hidden = true;
                    loot.cont = cont;
                }
            } catch  {}
        }
    });
    ctx.onPacket("container_close", (packet)=>{
        if (rawChest.open && wkey(packet.window_id) === wkey(rawChest.windowId)) rawChest.open = false;
        if (loot.cont && String(packet.window_id) === String(loot.cont.id)) lastContainerCloseAt = Date.now();
        if (state !== "looting" && state !== "opening" || !loot.cont) return;
        if (String(packet.window_id) !== String(loot.cont.id)) return;
        if (packet.server) {
            loot.serverClosed = true;
            return;
        }
        // клиент закрыл скрытое окно у себя — на сервер это не отправляем, иначе лут прервётся
        if (loot.hidden && ourChestOpen) {
            packet.isCancelled = true;
            dbg("Не дал клиенту закрыть скрытый сундук");
        }
    });
    ctx.onPacket("item_stack_response", (packet)=>{
        if (state !== "looting") return;
        for (const r of packet.responses){
            const rq = loot.rawReq;
            if (rq && r.request_id === rq.id) {
                rawOnResponse(r, rq, Date.now());
                continue;
            }
            if (r.status !== "ok") {
                loot.errors++;
                loot.extraDelay = Math.min(4, loot.extraDelay + 1);
                loot.pending.clear();
            }
        }
    });
    ctx.onPacket("client_movement_prediction_sync", (packet)=>{
        if (typeof packet.hunger === "number" && packet.hunger >= 0 && packet.hunger <= 20) hunger = packet.hunger;
    });
    ctx.onPacket("completed_using_item", ()=>{
        if (eat.phase === "using") eat.done = true;
    });
    // игрок сам ввёл команду — запоминаем, как игра её отправляет (для /home)
    ctx.onPacket("command_request", (packet)=>{
        if (packet.isIncoming) return;
        // это наша же команда (/home из поездки) — не путаем с вводом игрока
        if (lastCmd.at && Date.now() - lastCmd.at < 1500 && String(packet.command ?? "").trim() === lastCmd.text) return;
        userCmdAt = Date.now();
        try {
            const t = {
                type: String(packet.origin.type),
                request_id: String(packet.origin.request_id ?? ""),
                internal: !!packet.internal,
                version: String(packet.version),
                pid: String(packet.origin.player_entity_id ?? 0)
            };
            const json = JSON.stringify(t);
            if (json !== o.tp.cmdFormat.value) {
                const first = !loadTpl();
                o.tp.cmdFormat.value = json;
                if (first) say("Запомнил, как игра отправляет команды — теперь /home будет уходить так же.");
            }
        } catch (e) {
            dbg(`Не удалось запомнить формат команды: ${e instanceof Error ? e.message : String(e)}`);
        }
    });
    // ---------- чат: сообщения игроков не путаем с сообщениями сервера ----------
    /** Текст из JSON вида {"rawtext":[{"text":"…"}]} (так пишут многие плагины). */ const plainText = (msg)=>{
        const t = msg.trim();
        if (!t.startsWith("{") || !t.includes("rawtext")) return msg;
        try {
            const parts = [];
            const walk = (v)=>{
                if (!v || typeof v !== "object") return;
                const r = v;
                if (typeof r.text === "string") parts.push(r.text);
                if (typeof r.translate === "string") parts.push(r.translate);
                for (const k of [
                    r.rawtext,
                    r.with
                ])if (Array.isArray(k)) k.forEach(walk);
                else if (k && typeof k === "object") walk(k);
            };
            walk(JSON.parse(t));
            return parts.length ? parts.join("") : msg;
        } catch  {
            return msg;
        }
    };
    const CHAT_SEP = /^\s*(?::|»|>>|>|→|➜|➤|⇨|\||-|—)\s?/;
    const NICK_LIKE = /^(?:\[[^\]]{1,24}\]\s*|[\u2460-\u24ff]\s*)*([A-Za-z0-9_]{3,16})\s*(?::|»|>>|➜|➤|→)\s/;
    const NOT_NICK = /^(?:home|homes|server|teleport|tp|tpa|info|warn|warning|error|system|admin|console|discord|shop|bank|clan|guild|party|pvp|anticheat|ac|warp|warps|spawn|rtp|kit|kits|auction|ah|clans|factions|economy|eco|money|lobby|hub|survival|broadcast|announce|alert|news|tip|tips|vote|event|quest|boss|arena|duel|market|trade|jobs|region|claim|claims|land|lands|essentials|ess|plugin|bot|daily|reward|rewards|case|cases|crate|crates|donate|store|help)$/i;
    const knownNames = ()=>{
        const out = new Set();
        try {
            for (const e of session.entityState.playerList.values()){
                const n = typeof e.username === "string" ? e.username.replace(/§./g, "").trim() : "";
                if (n.length >= 3) out.add(n);
            }
        } catch  {}
        for (const f of foes.values())if (f.name && f.name.length >= 3) out.add(f.name.replace(/§./g, "").trim());
        try {
            const me = player.username.replace(/§./g, "").trim();
            if (me.length >= 3) out.add(me);
        } catch  {}
        return [
            ...out
        ];
    };
    /** Сообщение написал игрок (а не сервер)? */ const isPlayerChat = (text, p)=>{
        if (!o.chat.players.value) return false;
        const low = text.toLowerCase();
        for (const w of o.chat.server.value){
            const t = w.trim().toLowerCase();
            if (t && low.startsWith(t)) return false;
        }
        const author = typeof p.source_name === "string" && p.source_name.trim() || typeof p.xuid === "string" && p.xuid.trim();
        if ((p.type === "chat" || p.type === "whisper") && author) return true;
        if (p.category === "authored" && author) return true;
        if (typeof p.message === "string" && /^%?chat\.type\.(?:text|emote|announcement)/.test(p.message)) return true;
        for (const w of o.chat.marks.value){
            const t = w.trim().toLowerCase();
            if (t && low.startsWith(t)) return true;
        }
        if (/^<[^<>\s]{2,24}>\s/.test(text)) return true; // ванильный «<Ник> текст»
        // «[Ранг] Nick: текст» — ник латиницей сразу перед разделителем (даже если игрока нет в списке)
        const nm = NICK_LIKE.exec(text);
        if (nm && !NOT_NICK.test(nm[1]) && /[a-z]/i.test(nm[1])) return true;
        // известный ник (список игроков), сразу за ним разделитель: «[VIP] Ник: …», «Ник » …»
        const head = text.slice(0, 72);
        for (const n of knownNames()){
            let i = head.indexOf(n);
            while(i >= 0){
                const before = head.slice(0, i), after = head.slice(i + n.length);
                if (!/[0-9a-zа-яё_]$/i.test(before) && CHAT_SEP.test(after) && !/^\s*-\s*\d/.test(after)) return true;
                i = head.indexOf(n, i + 1);
            }
        }
        return false;
    };
    let chatSkipSaid = 0;
    ctx.onPacket("text", (packet)=>{
        if (!packet.isIncoming) return;
        const p = packet;
        if (typeof p.message !== "string") return;
        const params = Array.isArray(p.parameters) ? p.parameters.map(String).join(" ") : "";
        const text = `${plainText(p.message)} ${params}`.replace(/§./g, "").replace(/\s+/g, " ").trim();
        if (!text) return;
        // сообщения игроков не трогаем: иначе «тп через 5 сек» в чате принимали бы за ответ сервера
        if (isPlayerChat(text, p)) {
            if (o.debug.value && Date.now() - chatSkipSaid > 3000 && /телепорт|teleport|через \d|сек/.test(text.toLowerCase())) {
                chatSkipSaid = Date.now();
                dbg(`Сообщение игрока — не ответ сервера: «${text.slice(0, 50)}»`);
            }
            return;
        }
        onServerText(text, Date.now());
    });
    // Боссбары. Блок телепорта после сундука сервер показывает боссбаром: узнаём его по
    // времени появления (сразу после сундука) или по словам; запоминаем, что он показывает
    // (секунды в названии или убывающую полоску), и сколько реально длился блок.
    const LOCK_TITLE = /телепорт|teleport|home|хом|pvp|пвп|в бою|режим\S* боя|combat|блокир/;
    const barKind = (t)=>t === "show_bar" || t === 0 ? "show" : t === "hide_bar" || t === 2 ? "hide" : t === "set_bar_progress" || t === 4 ? "progress" : t === "set_bar_title" || t === 5 ? "title" : t === "update_properties" || t === "texture" || t === 6 || t === 7 ? "props" : "";
    const nearLootNow = (now)=>ourChestOpen || lastLootOpenAt > 0 && now - lastLootOpenAt < 4000 || lastContainerAt > 0 && now - lastContainerAt < 3000 || lastContainerCloseAt > 0 && now - lastContainerCloseAt < 2500;
    const barHidden = (id, now)=>{
        const b = bars.get(id);
        if (!b) return;
        if (b.lock) {
            lockHiddenAt = now;
            // сколько реально длился блок телепорта после последнего сундука
            const took = now - lastLootOpenAt;
            if (lastLootOpenAt && b.shownAt >= lastLootOpenAt - 1500 && took > 3000 && took < 180000) {
                learnedLockMs = took;
                dbg(`Блок телепорта длился ${(took / 1000).toFixed(1)} с`);
            }
        }
        bars.delete(id);
    };
    ctx.onPacket("boss_event", (packet)=>{
        if (!packet.isIncoming) return;
        const id = String(packet.target_entity_id);
        const now = Date.now();
        const title = String(packet.title ?? "").replace(/§./g, "").replace(/\s+/g, " ").trim();
        const k = barKind(packet.type);
        const prog = typeof packet.progress === "number" && Number.isFinite(packet.progress) ? clamp(packet.progress, 0, 1) : -1;
        if (k === "show") {
            const prev = bars.get(id);
            const low = title.toLowerCase();
            // тот же боссбар показали заново — блоком он остаётся, только пока блок может длиться
            const keep = !!prev?.lock && now - prev.shownAt < Math.max(o.tp.lockSec.value * 1000, learnedLockMs) + 30000;
            const lock = nearLootNow(now) || keep || LOCK_TITLE.test(low) && parseSecs(low) !== null;
            const ms = parseSecs(low);
            bars.set(id, {
                title,
                shownAt: now,
                updatedAt: now,
                lock,
                ms,
                msAt: now,
                prog: prog >= 0 ? prog : 1,
                progAt: now,
                rate: prev && keep ? prev.rate : 0
            });
            if (lock && !lockBarKnown) {
                lockBarKnown = true;
                dbg(`Боссбар «${title}» — считаю его отсчётом блока телепорта`);
            }
        } else if (k === "hide") {
            barHidden(id, now);
        } else if (k === "title" || k === "progress" || k === "props") {
            const b = bars.get(id);
            if (!b) return;
            b.updatedAt = now;
            if (k === "title" && title) {
                const low = title.toLowerCase();
                b.title = title;
                b.ms = parseSecs(low);
                b.msAt = now;
                if (!b.lock && LOCK_TITLE.test(low) && b.ms !== null && nearLootNow(now)) b.lock = true;
            }
            if (k === "progress" && prog >= 0) {
                // скорость убывания полоски — по ней считаем, сколько осталось, если секунд в названии нет
                const dt = now - b.progAt;
                if (prog < b.prog - 0.001 && dt > 250) {
                    const r = (b.prog - prog) / dt;
                    b.rate = b.rate > 0 ? b.rate * 0.5 + r * 0.5 : r;
                } else if (prog > b.prog + 0.05) b.rate = 0; // полоска началась заново
                b.prog = prog;
                b.progAt = now;
            }
        }
    });
    ctx.onPacket("remove_entity", (packet)=>{
        if (!packet.isIncoming) return;
        const id = String(packet.entity_id_self);
        if (bars.has(id)) barHidden(id, Date.now());
    });
    // кто махнул рукой (удар) — чтобы понять, кто нас бьёт
    ctx.onPacket("animate", (packet)=>{
        if (!packet.isIncoming) return;
        const a = packet.action_id;
        const now = Date.now();
        if (a === "swing_arm" || a === 1) swings.set(String(packet.runtime_entity_id), now);
        else if ((a === "critical_hit" || a === "magic_critical_hit" || a === 4 || a === 5) && packet.runtime_entity_id === player.runtimeId) onHurt(now, "крит");
    });
    ctx.onPacket("set_last_hurt_by", (packet)=>{
        // 63 — игрок (319 — то же с флагами)
        if (packet.isIncoming && (packet.entity_type === 63 || packet.entity_type === 319 || (packet.entity_type & 0xff) === 63)) lastHurtByPlayerAt = Date.now();
    });
    // надписи над хотбаром и на экране: сервер может писать туда «телепорт через…»
    ctx.onPacket("set_title", (packet)=>{
        if (!packet.isIncoming) return;
        const t = packet.type;
        if (t !== "action_bar_message" && t !== "set_title" && t !== "set_subtitle" && t !== "action_bar_message_json" && t !== "set_title_json" && t !== "set_subtitle_json" && t !== 2 && t !== 3 && t !== 4) return;
        let raw = String(packet.text ?? "");
        if (raw.startsWith("{")) {
            try {
                const j = JSON.parse(raw);
                raw = (j.rawtext ?? []).map((x)=>typeof x.text === "string" ? x.text : "").join("");
            } catch  {}
        }
        const text = raw.replace(/§./g, "").replace(/\s+/g, " ").trim();
        if (text) onServerText(text, Date.now(), true);
    });
    ctx.onPacket("mob_effect", (packet)=>{
        if (!packet.isIncoming || packet.runtime_entity_id !== player.runtimeId || packet.effect_id !== INVIS_EFFECT) return;
        const now = Date.now();
        if (packet.event_id === "remove") {
            invisUntil = 0;
            return;
        }
        invisUntil = now + (packet.duration > 0 ? packet.duration * 50 : 3600000);
        if (eat.phase === "using" && eat.kind === "potion") eat.done = true;
    });
    ctx.onPacket("death_info", (packet)=>{
        if (packet.isIncoming) onDeath(Date.now(), `death_info ${packet.cause}`);
    });
    ctx.onPacket("entity_event", (packet)=>{
        if (!packet.isIncoming || packet.runtime_entity_id !== player.runtimeId) return;
        if (packet.event_id === "death_animation") onDeath(Date.now(), "анимация смерти");
        else if (packet.event_id === "hurt_animation" || packet.event_id === 2) onHurt(Date.now(), "удар");
    });
    ctx.onPacket("respawn", (packet)=>{
        if (!packet.isIncoming) return;
        const now = Date.now();
        if (packet.state === 1) {
            death.serverReady = now;
            death.readyPos = {
                x: packet.position.x,
                y: packet.position.y,
                z: packet.position.z
            };
        } else if (packet.state === 0 && !death.dead) {
            let hp = 1;
            try {
                hp = player.health;
            } catch  {}
            if (typeof hp === "number" && hp <= 0) onDeath(now, "respawn");
        }
    });
    ctx.onPacket("change_dimension", (packet)=>{
        if (!packet.isIncoming) return;
        teleportAt = Date.now();
        bars.clear();
        codeCache.clear(); // в другом измерении у блоков другие runtimeId — старый кэш неверен
    });
    ctx.on("teleport", ()=>{
        teleportAt = Date.now();
        codeCache.clear();
    });
    const readHunger = ()=>{
        if (!session.hasBaritone) return;
        try {
            const f = session.baritone.getPlayer()?.food_level;
            if (typeof f === "number" && f >= 0 && f <= 20) hunger = f;
        } catch  {}
    };
    /** Формат, которым сама игра отправляет команды (запоминается, когда игрок вводит команду руками). */ const loadTpl = ()=>{
        const raw = o.tp.cmdFormat.value;
        if (!raw) return null;
        try {
            const t = JSON.parse(raw);
            if (typeof t.type !== "string" || typeof t.version !== "string") return null;
            return {
                type: t.type,
                request_id: String(t.request_id ?? ""),
                internal: !!t.internal,
                version: t.version,
                pid: String(t.pid ?? "0")
            };
        } catch  {
            return null;
        }
    };
    const newUuid = ()=>{
        const b = new Uint8Array(16);
        for(let i = 0; i < 16; i++)b[i] = Math.floor(Math.random() * 256);
        b[6] = b[6] & 0x0f | 0x40;
        b[8] = b[8] & 0x3f | 0x80;
        return new utils.UUID(b);
    };
    const sendCommand = (raw, attempt)=>{
        const text = raw.trim().startsWith("/") ? raw.trim() : "/" + raw.trim();
        const m = o.tp.sendMode.value;
        const tpl = loadTpl();
        // «Авто»: что уже сработало; иначе чередуем пакет команды и сообщение в чат
        const chat = m === "Как сообщение в чат" || m === "Авто" && (workingMethod ? workingMethod === "chat" : tpl ? attempt === 3 : attempt % 2 === 1);
        lastCmd = {
            text,
            at: Date.now(),
            chat
        };
        cmdReply = {
            at: 0,
            text: "",
            kind: "",
            secs: 0,
            still: false
        };
        dbg(`Команда ${text} (${chat ? "сообщением в чат" : tpl ? "как игра" : "пакетом"}, попытка ${attempt + 1})`);
        try {
            if (chat) {
                player.sendChatMessage(text);
                return;
            }
            let pid = 0n;
            try {
                pid = BigInt(tpl?.pid ?? "0");
            } catch  {}
            session.connection.sendOutgoingPacket("command_request", {
                command: text,
                origin: {
                    type: tpl?.type ?? "player",
                    uuid: newUuid(),
                    request_id: tpl?.request_id ?? "",
                    player_entity_id: pid
                },
                internal: tpl?.internal ?? false,
                version: tpl?.version ?? "latest"
            });
        } catch (e) {
            report("Не удалось отправить команду", e);
        }
    };
    /** Ответ сервера на нашу команду или на попытку открыть сундук. */ const onServerText = (text, now, fromTitle = false)=>{
        const low = text.toLowerCase();
        // Сервер пишет, через сколько можно телепортироваться (в любое время, не только после нашей команды).
        // Отсчёт самого телепорта («Телепортация через 7 сек… Не получайте урон») — это не блок.
        const warmupMsg = /телепортац\S* через \d|не получайте урон|чтобы отменить|не двигай|не шевел|teleport\S* in \d|don.?t move/.test(low);
        const tpWord = /телепорт|teleport|команд|command|home|хом|дом/.test(low);
        const blockWord = /не можете|нельзя|запрещ|недоступ|будет доступ|доступн\S* через|сможете|подожд|ещё \d|еще \d|осталось|через \d|wait|cooldown|кулдаун|перезаряд/.test(low);
        const combatWord = /в бою|режим\S* боя|pvp|пвп|combat/.test(low);
        // объявления для всех («ивент через 5 мин…») не считаем: только ответ на нашу команду,
        // сообщение сразу после сундука или обращённое к нам
        const personal = lastCmd.at > 0 && now - lastCmd.at < 20000 || lastLootOpenAt > 0 && now - lastLootOpenAt < 5000 || /(?:^|[^а-яё])(?:вы|вас|вам|тебе|ты)(?:[^а-яё]|$)|\byou\b/.test(low);
        if (!warmupMsg && personal && (tpWord && blockWord || combatWord)) {
            const ms = parseSecs(low);
            if (ms !== null && ms > 0 && ms <= 180000 && (chatLock.until < now + ms - 1500 || now - chatLock.at > 3000)) {
                chatLock = {
                    until: now + ms + 400,
                    at: now,
                    text: text.slice(0, 80)
                };
                dbg(`Сервер: телепорт можно через ${Math.ceil(ms / 1000)} с («${text.slice(0, 60)}»)`);
            }
        }
        // сундук испытаний: сразу после клика сервер пишет, что нужен ключ
        const oc = lastOpenAttempt.idx >= 0 && now - lastOpenAttempt.at < 2500 ? chests[lastOpenAttempt.idx] : null;
        if (oc && o.skip.trial.value && !oc.trial && oc.loots === 0 && target === oc && state === "opening" && /ключ|key/.test(low) && /нуж|треб|необход|без |только|need|require|only/.test(low)) {
            markTrial(oc, `сервер: «${text.slice(0, 50)}»`);
            return;
        }
        if (fromTitle && !tpWord) return;
        if (!lastCmd.at || now - lastCmd.at > 15000) return;
        const sm = low.match(/(\d+)\s*(?:сек|с\.|с\s|с$|s\s|s$|sec)/) ?? low.match(/(\d+)/);
        const secs = sm ? Math.min(600, +sm[1]) : 0;
        // порядок важен: в сообщении об отсчёте бывает «Чтобы отменить, напишите /tpacancelall» —
        // это не отказ; отказ — только явные «подождите / нельзя / сможете через…»
        let kind = "";
        // «Используйте эту команду через 7 сек.» — это задержка команды (повторить позже), а не отсчёт телепорта
        const cmdWait = /использ|повтор|можно будет|можно через|сможете|доступ\S* через|не так быстро|слишком часто|кулдаун|cooldown|перезаряд|задержк|please wait|you must wait|try again/.test(low);
        const tpWarm = /телепорт|teleport/.test(low) && /через \d|не двигай|не шевел|стойте|ид[её]т|начн|in \d|commence|don.?t move|do not move/.test(low);
        if (/неизвестн|unknown command|commands\.generic\.unknown|нет такой команды|не найдена команда/.test(low)) kind = "unknown";
        else if (cmdWait || !tpWarm && /подожд|нельзя|не можете|запрещ|в бою|pvp|недоступ|ещё \d|еще \d|осталось|не найден|не существ|not found|doesn.?t exist/.test(low)) kind = "refused";
        else if (tpWarm || /через \d|не двигай|не шевел|стойте на месте|teleport\S* in \d|commence|don.?t move|do not move/.test(low)) kind = "warmup";
        else if (/отмен[её]н|прерван|cancell?ed|interrupted/.test(low)) kind = "cancelled";
        else if (/успешн|телепортирован|телепортирование|перемещен|teleported|teleporting|warped|welcome/.test(low)) kind = "done";
        if (!kind) return;
        if (kind === "done" && state === "trip") trip.doneAt = now;
        const still = /не двигай|не шевел|стойте|не сходите|не перемещ|don.?t move|do not move|stand still/.test(low);
        if (kind === "warmup" && still) warmStillSeen = true;
        if (kind === "cancelled" && /двига|движен|сдвину|сошли|перемест|moved|movement/.test(low)) warmStillSeen = true;
        cmdReply = {
            at: now,
            text: text.slice(0, 80),
            kind,
            secs,
            still
        };
        dbg(`Ответ на команду (${kind}${secs ? `, ${secs} с` : ""}): ${text.slice(0, 80)}`);
    };
    /**
         * Сколько ещё закрыт телепорт. По порядку доверия: сервер написал в чат → боссбар
         * с отсчётом (секунды в названии или скорость убывания полоски) → время после
         * последнего сундука (настройка или выученная длительность блока).
         */ const lockLeft = (now)=>{
        const cfg = o.tp.lockSec.value * 1000;
        const lockMs = learnedLockMs > 0 ? learnedLockMs : cfg;
        let left = chatLock.until > now ? chatLock.until - now : 0;
        let barSeen = false;
        for (const b of bars.values()){
            if (!b.lock) continue;
            barSeen = true;
            let l;
            if (b.ms !== null) l = b.ms - (now - b.msAt);
            else if (b.rate > 0) l = b.prog / b.rate - (now - b.progAt);
            else l = Math.max(b.shownAt, lastLootOpenAt) + Math.max(lockMs, cfg) + 10000 - now;
            l = Math.min(l, b.shownAt + 180000 - now);
            if (l > left) left = l;
        }
        // боссбара нет: если сервер обычно его показывает и уже убрал после этого сундука — блок кончился
        if (!barSeen && lastLootOpenAt && !(lockBarKnown && lockHiddenAt > lastLootOpenAt)) left = Math.max(left, lastLootOpenAt + lockMs - now);
        return Math.max(0, left);
    };
    // ---------- база: поездка домой и обратно ----------
    const homeReady = ()=>o.tp.homeCmd.value.trim().length > 1;
    const cityReady = ()=>o.tp.cityCmd.value.trim().length > 1;
    /** Сундуки для лута, которые ещё не заполнились. */ const storeBoxes = ()=>storageList().filter((v)=>!fullBoxes.has(coordText(v)));
    const allBoxesFull = ()=>storageList().length > 0 && storeBoxes().length === 0;
    const storageReady = ()=>o.storage.value && homeReady() && cityReady() && storeBoxes().length > 0;
    const supplyReady = ()=>o.supply.value && supplyList().length > 0;
    const supplyNeeds = ()=>({
            food: o.autoEat.value ? Math.max(0, o.supply.child.food.value - foodCount()) : 0,
            pot: o.invis.value ? Math.max(0, o.supply.child.potions.value - potionCount()) : 0
        });
    /** Лишняя еда/зелья, которые сдаём в сундук с припасами (dump — уже начали сдавать: сдаём до «Держать»). */ const supplyExcess = (dump = false)=>{
        const c = o.supply.child, f = foodCount(), pt = potionCount();
        return {
            food: c.foodMax.value > 0 && (dump || f > Math.max(c.foodMax.value, c.food.value)) ? Math.max(0, f - c.food.value) : 0,
            pot: c.potMax.value > 0 && (dump || pt > Math.max(c.potMax.value, c.potions.value)) ? Math.max(0, pt - c.potions.value) : 0
        };
    };
    const supplyWanted = ()=>{
        const n = supplyNeeds(), e = supplyExcess();
        return n.food > 0 || n.pot > 0 || e.food > 0 || e.pot > 0;
    };
    const knownChests = ()=>chests.some((c)=>!c.gone && !c.ignored);
    const nearestChestDist = ()=>{
        let best = Infinity;
        const p = player.position;
        for (const c of chests)if (!c.gone && !c.ignored) best = Math.min(best, dist(p, center(c)));
        return best;
    };
    // ---------- территории города и спавна ----------
    const zonesNow = ()=>{
        const key = o.zones.city.value.join("|") + "#" + o.zones.spawn.value.join("|");
        if (key !== zoneCache.key) zoneCache = {
            key,
            city: parseZones(o.zones.city.value),
            spawn: parseZones(o.zones.spawn.value)
        };
        return zoneCache;
    };
    /** Точка на территории города; null — территория не задана. */ const inCityZone = (p, pad = 0)=>{
        const zs = zonesNow().city;
        return zs.length ? inZones(p, zs, pad) : null;
    };
    const inSpawn = (p = player.position)=>{
        const zs = zonesNow().spawn;
        return zs.length > 0 && inZones(p, zs);
    };
    /** На спавне не убегаем и не реагируем на удары. */ const calmHere = ()=>o.zones.spawnCalm.value && inSpawn();
    /** Мы в городе (рядом с сундуками или на его территории). */ const atCity = ()=>inCityZone(player.position) ?? (knownChests() && nearestChestDist() <= 48);
    const nearCity = ()=>inCityZone(player.position, 16) ?? nearestChestDist() <= o.death.guard.value;
    const nearBase = ()=>{
        const p = player.position;
        return storageList().concat(supplyList()).some((v)=>dist(p, v) < 32);
    };
    const stepName = (s)=>s === "home" ? "на базу" : s === "city" ? "в город" : s === "store" ? "сдать лут" : "взять припасы";
    const isBoxBlock = (n)=>n.includes("chest") || n.includes("barrel") || n.includes("shulker_box");
    /** Блок сундука базы рядом с записанной координатой (null — чанк ещё не загружен или сундука нет). */ const findBoxBlock = (v)=>{
        const level = session.levelState;
        if (!level.getChunk(v.x >> 4, v.z >> 4)) return null;
        for (const dy of [
            0,
            -1,
            1
        ]){
            try {
                if (isBoxBlock(level.getBlock(v.x, v.y + dy, v.z).name)) return {
                    x: v.x,
                    y: v.y + dy,
                    z: v.z
                };
            } catch  {
                return null;
            }
        }
        return "none";
    };
    const startTrip = (steps, why)=>{
        if(state==="scouting") stopScout();
        const now = Date.now();
        walkerStop(false);
        if (state === "looting" || state === "opening" || state === "aiming") closeChest();
        ourChestOpen = false;
        keepMoving = false;
        stopMoving();
        target = null;
        lookTarget = null;
        trip = newTrip();
        trip.steps = steps.slice();
        trip.why = why;
        trip.at = now;
        trip.depositedBefore = stats.deposited;
        state = "trip";
        // в чат — только шаги, которые реально будут
        const need = supplyNeeds();
        const shown = steps.filter((x)=>(x !== "home" || homeReady() && !nearBase()) && (x !== "city" || cityReady()) && (x !== "store" || homeReady() && o.storage.value && storeBoxes().length > 0 && anyDeposit()) && (x !== "supply" || homeReady() && supplyReady() && (need.food > 0 || need.pot > 0 || supplyWanted())));
        say(shown.length ? `${why} — ${shown.map(stepName).join(" → ")}.` : `${why}.`);
        tripNext(now);
    };
    const tripNext = (now)=>{
        trip.phase = "";
        trip.box = null;
        trip.x = null;
        trip.look = null;
        trip.info = "";
        while(trip.steps.length){
            const s = trip.steps[0];
            const skip = s === "home" && (!homeReady() || nearBase()) || s === "city" && (!cityReady() || atCity()) || s === "store" && !(o.storage.value && storeBoxes().length && anyDeposit()) || s === "supply" && !(supplyReady() && supplyWanted());
            if (s === "store" && o.storage.value && anyDeposit() && allBoxesFull() && !trip.fullSaid) {
                trip.fullSaid = true;
                say("Все сундуки для лута полны — сдавать некуда (освободи место и нажми «Сундуки снова не полные»).");
            }
            if (!skip) break;
            if (s === "home" && !homeReady()) {
                // без команды домой сундуки базы недостижимы
                trip.steps = trip.steps.filter((x)=>x !== "store" && x !== "supply");
            }
            trip.steps.shift();
        }
        if (!trip.steps.length) {
            finishTrip(now);
            return;
        }
        const s = trip.steps[0];
        if (s === "home" || s === "city") {
            trip.phase = "lock";
            trip.cmdTries = 0;
            trip.refusals = 0;
            trip.unknowns = 0;
            const sp = player.position;
            trip.startPos = {
                x: sp.x,
                y: sp.y,
                z: sp.z
            };
            trip.stepAt = now;
            trip.doneAt = 0;
            trip.sent = 0;
            trip.retryAt = Math.max(trip.retryAt, now + 600 + Math.random() * 600);
        } else {
            if (s === "store") trip.stored = true;
            trip.list = s === "store" ? storeBoxes() : supplyList();
            if (o.base.nearestFirst.value) {
                const p = player.position;
                trip.list.sort((a, b)=>Math.hypot(a.x - p.x, a.z - p.z) - Math.hypot(b.x - p.x, b.z - p.z));
            }
            trip.li = -1;
            trip.shortSaid = false;
            nextBox(now);
        }
    };
    const nextBox = (now)=>{
        trip.li++;
        trip.x = null;
        trip.look = null;
        trip.opens = 0;
        trip.box = null;
        if (trip.li >= trip.list.length) {
            const s = trip.steps[0];
            if (s === "supply") {
                const n = supplyNeeds();
                if (n.food > 0 || n.pot > 0) say(`В сундуках с припасами не хватило: ${[
                    n.food > 0 ? `еды ${n.food}` : "",
                    n.pot > 0 ? `зелий ${n.pot}` : ""
                ].filter(Boolean).join(", ")}.`);
            }
            trip.steps.shift();
            tripNext(now);
            return;
        }
        const v = trip.list[trip.li];
        trip.box = newChest(-1, v, null);
        trip.phase = "walk";
        trip.walkAt = now;
        trip.goalAt = 0;
        trip.progress = {
            d: Infinity,
            at: now
        };
    };
    const abortTrip = ()=>{
        if (state === "trip") {
            if (trip.x || trip.phase === "open") closeChest();
            stopMoving();
            state = "idle";
        }
        trip = newTrip();
    };
    const finishTrip = (now)=>{
        const dep = stats.deposited - trip.depositedBefore;
        const stored = trip.stored;
        stats.trips++;
        trip = newTrip();
        state = "idle";
        target = null;
        lookTarget = null;
        clearPathBlocks();
        lastPlanAt = 0;
        lastPos = null;
        tripCooldownUntil = now + 20000;
        const left = [
            `еды ${foodCount()}`,
            o.invis.value ? `зелий ${potionCount()}` : "",
            `свободно ${freeSlots()} слотов`
        ].filter(Boolean).join(", ");
        say(`Готово${dep ? `: сдал ${dep} предм.` : ""} (${left}). Продолжаю.`);
        if (stored && o.storage.value && freeSlots() <= o.storage.child.freeSlots.value) {
            tripCooldownUntil = now + 10 * 60000;
            say("Места в инвентаре всё ещё мало (сундуки для лута полны?). Следующая поездка — не раньше чем через 10 мин.");
        }
    };
    const tripFail = (s, why)=>{
        const now = Date.now();
        stopMoving();
        if (s === "city") {
            cityFails++;
            if (cityFails >= 3) {
                say(`Не получается вернуться в город (${why}). Выключаюсь — вернись сам и включи снова.`);
                trip = newTrip();
                state = "idle";
                disableSelf();
                return;
            }
            say(`Не получилось вернуться в город (${why}). Попробую ещё раз через минуту.`);
            trip = newTrip();
            trip.steps = [
                "city"
            ];
            trip.why = "возврат в город";
            trip.at = now;
            state = "trip";
            trip.phase = "lock";
            trip.retryAt = now + 60000;
            return;
        }
        trip = newTrip();
        state = "idle";
        // после смерти без припасов в город не идём — там снова убьют; пробуем попасть на базу ещё
        if (afterDeath && o.death.goHome.value && !nearCity()) {
            homeFails++;
            if (homeFails > 8) {
                say(`Не получается попасть на базу (${why}). Останавливаюсь здесь — доберись до базы сам и включи снова.`);
                disableSelf();
                return;
            }
            const wait = Math.min(60, 10 + homeFails * 5);
            say(`Не получилось попасть на базу (${why}). Без припасов в город не иду — пробую снова через ${wait} с.`);
            startTrip([
                "home",
                "store",
                "supply",
                "city"
            ], "Снова на базу");
            trip.retryAt = now + wait * 1000;
            return;
        }
        say(`Не получилось попасть на базу (${why}).`);
        if (knownChests() && !nearCity() && cityReady()) {
            startTrip([
                "city"
            ], "Возвращаюсь в город");
            return;
        }
        if (freeSlots() === 0 && o.storage.value) {
            say("Инвентарь полон, а сдать лут не получается — останавливаюсь.");
            disableSelf();
            return;
        }
        // телепорт сбивали удары — игрок скоро отстанет, долго не ждём
        tripCooldownUntil = now + (/отменяется/.test(why) ? 60000 : 5 * 60000);
    };
    /** Телепорт уже случился? Сравниваем с точкой, где были в начале шага (а не перед последней попыткой). */ const tpArrived = (now, s)=>{
        if (trip.sent === 0) return false;
        const moved = trip.startPos ? dist(player.position, trip.startPos) : 0;
        if (moved > 20) return true;
        if (teleportAt > trip.stepAt && moved > 3) return true;
        // уже на месте (например, телепортировало туда же, где стоим)
        if (s === "home" ? nearBase() : atCity()) return true;
        // сервер написал «успешно», а сундуков базы мы не знаем — верим ему
        return s === "home" && trip.doneAt > 0 && now - trip.doneAt > 2500 && !storageList().length && !supplyList().length;
    };
    const tpArrive = (now)=>{
        if (o.tp.sendMode.value === "Авто" && lastCmd.at) workingMethod = lastCmd.chat ? "chat" : "packet";
        cmdReply = {
            at: 0,
            text: "",
            kind: "",
            secs: 0,
            still: false
        };
        trip.phase = "settle";
        trip.at = now;
        trip.info = "загружаюсь";
        if (trip.evading || flee.active) {
            trip.evading = false;
            flee.active = false;
            stopMoving();
        }
        trip.warmAt = 0;
        dbg("Телепорт прошёл");
    };
    const tpTick = (now, s)=>{
        if ((trip.phase === "lock" || trip.phase === "wait") && tpArrived(now, s)) {
            tpArrive(now);
            return;
        }
        switch(trip.phase){
            case "lock":
                {
                    // перед /home убегаем от игроков (блок телепорта тем временем идёт)
                    if (flee.active) {
                        fleeTick(now);
                        // бег — не телепорт: точку отсчёта двигаем вместе с нами
                        if (trip.startPos) trip.startPos = {
                            x: player.position.x,
                            y: player.position.y,
                            z: player.position.z
                        };
                        trip.info = flee.active ? `убегаю от игроков${lockLeft(now) > 0 ? `, телепорт через ${Math.ceil(lockLeft(now) / 1000)} с` : ""}` : "";
                        return;
                    }
                    if (s === "home" && !trip.quick && tripFleeWanted(now)) {
                        trip.fleeRuns++;
                        startFlee(now, "tp", trip.flee ? "Меня бьют" : "Рядом игроки", trip.attacker);
                        return;
                    }
                    let left = lockLeft(now);
                    // защита от «вечного» блока: сервер всё равно ответит, если телепорт ещё закрыт
                    if (left > 0 && chatLock.until <= now && now - trip.stepAt > Math.max(learnedLockMs, o.tp.lockSec.value * 1000) + 30000) {
                        if (!trip.lockIgnored) {
                            trip.lockIgnored = true;
                            dbg("Блок телепорта висит слишком долго — пробую команду");
                        }
                        left = 0;
                    }
                    trip.info = left > 0 ? `телепорт закрыт ещё ${Math.ceil(left / 1000)} с` : now < trip.retryAt ? `повтор через ${Math.ceil((trip.retryAt - now) / 1000)} с` : "";
                    // ждём телепорт, а рядом тот, кто бьёт, — не стоим на месте
                    const waiting = left > 0 || now < trip.retryAt;
                    // (перед командой стоим, если сервер сбивает отсчёт из-за движения)
                    if (evadeTick(now, s === "home" && (trip.quick || trip.fleeRuns >= 3) && (waiting || !warmStillSeen && !trip.noEvade)) && trip.info) trip.info = `отбегаю, ${trip.info}`;
                    if (waiting || eatActive()) return;
                    if (session.itemState.openContainer && !isOwnInv(session.itemState.openContainer)) {
                        closeChest();
                        return;
                    }
                    // только что возродились/телепортировались — пусть позиция устоится, иначе спутаем с телепортом
                    // (если сервер всё время поправляет позицию — застряли — долго не ждём)
                    if (now - teleportAt < 1500) {
                        if (!trip.settleSince) trip.settleSince = now;
                        if (now - trip.settleSince < 6000) {
                            trip.info = "жду";
                            return;
                        }
                        if (!trip.lockIgnored) {
                            trip.lockIgnored = true;
                            stopMoving();
                            dbg("Сервер всё время двигает меня — всё равно пробую команду");
                        }
                    } else trip.settleSince = 0;
                    // в город — уже невидимым: пьём зелье на базе, до телепорта
                    if (s === "city" && o.invis.value && !drinkBroken && !invisActive(now) && potionCount() > 0 && now - lastDrinkTry > 8000) {
                        trip.info = "пью зелье";
                        startEat(now, "potion");
                        return;
                    }
                    if (trip.sent === 0) {
                        const sp = player.position;
                        trip.startPos = {
                            x: sp.x,
                            y: sp.y,
                            z: sp.z
                        };
                        trip.stepAt = now;
                    }
                    trip.cmdAt = now;
                    trip.deadline = now + o.tp.waitSec.value * 1000;
                    sendCommand(s === "home" ? o.tp.homeCmd.value : o.tp.cityCmd.value, trip.cmdTries);
                    trip.cmdTries++;
                    trip.sent++;
                    trip.phase = "wait";
                    trip.info = "жду телепорт";
                    return;
                }
            case "wait":
                {
                    // идёт отсчёт телепорта, а рядом враг: если сервер не просит стоять — отбегаем, пока считает
                    const warm = trip.warmAt > 0 && now < trip.warmAt + trip.warmMs + 3000;
                    if (evadeTick(now, !warmStillSeen && !trip.noEvade && (warm || trip.evading && now - trip.cmdAt < 2500)) && warm) trip.info = `телепорт через ${Math.max(0, Math.ceil((trip.warmAt + trip.warmMs - now) / 1000))} с — отбегаю от игрока`;
                    if (cmdReply.at && cmdReply.at >= trip.cmdAt) {
                        const r = cmdReply;
                        cmdReply = {
                            at: 0,
                            text: "",
                            kind: "",
                            secs: 0,
                            still: false
                        };
                        if (r.kind === "warmup") {
                            trip.deadline = Math.max(trip.deadline, now + (clamp(r.secs, 1, 30) + 4) * 1000);
                            trip.warmAt = now;
                            trip.warmMs = clamp(r.secs || 7, 1, 30) * 1000;
                            trip.info = `телепорт через ${r.secs || "?"} с — стою`;
                        } else if (r.kind === "refused") {
                            if (++trip.refusals > 6) {
                                tripFail(s, `сервер не пускает: «${r.text}»`);
                                return;
                            }
                            const wait = clamp((r.secs || 8) + 1, 2, 120);
                            trip.cmdTries = Math.max(0, trip.cmdTries - 1);
                            trip.retryAt = now + wait * 1000;
                            trip.phase = "lock";
                            dbg(`Сервер не пустил («${r.text}») — повтор через ${wait} с`);
                        } else if (r.kind === "cancelled") {
                            // отсчёт сбился (урон, движение) — коротко ждём и пробуем снова
                            // (отбегали, а урона не было — значит, сервер не любит движение: дальше во время отсчёта стоим)
                            if (trip.evading && now - hurtAt > 2000 && !warmStillSeen) {
                                warmStillSeen = true;
                                dbg("Отсчёт сбился от движения — во время отсчёта больше не бегаю");
                            } else if (trip.evading && ++trip.evadeCancels >= 2 && !trip.noEvade) {
                                trip.noEvade = true;
                                dbg("Отсчёт сбивается и на бегу — пробую стоять");
                            }
                            if (++trip.refusals > 6) {
                                tripFail(s, `телепорт всё время отменяется: «${r.text}»`);
                                return;
                            }
                            trip.cmdTries = Math.max(0, trip.cmdTries - 1);
                            trip.retryAt = now + 3000;
                            trip.phase = "lock";
                            dbg(`Телепорт отменился («${r.text}») — повтор через 3 с`);
                        } else if (r.kind === "done") {
                            // сервер пишет «успешно» — даём пару секунд на сам перенос
                            trip.deadline = Math.max(trip.deadline, now + 5000);
                            trip.info = "сервер: телепорт прошёл";
                        } else if (r.kind === "unknown") {
                            trip.unknowns++;
                            if (o.tp.sendMode.value === "Авто" && trip.unknowns < 3) workingMethod = lastCmd.chat ? "packet" : "chat";
                            else {
                                tripFail(s, `сервер не знает команду ${lastCmd.text}`);
                                return;
                            }
                            trip.retryAt = now + 1500;
                            trip.phase = "lock";
                        }
                        return;
                    }
                    if (now > trip.deadline) {
                        if (trip.cmdTries >= 4) {
                            tripFail(s, `телепорт не сработал после ${trip.cmdTries} попыток`);
                            return;
                        }
                        if (trip.cmdTries >= 2 && o.tp.sendMode.value === "Авто") workingMethod = "";
                        trip.retryAt = now + 1500;
                        trip.phase = "lock";
                    }
                    return;
                }
            case "settle":
                {
                    if (now - trip.at < 1800) return;
                    if (s === "city") {
                        if (knownChests() && !nearCity()) {
                            tripFail("city", `после ${o.tp.cityCmd.value.trim()} до сундуков ${Math.round(nearestChestDist())} блоков`);
                            return;
                        }
                        cityFails = 0;
                        afterDeath = false;
                        wasInCity = true;
                    } else {
                        // та же страховка, что и для city: если после /home мы физически НЕ рядом с базой
                        // (например, на слабом интернете пакет позиции запоздал, и tpArrived поверил
                        // ложному «сдвигу» вместо настоящего телепорта) — не притворяемся, что мы на базе,
                        // а переделываем телепорт, иначе бот пойдёт искать сундуки базы стоя на спавне
                        if ((storageList().length || supplyList().length) && !nearBase()) {
                            tripFail("home", `после ${o.tp.homeCmd.value.trim()} до базы ${Math.round(Math.min(...storageList().concat(supplyList()).map((v)=>dist(player.position, v))))} блоков`);
                            return;
                        }
                        homeFails = 0;
                    }
                    trip.steps.shift();
                    tripNext(now);
                    return;
                }
            default:
                trip.phase = "lock";
        }
    };
    const pace = (x)=>Math.max(1, o.loot.delay.value + x.jit) * 50;
    /** Сдать одну стопку в открытый сундук базы. */ const depositOne = (x, now)=>{
        if (now - x.last < pace(x)) return "wait";
        const all = depositSlots();
        const slots = all.filter((s)=>(x.pending.get(s) ?? 0) <= now && (x.tries.get(s) ?? 0) < 3);
        const waiting = ()=>[
                ...x.pending.values()
            ].some((t)=>t > now);
        if (!slots.length) {
            if (waiting()) return "wait";
            return all.length ? "next" : "done";
        }
        const inv = player.inventory.content;
        const cc = x.cont.content;
        // то же самое ожидание реального контента, что и в supplyOne — пустой на вид сундук сразу
        // после открытия может означать «пакет с содержимым ещё в пути», а не «сундук реально пуст»
        if (cc.length && !cc.some((it)=>it) && now - x.startedAt < 1500) return "wait";
        const free = (k)=>(x.reserved.get(k) ?? 0) <= now;
        let empty = -1;
        for(let k = 0; k < cc.length; k++)if (!cc[k] && free(k)) {
            empty = k;
            break;
        }
        for (const s of slots){
            const it = inv[s];
            let dst = -1, amount = it.amount;
            for(let k = 0; k < cc.length; k++){
                const c2 = cc[k];
                if (c2 && free(k) && c2.canStackWith(it) && c2.amount < effMax(c2)) {
                    dst = k;
                    amount = Math.min(it.amount, effMax(c2) - c2.amount);
                    break;
                }
            }
            if (dst < 0) dst = empty;
            if (dst < 0) continue;
            try {
                safeMove(player.inventory, s, x.cont, dst, amount);
            } catch (e) {
                report("Не получилось сдать предмет", e);
            }
            x.pending.set(s, now + 600);
            x.reserved.set(dst, now + 600);
            x.tries.set(s, (x.tries.get(s) ?? 0) + 1);
            return "moved";
        }
        if (waiting()) return "wait";
        // ничего не влезает — сундук полон: до перезапуска в него не кладём
        const key = coordText(trip.list[trip.li]);
        if (!fullBoxes.has(key)) {
            fullBoxes.add(key);
            const left = storeBoxes().length;
            say(`Сундук для лута ${key} полон — больше в него не кладу${left ? ` (осталось сундуков: ${left})` : " (все сундуки для лута полны!)"}.`);
        }
        return "next";
    };
    /** Взять еду и зелья невидимости из открытого сундука с припасами (и сдать туда лишнее). */ const supplyOne = (x, now)=>{
        if (x.flight) {
            const amt = x.cont.content[x.flight.slot]?.amount ?? 0;
            if (amt === x.flight.amt && now < x.flight.until) return "wait";
            x.flight = null;
        }
        if (now - x.last < pace(x)) return "wait";
        const n = supplyNeeds();
        const cc = x.cont.content;
        // Пакет «сундук открыт» и пакет с реальным содержимым слотов могут прийти не одновременно —
        // на слабом интернете между ними бывает заметная задержка. Если контент выглядит пустым
        // (ни одного заполненного слота) и прошло меньше contentGrace — считаем, что содержимое ещё
        // в пути, а не что сундук реально пуст, и просто ждём, вместо того чтобы сразу решить "еды нет".
        const hasAnyItem = cc.some((it)=>it);
        if (!hasAnyItem) {
            const contentGrace = 1500;
            if (now - x.startedAt < contentGrace) return "wait";
        }
        let invFull = false;
        if (n.food > 0 || n.pot > 0) {
            for(let k = 0; k < cc.length; k++){
                const it = cc[k];
                if (!it || (x.tries.get(k) ?? 0) >= 3) continue;
                const f = n.food > 0 && isFood(it), pt = n.pot > 0 && isInvisPotion(it);
                if (!f && !pt) continue;
                const dest = findInvDest(it, Math.min(it.amount, f ? n.food : n.pot), x.reserved, now);
                if (!dest) {
                    invFull = true;
                    break;
                } // инвентарь полон
                try {
                    safeMove(x.cont, k, player.inventory, dest.slot, dest.amount);
                } catch (e) {
                    report("Не получилось взять припасы", e);
                }
                x.tries.set(k, (x.tries.get(k) ?? 0) + 1);
                x.reserved.set(dest.slot, now + 700);
                x.flight = {
                    slot: k,
                    amt: it.amount,
                    until: now + 700
                };
                return "moved";
            }
        }
        // лишняя еда/зелья — в сундук с припасами (сначала то, что ниже в списке еды)
        const ex = supplyExcess(x.dump);
        if (ex.food > 0 || ex.pot > 0) {
            const inv = player.inventory.content, hand = player.inventory.selectedSlot;
            const mine = [];
            for(let s = 0; s < invSlots(); s++){
                const it = inv[s];
                if (!it || (x.pending.get(s) ?? 0) > now || (x.tries.get(100 + s) ?? 0) >= 3) continue;
                if (s === hand) continue;
                if (ex.food > 0 && isFood(it)) mine.push({
                    s,
                    rank: foodRank(it),
                    amt: Math.min(it.amount, ex.food)
                });
                else if (ex.pot > 0 && isInvisPotion(it)) mine.push({
                    s,
                    rank: 1000,
                    amt: Math.min(it.amount, ex.pot)
                });
            }
            mine.sort((a, b)=>b.rank - a.rank || a.amt - b.amt);
            const free = (k)=>(x.reserved.get(k) ?? 0) <= now;
            for (const m of mine){
                const it = inv[m.s];
                let dst = -1, amount = m.amt;
                for(let k = 0; k < cc.length; k++){
                    const c2 = cc[k];
                    if (c2 && free(k) && c2.canStackWith(it) && c2.amount < effMax(c2)) {
                        dst = k;
                        amount = Math.min(m.amt, effMax(c2) - c2.amount);
                        break;
                    }
                }
                if (dst < 0) {
                    for(let k = 0; k < cc.length; k++)if (!cc[k] && free(k)) {
                        dst = k;
                        break;
                    }
                }
                if (dst < 0) break; // сундук полон
                x.dump = true;
                try {
                    safeMove(player.inventory, m.s, x.cont, dst, amount);
                } catch (e) {
                    report("Не получилось сдать лишнее", e);
                }
                x.pending.set(m.s, now + 700);
                x.reserved.set(dst, now + 700);
                x.tries.set(100 + m.s, (x.tries.get(100 + m.s) ?? 0) + 1);
                return "moved";
            }
            if ([
                ...x.pending.values()
            ].some((t)=>t > now)) return "wait";
        }
        if (invFull) return "done";
        return n.food > 0 || n.pot > 0 ? "next" : "done";
    };
    const totalItems = ()=>countWhere(()=>true);
    const boxTick = (now, s)=>{
        const box = trip.box;
        if (!box) {
            nextBox(now);
            return;
        }
        const where = coordText(trip.list[trip.li]);
        switch(trip.phase){
            case "walk":
                {
                    if (!box.pos) {
                        const me = player.position;
                        const far = Math.hypot(me.x - box.rec.x - 0.5, me.z - box.rec.z - 0.5);
                        if (far > o.base.maxDist.value) {
                            say(`Сундук ${where} далеко (${Math.round(far)} блоков, а «Идти к сундуку не дальше» — ${o.base.maxDist.value}) — пропускаю.`);
                            nextBox(now);
                            return;
                        }
                        const f = findBoxBlock(box.rec);
                        if (f === "none") {
                            say(`Сундук ${s === "store" ? "для лута" : "с припасами"} ${where} не нашёл (там нет сундука) — пропускаю.`);
                            nextBox(now);
                            return;
                        }
                        if (f === null) {
                            // чанк с сундуком ещё не загружен — ждём прогрузку, а не сдаёмся по таймеру.
                            // На слабом интернете чанк может грузиться куда дольше обычного: вместо жёсткого
                            // таймаута следим за РЕАЛЬНЫМ прогрессом — расстояние до цели и приближаемся к ней
                            // физически (бот стоит на месте / идёт к точке), значит ждём дальше. Бот «сдаётся»
                            // только если дошёл вплотную (<=2 блока) и чанк ВСЁ РАВНО не прогрузился за
                            // увеличенный запас времени — это отличает «слабый интернет» от «реально нет сундука».
                            if (far < trip.progress.d - 0.7) trip.progress = {
                                d: far,
                                at: now
                            };
                            const closeUp = far <= 2;
                            // запас на прогрузку чанка при близком расстоянии — большой и не зависит от скорости ходьбы,
                            // чтобы долгая загрузка на плохом пинге не считалась зависанием
                            const closeLimit = Math.max(o.base.loadWait.value * 1000, 20000);
                            if (closeUp) {
                                if (!trip.closeSince) trip.closeSince = now;
                                if (now - trip.closeSince > closeLimit) {
                                    say(`Сундук ${s === "store" ? "для лута" : "с припасами"} ${where} не прогрузился даже вплотную (слабый интернет?) — пропускаю.`);
                                    stopMoving();
                                    trip.closeSince = 0;
                                    nextBox(now);
                                    return;
                                }
                            } else {
                                trip.closeSince = 0;
                            }
                            // пока реально приближаемся (прогресс был за последние 30с) — ждём сколько угодно;
                            // «не прогрузился — пропускаю» срабатывает только если бот физически перестал
                            // приближаться (застрял/сбился), а не просто ждёт чанк
                            if (!closeUp && now - trip.progress.at > 30000) {
                                say(`Не получается подойти к сундуку ${where} (не приближаюсь уже 30 сек) — пропускаю.`);
                                stopMoving();
                                nextBox(now);
                                return;
                            }
                            trip.info = far > 6 ? `иду к ${where} (${Math.round(far)} бл., чанк не загружен)` : "жду прогрузки чанка (слабый интернет — подождём)";
                            const b = getBaritone();
                            if (far > 6 && b && (!trip.goalAt || !b.isPathing && now - trip.goalAt > 2500)) {
                                trip.goalAt = now;
                                try {
                                    applySettings();
                                    b.cancel();
                                    b.setGoalAndPath({
                                        type: "xz",
                                        x: box.rec.x,
                                        z: box.rec.z
                                    });
                                } catch (e) {
                                    report("Baritone не принял цель", e);
                                }
                            }
                            return;
                        }
                        box.pos = f;
                        trip.goalAt = 0;
                        trip.progress = {
                            d: Infinity,
                            at: now
                        };
                    }
                    trip.info = `${s === "store" ? "сдаю" : "беру припасы"}: иду к ${where}`;
                    if (canOpen(box)) {
                        stopMoving();
                        trip.phase = "aim";
                        trip.aimAt = now;
                        trip.hit = 0;
                        trip.look = pickAimPoint(box);
                        return;
                    }
                    const d = dist(player.position, center(box));
                    if (d < trip.progress.d - 0.7) trip.progress = {
                        d,
                        at: now
                    };
                    if (now - trip.progress.at > 15000) {
                        say(`Не могу подойти к сундуку ${where} — пропускаю.`);
                        stopMoving();
                        nextBox(now);
                        return;
                    }
                    const b = getBaritone();
                    if (b && (!trip.goalAt || !b.isPathing && now - trip.goalAt > 2500)) {
                        trip.goalAt = now;
                        try {
                            applySettings();
                            b.cancel();
                            b.setGoalAndPath(goalFor(box));
                        } catch (e) {
                            report("Baritone не принял цель", e);
                        }
                    }
                    return;
                }
            case "aim":
                {
                    if (!canOpen(box)) {
                        trip.phase = "walk";
                        trip.goalAt = 0;
                        trip.look = null;
                        return;
                    }
                    if (eatActive()) return; // инвентарь занят едой
                    if (userBusyTrip()) {
                        trip.info = "жду, пока закроешь окно";
                        return;
                    }
                    trip.hit = !o.look.smooth.value || rayHit(box, sentRot()) ? trip.hit + 1 : 0;
                    if (trip.hit >= 1 || now - trip.aimAt > 700) {
                        ourChestOpen = true;
                        clickChest(box);
                        trip.opens++;
                        trip.openAt = now;
                        trip.phase = "open";
                    }
                    return;
                }
            case "open":
                {
                    const cont = session.itemState.openContainer;
                    if (cont && !isOwnInv(cont) && containerMatches(cont, box)) {
                        ourChestOpen = true;
                        trip.x = {
                            cont,
                            last: now + 150,
                            startedAt: now,
                            jit: 0,
                            moved: 0,
                            startCount: totalItems(),
                            pending: new Map(),
                            reserved: new Map(),
                            tries: new Map(),
                            flight: null,
                            dump: false
                        };
                        trip.phase = "xfer";
                        return;
                    }
                    if (now - trip.openAt > 2500) {
                        ourChestOpen = false;
                        if (trip.opens < 3 && canOpen(box)) {
                            trip.phase = "aim";
                            trip.aimAt = now;
                            trip.hit = 0;
                            return;
                        }
                        say(`Сундук ${where} не открывается — пропускаю.`);
                        nextBox(now);
                    }
                    return;
                }
            case "xfer":
                {
                    const x = trip.x;
                    const cont = session.itemState.openContainer;
                    if (!cont || cont !== x.cont) {
                        ourChestOpen = false;
                        if (s === "store") stats.deposited += Math.max(0, x.startCount - totalItems());
                        if (now - x.startedAt < 1500 && trip.opens < 3) {
                            trip.phase = "aim";
                            trip.aimAt = now;
                            trip.hit = 0;
                            return;
                        }
                        nextBox(now);
                        return;
                    }
                    const r = s === "store" ? depositOne(x, now) : supplyOne(x, now);
                    if (r === "wait") return;
                    if (r === "moved") {
                        x.last = now;
                        x.moved++;
                        x.jit = [
                            -1,
                            0,
                            0,
                            1
                        ][Math.floor(Math.random() * 4)];
                        return;
                    }
                    if (s === "store") stats.deposited += Math.max(0, x.startCount - totalItems());
                    closeChest();
                    trip.x = null;
                    trip.look = null;
                    if (r === "done") {
                        if (s === "store" && anyDeposit()) {
                            nextBox(now);
                            return;
                        }
                        trip.steps.shift();
                        tripNext(now);
                    } else nextBox(now);
                    return;
                }
            default:
                trip.phase = "walk";
        }
    };
    /** Игрок сам открыл окно (не наше) — у сундуков базы ждём. */ const userBusyTrip = ()=>{
        const st = session.itemState;
        if (st.openForm) return true;
        const c = st.openContainer;
        return !!c && (isOwnInv(c) ? !invOursNow() : !ourChestOpen);
    };
    const tripTick = (now)=>{
        const s = trip.steps[0];
        if (!s) {
            finishTrip(now);
            return;
        }
        if (s === "home" || s === "city") tpTick(now, s);
        else boxTick(now, s);
    };
    // ---------- смерть и возрождение ----------
    const onDeath = (now, why)=>{
        if(state==="scouting") stopScout();
        if (death.dead) return;
        death = {
            ...newDeath(),
            dead: true,
            at: now,
            healthSeen: death.healthSeen
        };
        stats.deaths++;
        dbg(`Смерть (${why})`);
        walkerStop(false);
        // после смерти старые боссбары и блоки телепорта ничего не значат (иначе «телепорт через 1 с» навсегда)
        bars.clear();
        chatLock = {
            until: 0,
            at: 0,
            text: ""
        };
        flee = newFlee();
        dodge.active = false;
        preOpen = newPreOpen();
        lastHealth = -1;
        if (state === "trip") abortTrip();
        if (state === "looting" || state === "opening" || state === "aiming") closeChest();
        ourChestOpen = false;
        keepMoving = false;
        stopMoving();
        if (eat.phase) {
            eat.phase = "";
            eat.weOpened = false;
        }
        // после смерти эффекты снимаются (сервер не всегда об этом пишет) — зелье нужно пить заново
        invisUntil = 0;
        lastDrinkTry = 0;
        target = null;
        lookTarget = null;
        state = "dead";
        const next = o.death.goHome.value && homeReady() && cityReady() ? "потом на базу за припасами и в город" : o.death.autoReturn.value && cityReady() ? "потом вернусь в город" : "потом иди в город сам";
        say(o.death.autoRespawn.value ? `Убит. Возрождаюсь сам, ${next}.` : `Убит. Нажми «Возродиться», ${next}.`);
    };
    const onRespawn = (now)=>{
        death.dead = false;
        afterDeath = true;
        bars.clear();
        lastLootOpenAt = 0; // блок «после сундука» умер вместе с нами; если нет — сервер сам скажет
        lastHealth = -1;
        state = "idle";
        target = null;
        clearPathBlocks();
        lastPos = null;
        dbg("Возродился");
        if (o.death.goHome.value && homeReady() && cityReady()) {
            startTrip([
                "home",
                "store",
                "supply",
                "city"
            ], "Возродился");
            trip.retryAt = now + 2000;
            return;
        }
        if (o.death.autoReturn.value && cityReady()) {
            startTrip([
                "city"
            ], "Возродился");
            trip.retryAt = now + 2000;
            return;
        }
        say("Возродился. Иди в город — продолжу, когда буду рядом с сундуками.");
    };
    const sendRespawn = (now)=>{
        death.autoTries++;
        death.lastAuto = now;
        const pos = death.readyPos ?? player.position;
        try {
            session.connection.sendOutgoingPacket("respawn", {
                position: {
                    x: pos.x,
                    y: pos.y,
                    z: pos.z
                },
                state: 2,
                runtime_entity_id: player.runtimeId
            });
            session.connection.sendOutgoingPacket("player_action", {
                runtime_entity_id: player.runtimeId,
                action: "respawn",
                position: {
                    x: 0,
                    y: 0,
                    z: 0
                },
                result_position: {
                    x: 0,
                    y: 0,
                    z: 0
                },
                face: -1
            });
            dbg(`Авто-возрождение, попытка ${death.autoTries}`);
        } catch (e) {
            report("Авто-возрождение", e);
        }
    };
    /** Запускаем обычное восстановление: на базу (если нужно припасы) и в город — как после смерти. */ const resumeAfterRejoin = (now)=>{
        if (state === "trip") return; // уже что-то делаем (например onRespawn успел раньше)
        if (atCity()) {
            say("На месте, в городе — продолжаю.");
            return;
        }
        if (o.death.goHome.value && homeReady() && cityReady()) {
            startTrip([
                "home",
                "store",
                "supply",
                "city"
            ], "Зашёл после перезагрузки сервера");
            trip.retryAt = now + 2000;
            return;
        }
        if (cityReady()) {
            startTrip([
                "city"
            ], "Зашёл после перезагрузки сервера");
            trip.retryAt = now + 2000;
            return;
        }
        say("Зашёл после перезагрузки сервера. Команда в город не задана — дойди сам.");
    };
    /**
         * Хаб и анархия сидят на одном сервере, могут давать одинаковые «сырые» координаты
         * и даже одинаковый worldKey() (тот же seed) — ни позиция, ни зоны, ни worldKey
         * сами по себе не надёжны. Главный сигнал — предмет-компас «Выбор сервера» в
         * хотбаре: он есть только на хабе. local_player_initialized используем лишь как
         * повод проверить хотбар пораньше (после спавна клиент успевает его прислать).
         *
         * Логика: как только видим компас — считаем себя в хабе и ждём, пока он пропадёт
         * (сам, когда сервер нас примет) ИЛИ шлём joinCmd, если не пропадает сам. Если
         * компаса никогда не было — значит, это не хаб, ничего не делаем.
         */ let wasOnHub = false;
    // Событие больше не используем как триггер (хотбар проверяем каждый тик в rejoinTick),
    // подписка оставлена для совместимости — ничего не делает.
    const onLocalPlayerSpawn = ()=>{};
    const rejoinTick = (now)=>{
        if (!o.reconnect.enabled.value) return;
        const hub = onHub();
        if (hub) {
            if (!wasOnHub) {
                wasOnHub = true;
                rejoin = newRejoin();
                rejoin.active = true;
                rejoin.nextCmdAt = now + o.reconnect.delaySec.value * 1000;
                rejoin.deadline = now + o.reconnect.delaySec.value * 1000 + o.reconnect.maxTries.value * o.reconnect.retrySec.value * 1000 + 10000;
                dbg(`Хаб: компас «Выбор сервера» в хотбаре — жду ${o.reconnect.delaySec.value}с, затем пробую «${o.reconnect.joinCmd.value}»`);
            }
            if (!rejoin.active) return;
            if (now >= rejoin.deadline) {
                // лимит исчерпан, компас всё ещё висит — сервер не принимает команду;
                // ждём дальше молча, но не спамим её без остановки
                rejoin.deadline = now + o.reconnect.retrySec.value * 1000 * o.reconnect.maxTries.value;
                rejoin.tries = 0;
                return;
            }
            if (now < rejoin.nextCmdAt) return;
            if (rejoin.tries >= o.reconnect.maxTries.value) return; // ждём компас пропадёт сам, не спамим дальше
            rejoin.tries++;
            rejoin.nextCmdAt = now + o.reconnect.retrySec.value * 1000;
            try {
                const raw = o.reconnect.joinCmd.value.trim();
                const text = raw.startsWith("/") ? raw : "/" + raw;
                player.sendChatMessage(text);
                dbg(`Вход на анархию: ${text} (попытка ${rejoin.tries}/${o.reconnect.maxTries.value})`);
            } catch (e) {
                report("Автовход после перезагрузки", e);
            }
            return;
        }
        // компаса больше нет — если были на хабе, значит нас приняла анархия
        if (wasOnHub) {
            wasOnHub = false;
            if (rejoin.active) {
                rejoin = newRejoin();
                resumeAfterRejoin(now);
            }
        }
    };
    // Фиксируем каждый новый спавн: при перезагрузке сервера клиента кидает в хаб,
    // а когда хаб (или сразу анархия) догрузится — будет свой local_player_initialized.
    ctx.on("local_player_initialized", onLocalPlayerSpawn);
    const deathTick = (now)=>{
        let hp = null;
        try {
            const h = player.health;
            if (typeof h === "number" && Number.isFinite(h)) hp = h;
        } catch  {}
        if (!death.dead) {
            if (hp !== null && hp > 0) death.healthSeen = true;
            if (hp !== null && hp <= 0 && death.healthSeen) onDeath(now, "здоровье 0");
            return;
        }
        if (hp !== null && hp <= 0) death.hpZero = true;
        if (o.death.autoRespawn.value && now - death.at > 1500 && death.autoTries < 6 && now - death.lastAuto > 4000 && (death.serverReady || now - death.at > 3000)) sendRespawn(now);
        const alive = death.hpZero ? hp !== null && hp > 0 : teleportAt > death.at + 500;
        if (alive && now - death.at > 1000) onRespawn(now);
    };
    // ---------- запоминание сундуков базы ----------
    const startTeach = (kind)=>{
        if (!enabled) {
            say("Сначала включи модуль, потом нажми «Запомнить…».");
            return;
        }
        if (state === "trip" || state === "dead") {
            say("Сейчас занят — нажми ещё раз, когда закончу.");
            return;
        }
        walkerStop(false);
        if (state === "looting" || state === "opening" || state === "aiming") closeChest();
        keepMoving = false;
        stopMoving();
        target = null;
        teach = {
            kind,
            until: Date.now() + 60000
        };
        state = "teach";
        say(`Открой руками ${kind === "storage" ? "сундук для лута" : "сундук с припасами"} — запомню его координаты (жду минуту).`);
    };
    o.storage.child.learn.subscribe(()=>startTeach("storage"));
    o.supply.child.learn.subscribe(()=>startTeach("supply"));
    const learnBox = (k)=>{
        const v = {
            x: Math.floor(k.x),
            y: Math.floor(k.y),
            z: Math.floor(k.z)
        };
        const kind = teach.kind;
        teach = {
            kind: "",
            until: 0
        };
        state = "idle";
        pauseUntil = Date.now() + 3000;
        const opt = kind === "storage" ? o.storage.child.chests : o.supply.child.chests;
        const added = addCoord(opt, v);
        const n = parseChests(opt.value).length;
        const what = kind === "storage" ? "сундук для лута" : "сундук с припасами";
        say(added ? `Запомнил ${what} ${coordText(v)} (всего ${n}).${kind === "storage" && !o.storage.value ? " Не забудь включить «Сдавать лут на базе»." : ""}` : `Этот ${what} уже в списке (${coordText(v)}).`);
    };
    // ---------- далеко от города ----------
    /** true — мы далеко от сундуков и ничего не делаем (или уже поехали обратно). */ const awayTick = (now)=>{
        if (autoMode() && !o.search.limitCity.value) {
            // Поиск следует за игроком; старые цели не должны телепортировать его назад.
            if(state === "away") state="idle";
            awaySince=0;
            awaySaidAt=0;
            if (atCity()) { wasInCity=true; afterDeath=false; }
            return false;
        }
        if (!knownChests()) {
            if (state === "away") state = "idle";
            return false;
        }
        const d = nearestChestDist();
        const zin = inCityZone(player.position, 16);
        if (zin ?? d <= o.death.guard.value) {
            if (state === "away") {
                state = "idle";
                if (awaySaidAt) say("Я снова у сундуков — продолжаю.");
            }
            awaySince = 0;
            awaySaidAt = 0;
            if (atCity()) {
                wasInCity = true;
                afterDeath = false;
            }
            return false;
        }
        if (state !== "away") {
            walkerStop(false);
            if (state === "looting" || state === "opening" || state === "aiming") closeChest();
            ourChestOpen = false;
            keepMoving = false;
            stopMoving();
            target = null;
            state = "away";
            awaySince = now;
            awayByUser = now - userCmdAt < 20000 && !afterDeath; // сам ушёл командой — не тащим обратно
        }
        if (o.death.autoReturn.value && cityReady() && (wasInCity || afterDeath) && !awayByUser && now - awaySince > 3000) {
            startTrip([
                "city"
            ], "Я далеко от города");
            return true;
        }
        if (now - awaySaidAt > 120000) {
            awaySaidAt = now;
            say(`${zin === false ? "Я вне территории города" : `До сундуков ${Math.round(d)} блоков`} — здесь ничего не трогаю. ${awayByUser ? "Ты ушёл командой — жду, пока вернёшься." : "Вернись в город — продолжу сам."}`);
        }
        return true;
    };
    // ---------- другие игроки ----------
    // Видим игроков (EntityNetworkPlayer) — запоминаем, где они были, даже когда пропали из виду.
    // Удар игрока узнаём по анимации урона / падению здоровья + кто рядом только что махнул рукой.
    const friendSet = ()=>new Set(o.pvp.friends.value.map((t)=>t.replace(/§./g, "").trim().toLowerCase()).filter(Boolean));
    const FOE_MEMORY = 300000;
    const scanFoes = (now)=>{
        if (now - foeScanAt < 150) return;
        foeScanAt = now;
        const fr = friendSet();
        const me = player.position;
        let listed = null;
        try {
            listed = session.entityState.playerList;
        } catch  {}
        for (const e of session.entityState.entities.values()){
            if (e === player || !(e instanceof EntityNetworkPlayer)) continue;
            let name = "";
            try {
                name = String(e.username ?? "").replace(/§./g, "").trim();
            } catch  {}
            if (name && fr.has(name.toLowerCase())) continue;
            // NPC сервера — «игроки» без строки в списке игроков: пока стоят на месте, от них не бегаем
            let isListed = true;
            if (listed && listed.size > 0) {
                try {
                    isListed = !!e.playerListEntry;
                } catch  {
                    isListed = true;
                }
            }
            const p = e.position;
            if (!p || !Number.isFinite(p.x) || dist(p, me) > 128) continue;
            const key = String(e.runtimeId);
            const f = foes.get(key);
            if (f) {
                f.pos = {
                    x: p.x,
                    y: p.y,
                    z: p.z
                };
                f.at = now;
                if (name) f.name = name;
                if (isListed) f.listed = true;
                if (!f.moved && dist(f.origin, p) > 3) f.moved = true;
            } else foes.set(key, {
                key,
                name: name || "игрок",
                pos: {
                    x: p.x,
                    y: p.y,
                    z: p.z
                },
                at: now,
                first: now,
                origin: {
                    x: p.x,
                    y: p.y,
                    z: p.z
                },
                listed: isListed,
                moved: false
            });
        }
        for (const [k, f] of foes)if (now - f.at > FOE_MEMORY) foes.delete(k);
        for (const [k, t] of swings)if (now - t > 5000) swings.delete(k);
    };
    /** Игроки, от которых стоит убегать перед /home: видели недавно и недалеко. */ const fleeFrom = (now, r)=>{
        const me = player.position;
        const out = [];
        for (const f of foes.values()){
            if (!realFoe(f) || now - f.at > 120000) continue;
            if (Math.hypot(f.pos.x - me.x, f.pos.z - me.z) <= r) out.push(f);
        }
        return out;
    };
    const tripFleeWanted = (now)=>{
        if (!nearCity() || calmHere() || trip.fleeRuns >= 4 || !session.hasBaritone) return false;
        const R = o.pvp.fleeDist.value;
        if (!trip.fled) return trip.flee || o.pvp.fleeBeforeTp.value && fleeFrom(now, R).length > 0;
        // уже убегали: снова — только если кто-то опять подошёл вплотную
        return trip.fleeRuns < 3 && fleeFrom(now, Math.min(10, R * 0.35)).some((f)=>now - f.at < 1500);
    };
    const fleeTimes = [];
    const onHurt = (now, why)=>{
        if (now - hurtAt < 350) return; // один удар — несколько пакетов
        hurtAt = now;
        if (!enabled || death.dead || state === "dead" || state === "teach") return;
        const me = player.position;
        let best = null, bestD = Infinity;
        for (const f of foes.values()){
            if (now - f.at > 1500) continue;
            const d = dist(f.pos, me);
            const sw = swings.get(f.key) ?? 0;
            const ok = now - sw < 800 && d < 7 || d < 3.6 || now - lastHurtByPlayerAt < 1500 && d < 40;
            if (ok && d < bestD) {
                best = f;
                bestD = d;
            }
        }
        if (!best) {
            dbg(`Получил урон (${why}) — игрока рядом нет`);
            return;
        }
        onPlayerHit(now, best, why);
    };
    const onPlayerHit = (now, f, why)=>{
        stats.hits++;
        lastHitAt = now;
        const mode = o.pvp.onHit.value;
        dbg(`Бьёт ${f.name} (${why}, ${dist(f.pos, player.position).toFixed(1)} бл.)`);
        if (mode === HIT_IGNORE) return;
        if (calmHere()) {
            dbg("На спавне — не реагирую");
            return;
        }
        if (mode === HIT_OFF) {
            say(`Меня бьёт ${f.name} — выключаюсь.`);
            disableSelf();
            return;
        }
        if (state === "trip") {
            // уже едем на базу: перед /home снова убежим (отсчёт телепорта удар всё равно сбил)
            const s0 = trip.steps[0];
            if (s0 === "home" && mode !== HIT_HOME && !flee.active) {
                trip.flee = true;
                trip.fled = false;
                trip.attacker = f.key;
            }
            if (s0 === "home" && mode === HIT_HOME) trip.quick = true;
            return;
        }
        if (flee.active) {
            flee.from.set(f.key, {
                ...f.pos
            });
            return;
        }
        const canHome = homeReady() && cityReady();
        if (mode === HIT_HOME && canHome) {
            startTrip([
                "home",
                "store",
                "supply",
                "city"
            ], `Меня бьёт ${f.name}`);
            trip.fled = true;
            trip.fleeRuns = 99;
            trip.quick = true; // сразу /home, без побега (но и не стоим под ударами)
            return;
        }
        // «Убежать и продолжить» несколько раз подряд — значит, не отстаёт: тогда на базу
        while(fleeTimes.length && now - fleeTimes[0] > 300000)fleeTimes.shift();
        const then = mode === HIT_RUN && !(fleeTimes.length >= 3 && canHome) ? "resume" : canHome ? "trip" : "resume";
        startFlee(now, then, `Меня бьёт ${f.name}`, f.key);
    };
    const fleeGoal = (now)=>{
        const b = getBaritone();
        flee.goalAt = now;
        if (!b) return;
        const R = o.pvp.fleeDist.value;
        for (const f of fleeFrom(now, R * 2 + 24))flee.from.set(f.key, {
            ...f.pos
        });
        const pts = [
            ...flee.from.values()
        ];
        if (!pts.length) return;
        try {
            applySettings();
            b.setGoalAndPath({
                type: "run_away",
                distance: Math.round(R + 6),
                from: pts.map((q)=>[
                        Math.floor(q.x),
                        Math.floor(q.y),
                        Math.floor(q.z)
                    ])
            });
        } catch (e) {
            report("Baritone не принял цель", e);
            flee.bestAt = Math.min(flee.bestAt, now - 4500);
        }
    };
    const startFlee = (now, then, why, attacker = "")=>{
        if(state==="scouting") stopScout();
        walkerStop(false);
        if (state === "looting" || state === "opening" || state === "aiming") closeChest();
        ourChestOpen = false;
        keepMoving = false;
        dodge.active = false;
        flee = newFlee();
        flee.active = true;
        flee.since = now;
        flee.why = why;
        flee.then = then === "tp" ? "" : then;
        flee.attacker = attacker;
        flee.bestAt = now;
        flee.bestD = 0;
        const me = player.position;
        for (const f of fleeFrom(now, o.pvp.fleeDist.value * 2 + 24)){
            flee.from.set(f.key, {
                ...f.pos
            });
            flee.known.add(f.key);
        }
        if (flee.from.size) {
            let sx = 0, sz = 0;
            for (const q of flee.from.values()){
                sx += me.x - q.x;
                sz += me.z - q.z;
            }
            const L = Math.hypot(sx, sz);
            flee.dir = L > 0.1 ? {
                x: sx / L,
                z: sz / L
            } : null;
        }
        if (then !== "tp") {
            target = null;
            lookTarget = null;
            state = "flee";
        }
        if (!flee.from.size) {
            fleeDone(now, "игроков рядом не видно");
            return;
        }
        stats.flees++;
        fleeTimes.push(now);
        say(`${why} — убегаю от ${flee.from.size > 1 ? `${flee.from.size} игроков` : "игрока"}.`);
        fleeGoal(now);
    };
    /** Бежим. false — побег закончен (причина уже обработана). */ const fleeTick = (now)=>{
        if (!flee.active) return false;
        const me = player.position;
        const R = o.pvp.fleeDist.value;
        // кто где: свежие позиции видимых игроков
        for (const f of foes.values())if (flee.from.has(f.key) && now - f.at < 1500) flee.from.set(f.key, {
            ...f.pos
        });
        let minD = Infinity;
        for (const q of flee.from.values())minD = Math.min(minD, Math.hypot(q.x - me.x, q.z - me.z));
        if (minD > flee.bestD + 1) {
            flee.bestD = minD;
            flee.bestAt = now;
        }
        // впереди новый игрок (бежим прямо на него) — дальше не бежим
        const mh = motion.heading;
        for (const f of foes.values()){
            if (flee.known.has(f.key) || now - f.at > 1500 || !realFoe(f)) continue;
            const dx = f.pos.x - me.x, dz = f.pos.z - me.z;
            const d = Math.hypot(dx, dz);
            if (d > 28) continue;
            const ahead = mh !== null ? (-Math.sin(mh * Math.PI / 180) * dx + Math.cos(mh * Math.PI / 180) * dz) / Math.max(0.1, d) : 1;
            if (ahead > 0.3 || d < 8) {
                fleeDone(now, `впереди ещё игрок (${f.name})`);
                return false;
            }
            flee.known.add(f.key);
        }
        if (minD >= R) {
            if (!flee.safeAt) flee.safeAt = now;
            else if (now - flee.safeAt > 1500) {
                fleeDone(now, "оторвался");
                return false;
            }
        } else flee.safeAt = 0;
        if (now - flee.bestAt > 6000) {
            fleeDone(now, "дальше бежать некуда");
            return false;
        }
        if (now - flee.since > 45000) {
            fleeDone(now, "бегу слишком долго");
            return false;
        }
        const b = getBaritone();
        if (now - flee.goalAt > 3500 || b && !b.isPathing && now - flee.goalAt > 900) fleeGoal(now);
        return true;
    };
    const fleeDone = (now, why)=>{
        const then = flee.then;
        const from = [
            ...flee.from.values()
        ];
        const att = flee.attacker ? flee.from.get(flee.attacker) ?? null : null;
        flee.active = false;
        stopMoving();
        dbg(`Побег закончен: ${why} (${flee.bestD.toFixed(0)} бл. от игроков)`);
        if (state === "trip") {
            trip.fled = true;
            trip.flee = false;
            trip.fleeEnd = now;
            trip.retryAt = Math.max(trip.retryAt, now + 300);
            say(`${why[0].toUpperCase()}${why.slice(1)} — ${lockLeft(now) > 0 ? "жду, пока откроется телепорт" : "телепортируюсь"}.`);
            return;
        }
        if (then === "trip" && homeReady() && cityReady()) {
            startTrip([
                "home",
                "store",
                "supply",
                "city"
            ], `${why[0].toUpperCase()}${why.slice(1)}`);
            trip.fled = true;
            trip.fleeEnd = now;
            return;
        }
        // продолжаем: сундуки рядом с тем, кто бил, пока не трогаем
        const bad = att ?? (from.length ? from[0] : null);
        if (bad) {
            let n = 0;
            for (const c of chests)if (!c.gone && dist(center(c), bad) < 12) {
                block(c, now, 60000, "other");
                n++;
            }
            if (n) dbg(`Сундуки рядом с игроком (${n}) пропускаю минуту`);
        }
        say(`${why[0].toUpperCase()}${why.slice(1)} — продолжаю.`);
        state = "idle";
        target = null;
        lastPlanAt = 0;
    };
    /**
         * Ждём телепорт (закрыт / идёт отсчёт), а рядом игрок — не стоим столбом, отбегаем от него.
         * true — сейчас отбегаем.
         */ const evadeTick = (now, allowed)=>{
        const b = getBaritone();
        const stop = ()=>{
            if (trip.evading) {
                trip.evading = false;
                stopMoving();
            }
            return false;
        };
        if (!allowed || !b || o.pvp.onHit.value === HIT_IGNORE || calmHere()) return stop();
        const near = fleeFrom(now, now - lastHitAt < 8000 ? 16 : 10).filter((f)=>now - f.at < 2000);
        if (!near.length && now - lastHitAt > 5000) {
            if (trip.evading && now - trip.evadeAt > 1500) return stop();
            return trip.evading;
        }
        if (near.length) trip.evadeFrom = {
            ...near[0].pos
        };
        if (!trip.evading || now - trip.evadeAt > 1500 || !b.isPathing) {
            const pts = near.length ? near.map((f)=>f.pos) : trip.evadeFrom ? [
                trip.evadeFrom
            ] : [];
            if (!pts.length) return trip.evading;
            if (!trip.evading) dbg(`Жду телепорт, а рядом ${near.length ? near.map((f)=>f.name).join(", ") : "тот, кто бил"} — отбегаю`);
            trip.evadeAt = now;
            try {
                applySettings();
                b.setGoalAndPath({
                    type: "run_away",
                    distance: Math.round(o.pvp.fleeDist.value + 6),
                    from: pts.map((q)=>[
                            Math.floor(q.x),
                            Math.floor(q.y),
                            Math.floor(q.z)
                        ])
                });
            } catch (e) {
                report("Baritone не принял цель", e);
                return stop();
            }
        }
        trip.evading = true;
        // бег — не телепорт: точку отсчёта двигаем вместе с нами
        if (trip.startPos) trip.startPos = {
            x: player.position.x,
            y: player.position.y,
            z: player.position.z
        };
        return true;
    };
    /** Стоим у сундука и ждём таймер, а рядом игрок — отходим на клетку зоны подальше от него. */ const dodgeTick = (c, now)=>{
        if (!o.pvp.keepAway.value || now < dodge.checkAt) return;
        dodge.checkAt = now + 800;
        const near = foesNear(center(c), o.open.distance.value + 7, now);
        if (!near.length || !grid?.ready) {
            dodge.active = false;
            return;
        }
        const b = getBaritone();
        if (!b) return;
        if (dodge.active && b.isPathing && now - dodge.at < 4000) return;
        const here = player.position;
        const cur = awayScore(here, near);
        let best = null, bestS = cur + 2;
        for (const q of grid.zoneCells(gridSlot(c.idx))){
            const sc = awayScore(cellFoot(q), near) - 0.15 * dist(cellFoot(q), here);
            if (sc > bestS) {
                bestS = sc;
                best = q;
            }
        }
        if (!best) return;
        dodge = {
            active: true,
            at: now,
            checkAt: now + 800,
            cell: cellFoot(best)
        };
        goalKind = "dodge";
        dbg(`У сундука #${c.idx + 1} игрок — отхожу подальше (${cur.toFixed(1)} → ${awayScore(cellFoot(best), near).toFixed(1)} бл.)`);
        try {
            applySettings();
            b.setGoalAndPath(blockGoal(best));
        } catch (e) {
            report("Baritone не принял цель", e);
        }
    };
    // ---------- бег, прыжки, повороты ----------
    const codeAt = (x, y, z)=>{
        try {
            return blockCode(session.levelState.getBlock(x, y, z));
        } catch  {
            return -1;
        }
    };
    /** Висим на лиане/лестнице (не в воде). */ const onVine = ()=>{
        const p = player.position;
        const x = Math.floor(p.x), z = Math.floor(p.z), y = Math.floor(p.y);
        return codeAt(x, y, z) === C_CLIMB || codeAt(x, y + 1, z) === C_CLIMB && codeAt(x, y - 1, z) === C_AIR;
    };
    const passableAt = (x, y, z)=>{
        const c = codeAt(x, y, z);
        return c === C_AIR || c === C_CLIMB;
    };
    const solidFloor = (c)=>c >= 9 && c <= 11;
    /** Направление движения по вводу (moveInput относительно rotation) в градусах yaw. */ const moveYaw = (rotY, mi)=>{
        const ya = rotY * Math.PI / 180;
        const wx = -Math.sin(ya) * mi.y + Math.cos(ya) * mi.x, wz = Math.cos(ya) * mi.y + Math.sin(ya) * mi.x;
        return Math.atan2(-wx, wz) * 180 / Math.PI;
    };
    /** Впереди (по yaw) низкое препятствие — плита, ступенька, блок: насколько выше ног; null — нет/не перепрыгнуть. */ const obstacleRise = (p, yaw)=>{
        const ya = yaw * Math.PI / 180, dx = -Math.sin(ya), dz = Math.cos(ya);
        const fx = Math.floor(p.x), fz = Math.floor(p.z), fy = Math.floor(p.y + 0.01);
        for (const r of [
            0.55,
            0.85
        ]){
            const ax = Math.floor(p.x + dx * r), az = Math.floor(p.z + dz * r);
            if (ax === fx && az === fz) continue;
            let top = -Infinity;
            for (const y of [
                fy,
                fy + 1
            ]){
                const c = codeAt(ax, y, az);
                if (c < 0 || c === C_FENCE) return null;
                if (c === C_AIR || c === C_CLIMB || c === C_WATER) continue;
                top = Math.max(top, y + (c === C_STAIRS ? 0.5 : Math.min(1, c / 10)));
            }
            if (!Number.isFinite(top)) continue;
            const rise = top - p.y;
            if (rise <= 0.05 || rise > 1.3) return null;
            const hy = Math.floor(top - 0.01);
            if (!passableAt(ax, hy + 1, az) || !passableAt(ax, hy + 2, az)) return null; // нет места для головы
            if (!passableAt(fx, fy + 2, fz)) return null; // сами упрёмся головой
            return rise;
        }
        return null;
    };
    /** Где можно помогать прыжком на ступеньку / вести самим при открытом окне. */ const runState = ()=>state === "moving" && !walker.active && !ourChestOpen || flee.active || trip.evading || state === "trip" && trip.phase === "walk";
    /** Ведём сами, когда игра не отдаёт движение Baritone: разрешено ли сейчас. */ const driveEligible = ()=>o.route.screenMove.value && !drive.banned && session.hasBaritone && !keepMoving && !eatingNow() && !userBusy() && runState();
    /** Куда вести сами: следующая точка пути Baritone (путь у него остаётся, даже когда он стоит). */ const drivePrep = ()=>{
        drive.dir = null;
        drive.up = false;
        if (!driveEligible()) return;
        let path = null;
        try {
            path = session.baritone.getPath();
        } catch  {
            path = null;
        }
        if (!path || !path.positions.length) return;
        const P = path.positions, me = player.position;
        let k = -1, kd = 2.5;
        for(let i = Math.max(0, path.position - 2); i < Math.min(P.length, path.position + 10); i++){
            const q = P[i];
            const d = Math.hypot(me.x - q[0] - 0.5, me.z - q[2] - 0.5) + Math.abs(me.y - q[1]) * 0.5;
            if (d < kd) {
                kd = d;
                k = i;
            }
        }
        if (k < 0 || k >= P.length - 1 && kd < 0.7) return; // путь кончился или мы не на нём
        let j = k;
        while(j < P.length - 1 && Math.hypot(P[j][0] + 0.5 - me.x, P[j][2] + 0.5 - me.z) < 0.6)j++;
        const q = P[j];
        const dx = q[0] + 0.5 - me.x, dz = q[2] + 0.5 - me.z, L = Math.hypot(dx, dz);
        if (L < 0.15) return;
        drive.dir = {
            x: dx / L,
            z: dz / L,
            yaw: Math.atan2(-dx, dz) * 180 / Math.PI
        };
        drive.up = q[1] > me.y + 0.55 && L < 1.6;
    };
    const driveStop = (why)=>{
        if (!drive.mode) return;
        dbg(`Свой бег при открытом окне выключен (${why})`);
        drive.mode = "";
        drive.stall = 0;
    };
    ctx.onPacket("correct_player_move_prediction", (packet)=>{
        if (!packet.isIncoming) return;
        const now = Date.now();
        if (drive.mode !== "motion") return;
        drive.corrections = drive.corrections.filter((t)=>now - t < 3000);
        drive.corrections.push(now);
        if (drive.corrections.length >= 4 && !drive.banned) {
            drive.banned = true;
            driveStop("сервер откатывает");
            say("Сервер откатывает бег с открытым чатом/инвентарём — до перезапуска так не бегу (закрывай окна, чтобы бежать дальше).");
        }
    });
    // В movement_tick Baritone уже решил, куда смотреть в этом тике — запоминаем
    let lastStPos = null;
    ctx.on("movement_tick", (st)=>{
        if (!enabled) return;
        if (session.hasBaritone && session.baritone.getMovementInput()) {
            const bp = session.baritone.getPlayer();
            if (bp && typeof bp.y_rot === "number" && typeof bp.x_rot === "number") {
                baritoneLook = {
                    pitch: bp.x_rot,
                    yaw: bp.y_rot,
                    at: Date.now()
                };
            }
        }
        const now = Date.now();
        const pos = st.position;
        const stepMoved = lastStPos ? Math.hypot(pos.x - lastStPos.x, pos.z - lastStPos.z) : 1;
        lastStPos = {
            x: pos.x,
            y: pos.y,
            z: pos.z
        };
        const forceJump = ()=>{
            // Не повторяем прыжок, уже выполненный игрой или другим обработчиком.
            if (!st.onGround || st.didJump || st.isJumping || !st.jump()) return false;
            if (runState()) jumps++;
            return true;
        };
        const mi = st.moveInput;
        const asks = Math.hypot(mi.x, mi.y) > 0.2;
        // ---- бег при открытом чате/инвентаре ----
        const gotInput = drive.inputTicks !== drive.lastInput;
        drive.lastInput = drive.inputTicks;
        if (!drive.dir || !driveEligible()) {
            if (drive.mode) driveStop(drive.dir ? "не нужно" : "путь кончился");
            drive.stall = 0;
        } else if (drive.mode === "") {
            // игра не просит движения, а мы стоим посреди пути — значит, ввод заблокирован окном
            // Baritone жмёт «вперёд», а до игры ввод не доходит и мы стоим — ввод заблокирован окном
            const b = session.baritone;
            let wants = false;
            try {
                const bi = b.isPathing ? b.getMovementInput() : null;
                wants = !!bi && (bi.forward || bi.backward || bi.left || bi.right || Math.abs(bi.forward_impulse ?? 0) > 0.1 || Math.abs(bi.left_impulse ?? 0) > 0.1);
            } catch  {
                wants = false;
            }
            if (!asks && stepMoved < 0.03 && (wants || !gotInput)) drive.stall++;
            else drive.stall = 0;
            // только что вели сами — окно, скорее всего, всё ещё открыто: подхватываем быстрее
            if (drive.stall >= (now - drive.lastAt < 10000 ? 3 : 6)) {
                drive.mode = gotInput && now - drive.analogFailAt > 60000 ? "analog" : "motion";
                drive.stall = 0;
                dbg(`Игра не даёт бежать (окно открыто?) — веду сам (${drive.mode === "analog" ? "стиком" : "скоростью"})`);
            }
        } else if (drive.mode === "analog") {
            const b = session.baritone;
            if (b.isPathing && b.getMovementInput() !== null && asks) driveStop("Baritone снова ведёт");
            else if (!asks) {
                // стик не доходит до игры — двигаем скоростью
                if (++drive.stall >= 4) {
                    drive.mode = "motion";
                    drive.stall = 0;
                    drive.analogFailAt = now;
                    dbg("Стик не работает — веду скоростью");
                }
            } else drive.stall = 0;
        } else if (drive.mode === "motion") {
            if (asks) driveStop("ввод снова работает");
        }
        if (drive.mode) drive.lastAt = now;
        if (drive.mode === "motion" && drive.dir) {
            // Штатный прыжок уже содержит импульс игры — не перезаписываем его.
            if (st.onGround && !st.isJumping && !st.didJump) {
                const sp = st.sprinting ? 0.28 : 0.2158;
                st.setMotion({
                    x: drive.dir.x * sp,
                    y: st.motion.y,
                    z: drive.dir.z * sp
                });
                if (drive.up && !st.isJumping) forceJump();
            }
            return;
        }
        // ---- подпрыгнуть на плиту/ступеньку/блок: только там, где без прыжка не подняться ----
        if (o.route.stepAssist.value && runState() && st.onGround && !st.isJumping && !climbNow) {
            const pushing = asks || drive.mode === "analog" && !!drive.dir;
            if (pushing && stepMoved < 0.03) stepStuck++;
            else stepStuck = 0;
            // двух тиков без движения хватает: задержка в 150 мс была слишком долгой и замедляла обход
            if (stepStuck >= 2 && now - lastStepJumpAt > 600) {
                const yaw = drive.mode === "analog" && drive.dir ? drive.dir.yaw : moveYaw(st.rotation.y, mi);
                const rise = obstacleRise(pos, yaw);
                if (rise !== null && forceJump()) {
                    lastStepJumpAt = now;
                    stepStuck = 0;
                    dbg(`Упёрся в ступеньку (${rise.toFixed(2)} бл.) — подпрыгнул`);
                    return;
                }
                if (stepStuck > 20) stepStuck = 0;
            }
        }
        if (walker.active && walker.wp && state === "moving" && st.onGround && !st.isJumping) {
            const wp = walker.wp, me = st.position;
            const d = Math.hypot(wp.x - me.x, wp.z - me.z);
            if (wp.jump && d < 1.3 || wp.climb && d < 1.0 || walker.hop) {
                walker.hop = false;
                forceJump();
            }
            return;
        }
        // Baritone «завис» на плите/ступеньке/свече — подпрыгиваем один раз
        if (nudgeUntil && st.onGround && !st.isJumping) {
            if (now < nudgeUntil) {
                nudgeUntil = 0;
                forceJump();
                return;
            }
            nudgeUntil = 0;
        }
    });
    // ---------- «человечные» повороты ----------
    // Модель мышки: целевой взгляд → угловая скорость с ограниченным разгоном и
    // торможением (быстро в середине поворота, плавно в конце), при резких
    // поворотах — небольшой перелёт и доводка. Сверху — медленное «дрожание руки».
    const PH = Array.from({
        length: 8
    }, ()=>Math.random() * 1000);
    const wobble = (t, k)=>Math.sin(t * 0.0021 + PH[k]) * 0.55 + Math.sin(t * 0.0057 + PH[k + 1]) * 0.3 + Math.sin(t * 0.0131 + PH[k + 2]) * 0.15;
    const clampToHeading = (r, lim)=>{
        if (motion.heading === null || motion.speed < 0.1) return r;
        const dev = wrap180(r.yaw - motion.heading);
        return Math.abs(dev) <= lim ? r : {
            pitch: r.pitch,
            yaw: motion.heading + Math.sign(dev) * lim
        };
    };
    /** Точка на пути Baritone в ~4–5 блоках впереди: туда смотрит бегущий игрок. */ const pathGaze = ()=>{
        const path = session.baritone.getPath();
        if (!path || path.position < 0) return null;
        const me = player.position;
        let L = 4.3 + clamp(motion.speed - 0.2, 0, 0.15) * 8;
        let prev = {
            x: me.x,
            y: me.y,
            z: me.z
        };
        let n = 0;
        for(let k = path.position + 1; k < path.positions.length && n < 16; k++, n++){
            const q = path.positions[k];
            const p = {
                x: q[0] + 0.5,
                y: q[1],
                z: q[2] + 0.5
            };
            const d = dist(prev, p);
            if (d >= L) {
                const t = L / d;
                return {
                    x: prev.x + (p.x - prev.x) * t,
                    y: prev.y + (p.y - prev.y) * t + 0.3,
                    z: prev.z + (p.z - prev.z) * t
                };
            }
            L -= d;
            prev = p;
        }
        return n ? {
            x: prev.x,
            y: prev.y + 0.3,
            z: prev.z
        } : null;
    };
    /** Куда хотим смотреть в этом тике и насколько «дрожит» рука. */ let gazeS = null;
    const desiredLook = (now, driving)=>{
        const e = eye();
        const gPrev = gazeS;
        gazeS = null;
        if (state === "trip" && trip.look) return {
            rot: lookAt(e, trip.look),
            amp: 0.25
        };
        if (walker.active && walker.look && state === "moving") {
            // свой ход: смотрим туда, куда идём (бег засчитывается только «лицом вперёд»)
            const r = lookAt(e, {
                x: walker.look.x,
                y: walker.look.y + 1.3,
                z: walker.look.z
            });
            return {
                rot: {
                    yaw: r.yaw,
                    pitch: clamp(r.pitch, -45, 45) * 0.5 + pitchBias.v * 0.5
                },
                amp: 0.5
            };
        }
        if (target && lookTarget && (state === "aiming" || state === "opening" || state === "looting")) {
            return {
                rot: lookAt(e, lookTarget),
                amp: 0.25
            };
        }
        if (target && state === "waiting") {
            const m = center(target);
            return {
                rot: lookAt(e, {
                    x: m.x,
                    y: m.y + 1.1,
                    z: m.z
                }),
                amp: 0.9
            }; // смотрим на таймер
        }
        if (driving) {
            // подбегаем к сундуку — уже смотрим на него, чтобы кликнуть сразу
            if (target && state === "moving" && o.look.aimChest.value) {
                const d = dist(e, center(target));
                if (d < 6.5) return {
                    rot: clampToHeading(lookAt(e, chestPoint(target)), d > 2.5 ? 33 : 75),
                    amp: 0.4
                };
            }
            const g0 = pathGaze();
            if (g0) {
                // точку взгляда сглаживаем: глаза «скользят» по дороге, а не прыгают по блокам
                gazeS = gPrev && dist(gPrev, g0) < 3 ? {
                    x: gPrev.x + (g0.x - gPrev.x) * 0.3,
                    y: gPrev.y + (g0.y - gPrev.y) * 0.3,
                    z: gPrev.z + (g0.z - gPrev.z) * 0.3
                } : g0;
                const r = lookAt(e, gazeS);
                return {
                    rot: clampToHeading({
                        yaw: r.yaw,
                        pitch: clamp(r.pitch, -55, 40) * 0.6 + pitchBias.v * 0.4
                    }, 33),
                    amp: 0.6
                };
            }
            if (baritoneLook && now - baritoneLook.at < 500) return {
                rot: {
                    yaw: baritoneLook.yaw,
                    pitch: baritoneLook.pitch * 0.6 + pitchBias.v * 0.4
                },
                amp: 0.5
            };
        }
        return null; // держим взгляд, где он есть
    };
    const stepAxis = (err, vel, vmax, acc, gain)=>{
        const ae = Math.abs(err);
        let vDes = ae < 0.2 ? err * 0.6 : Math.sign(err) * Math.min(vmax, Math.sqrt(2 * acc * ae) * gain);
        if (gain <= 1 && Math.abs(vDes) > ae) vDes = err;
        const dv = vDes - vel;
        const lim = vel === 0 || Math.sign(dv) === Math.sign(vel) ? acc : acc * 1.8; // тормозим быстрее, чем разгоняемся
        return vel + clamp(dv, -lim, lim);
    };
    /** Держимся за лиану/лестницу (присед), пока открываем сундук, — иначе съезжаем вниз и окно закрывается. */ const holdOnVine = ()=>o.route.vineHold.value && climbNow && (state === "aiming" || state === "opening" || state === "looting" || state === "waiting" || state === "trip" && (trip.phase === "aim" || trip.phase === "open" || trip.phase === "xfer"));
    ctx.on("input_tick", (input)=>{
        if (!enabled) return;
        drive.inputTicks++;
        const now = Date.now();
        // движение персонажа: направление и скорость (блоков за тик)
        const pos = player.position;
        if (motion.last) {
            const dx = pos.x - motion.last.x, dz = pos.z - motion.last.z;
            const sp = Math.hypot(dx, dz);
            motion.speed = sp;
            if (sp > 0.03) motion.heading = Math.atan2(-dx, dz) * 180 / Math.PI;
            else if (sp < 0.01) motion.heading = null;
        }
        motion.last = {
            x: pos.x,
            y: pos.y,
            z: pos.z
        };
        const sprintOk = !eatingNow() && !(hunger >= 0 && hunger <= 6);
        if (walker.active && walker.wp && state === "moving") {
            // свой ход: стик в сторону следующей клетки (относительно камеры игрока)
            const wp = walker.wp;
            const dx = wp.x - pos.x, dz = wp.z - pos.z;
            if (Math.hypot(dx, dz) > 0.05) {
                const want = Math.atan2(-dx, dz) * 180 / Math.PI;
                const phi = (want - input.rotation.y) * Math.PI / 180;
                input.setAnalog({
                    x: -Math.sin(phi),
                    y: Math.cos(phi)
                });
                const facing = aim ? aim.yaw : player.serverSideRotation.y;
                const run = o.route.sprint.value !== "Выключен" && sprintOk && Math.abs(wrap180(want - facing)) < 30;
                input.setSprintKey(run);
                if (run && o.route.sprint.value === "Всегда") input.requestSprint(SprintIntent.Sprint);
            }
        } else if (drive.mode === "analog" && drive.dir) {
            // открыт чат/инвентарь, Baritone стоит — ведём стиком по его пути
            const phi = (drive.dir.yaw - input.rotation.y) * Math.PI / 180;
            input.setAnalog({
                x: -Math.sin(phi),
                y: Math.cos(phi)
            });
            const facing = aim ? aim.yaw : player.serverSideRotation.y;
            const run = o.route.sprint.value !== "Выключен" && sprintOk && Math.abs(wrap180(drive.dir.yaw - facing)) < 30;
            input.setSprintKey(run);
            if (run && o.route.sprint.value === "Всегда") input.requestSprint(SprintIntent.Sprint);
        } else if (runState() && o.route.sprint.value === "Всегда" && session.hasBaritone && sprintOk && !holdOnVine()) {
            // Держим клавишу спринта, пока Baritone действительно идёт вперёд.
            // В воздухе ничего не подменяем: сервер всё равно считает спринт по своему,
            // а лишние записи движения дают откаты и дрожание.
            const bar = session.baritone;
            const mi = bar.getMovementInput();
            const forward = !!mi && (mi.forward || (mi.forward_impulse ?? 0) > 0.2) && !mi.backward && !mi.shift;
            const sentFacing = aim ? aim.yaw : player.serverSideRotation.y;
            const alignedSprint = motion.heading === null || Math.abs(wrap180(motion.heading - sentFacing)) < 35;
            if (forward && !input.sneak) {
                input.setSprintKey(true);
                if (alignedSprint) input.requestSprint(SprintIntent.Sprint);
            }
        }
        if (holdOnVine()) input.setSneak(true);
        if (!o.look.smooth.value) {
            aim = null;
            return;
        }
        const driving = session.hasBaritone && session.baritone.getMovementInput() !== null || drive.mode !== "";
        if (!aim) {
            const s = player.serverSideRotation;
            aim = {
                pitch: s.x,
                yaw: s.y
            };
            aimVel = {
                yaw: 0,
                pitch: 0
            };
        }
        // наклон взгляда во время бега медленно «гуляет»
        if (now > pitchBias.next) {
            pitchBias.target = 7 + Math.random() * 11;
            pitchBias.next = now + 2000 + Math.random() * 3500;
        }
        pitchBias.v += (pitchBias.target - pitchBias.v) * 0.04;
        const des = desiredLook(now, driving);
        let want = des ? des.rot : aim;
        const glance = (state === "moving" || state === "idle" || state === "waiting") ? humanGlance(now, pos) : null;
        if (glance) want = glance;
        if (prevWant && Math.abs(wrap180(want.yaw - prevWant.yaw)) > 20) flickGain = 1 + Math.random() * 0.14;
        else flickGain += (0.97 - flickGain) * 0.15;
        prevWant = want;
        const vmax = o.look.turnSpeed.value;
        const acc = vmax * 0.22;
        // если взгляд сильно отстал от направления бега — догоняем быстрее
        const lag = motion.heading !== null && motion.speed > 0.12 ? Math.abs(wrap180(aim.yaw - motion.heading)) : 0;
        const boost = lag > 40 ? 1.25 : 1;
        aimVel.yaw = stepAxis(wrap180(want.yaw - aim.yaw), aimVel.yaw, vmax * boost, acc * boost, flickGain);
        aimVel.pitch = stepAxis(want.pitch - aim.pitch, aimVel.pitch, vmax * 0.7, acc * 0.7, Math.min(flickGain, 1.05));
        aim = {
            yaw: aim.yaw + aimVel.yaw,
            pitch: clamp(aim.pitch + aimVel.pitch, -89, 89)
        };
        const amp = o.look.jitter.value ? des ? des.amp : 0.7 : 0;
        const out = {
            yaw: aim.yaw + wobble(now, 0) * amp,
            pitch: clamp(aim.pitch + wobble(now, 3) * amp * 0.8, -89.9, 89.9)
        };
        player.rotationScheduler.request(new utils.Vector2(out.pitch, out.yaw), utils.SchedulerPriority.Highest, ctx, 120);
    });
    // ---------- основной цикл ----------
    ctx.on("tick", ()=>{
        try {
            mainTick();
        } catch (e) {
            report("Ошибка", e);
        }
    });
    const mainTick = ()=>{
        if (!player.isInitialized) return;
        const now = Date.now();
        tickCount++;
        // резкий скачок позиции — телепорт (отдельное событие приходит не всегда)
        const p0 = player.position;
        if (lastPos && Math.hypot(p0.x - lastPos.x, p0.z - lastPos.z) > 8) {
            if (scout.anchor) resetScout();
            teleportAt = now;
            codeCache.clear();
        }
        lastPos = {
            x: p0.x,
            y: p0.y,
            z: p0.z
        };
        climbNow = onVine();
        drivePrep();
        if (tickCount % 10 === 0) readHunger();
        if (tickCount % 20 === 0) markAnarchyWorld();
        if (checkBaritoneAt && now > checkBaritoneAt) {
            checkBaritoneAt = 0;
            if (!getBaritone()) report("Baritone недоступен", baritoneError);
        }
        if (o.debug.value && tickCount % 100 === 0) debugDump();
        invTick(now);
        if (eatActive()) eatTick(now);
        deathTick(now);
        rejoinTick(now);
        if (state === "dead") return;
        try {
            scanFoes(now);
        } catch (e) {
            report("Ошибка поиска игроков", e);
        }
        if (state === "teach") {
            if (now > teach.until) {
                teach = {
                    kind: "",
                    until: 0
                };
                state = "idle";
                say("Не дождался, пока откроешь сундук, — запоминание отменено.");
            }
            return;
        }
        if (state === "trip") {
            if (!flee.active && !trip.evading && wantsToEat(now)) startEat(now, "food");
            tripTick(now);
            return;
        }
        if (state === "flee") {
            if (!flee.active) state = "idle";
            else {
                fleeTick(now);
                return;
            }
        }
        // Игрок сам открыл инвентарь/сундук/форму: ничего не двигаем и не кликаем.
        // Иначе скрипт продолжает «вести» персонажа через открытое окно — сервер
        // откатывает движение, и персонаж дёргается.
        if ((o.route.pauseOnScreen.value || state==="scouting") && userBusy()) {
            if(state==="scouting") stopScout();
            driveStop("открыто окно игрока");
            return;
        }
        if (now < pauseUntil) return;
        if (humanMicroActive(now) || humanLagActive(now)) return;
        searchTick(now);
        if(collecting && autoMode()) return;
        if (awayTick(now)) return;
        if(target && (state==="moving" || state==="waiting") && autoMode() && o.search.hiddenChests.value) {
            const c=target;
            if(c.reapproach) { c.reapproach=false; if(isHiddenTarget(c) && state==="waiting") goTo(c); }
            refreshHiddenTarget(c,now);
        }
        if (infoChanged || tickCount % 2 === 0 || state === "opening" || state === "waiting" || state === "aiming") observe(now);
        gridTick(now);
        if (gridRebuildDue(now)) {
            grid = null;
            gridRetryAt = 0;
        }
        if (state !== "aiming" && state !== "opening" && state !== "looting") lookTarget = null;
        switch(state){
            case "full":
                if (storageReady() && anyDeposit() && now > tripCooldownUntil) startTrip([
                    "home",
                    "store",
                    "supply",
                    "city"
                ], "Инвентарь полон");
                return;
            case "stranded":
                {
                    const moved = stranded.pos ? dist(player.position, stranded.pos) : 99;
                    if (moved > 2.5 || now - stranded.at > 20000) {
                        if (moved > 2.5) say("Ты отошёл — пробую снова.");
                        clearPathBlocks();
                        target = null;
                        state = "idle";
                    }
                    return;
                }
            case "aiming":
                {
                    const c = target;
                    if (!openIsPre && now - c.lastTimerSeen < 300) {
                        if (keepMoving) {
                            keepMoving = false;
                            stopMoving();
                        }
                        state = "waiting";
                        return;
                    }
                    if (!canOpen(c) || userBusy() || eatActive()) {
                        state = "idle";
                        target = null;
                        keepMoving = false;
                        return;
                    }
                    // кликаем, когда прицел реально на сундуке (+ немного «реакции»)
                    hitTicks = rayHit(c, sentRot()) ? hitTicks + 1 : 0;
                    if (hitTicks >= reactTicks || now - aimStartedAt > 650) sendOpen(c, now);
                    return;
                }
            case "opening":
                {
                    const c = target;
                    const cont = session.itemState.openContainer ?? (loot.hidden ? loot.cont : null);
                    if (cont && containerMatches(cont, c) || !cont && rawChestMatches(c)) {
                        if (keepMoving) {
                            keepMoving = false;
                            stopMoving();
                        }
                        state = "looting";
                        const hidden = loot.hidden && loot.cont === cont;
                        const zero = loot.zero;
                        loot = newLoot(now);
                        loot.zero = zero;
                        loot.cont = cont ?? null;
                        loot.hidden = hidden;
                        if (cont && o.open.silent.value && !loot.hidden) {
                            try {
                                if (!cont.isHidden && cont.canHide()) {
                                    cont.hide();
                                    loot.hidden = true;
                                }
                            } catch  {}
                        }
                        dbg(`Открыт #${c.idx + 1}: окно ${String(cont ? cont.id : rawChest.windowId)}, слотов ${cont ? cont.content.length : rawChest.size}, с предметами ${cont ? cont.content.filter(Boolean).length : 0}, сырых ${rawChest.slots.filter(Boolean).length}${loot.hidden ? ", скрыто" : ""}${cont ? "" : ", без объекта окна"}`);
                        openTries = 0;
                        c.openFails = 0;
                        return;
                    }
                    if (!openIsPre && now - c.lastTimerSeen < 300) {
                        if (keepMoving) {
                            keepMoving = false;
                            stopMoving();
                        }
                        ourChestOpen = false;
                        target = c;
                        state = "waiting";
                        return;
                    }
                    if (now - openSentAt > (openIsPre ? 750 : o.open.timeout.value * 1000)) {
                        if (keepMoving) {
                            keepMoving = false;
                            stopMoving();
                        }
                        // открывали к нулю таймера, а сундук ещё не готов — просто ждём дальше (без «пропуска»)
                        if (openIsPre) {
                            openIsPre = false;
                            ourChestOpen = false;
                            openTries = 0;
                            target = c;
                            state = "waiting";
                            return;
                        }
                        if (openTries < (c.source === "ready" ? 3 : 1) && canOpen(c)) {
                            sendOpen(c, now);
                            return;
                        }
                        ourChestOpen = false;
                        openTries = 0;
                        c.failCount++;
                        c.openFails++;
                        if (c.openFails >= 3) {
                            // три раза подряд не открылся — скорее всего, нужен ключ (сундук испытаний) или он чужой
                            block(c, now, 10 * 60000, "other");
                            say(`Сундук #${c.idx + 1} не открывается уже ${c.openFails} раза подряд — пропускаю на 10 мин (если это сундук испытаний, добавь его в «Не трогать сундуки»).`);
                        } else {
                            block(c, now, 20000, "other");
                            say(`Сундук #${c.idx + 1} не открывается, попробую позже.`);
                        }
                        target = null;
                        state = "idle";
                    }
                    return;
                }
            case "looting":
                lootTick(target, now);
                return;
        }
        // окно сундука, открытое нами, но уже не нужное
        const oc = session.itemState.openContainer;
        if (ourChestOpen && oc && !isOwnInv(oc) && now - openSentAt > 300) closeChest();
        if (ourChestOpen && !oc) ourChestOpen = false;
        // на базу: инвентарь почти полон или кончилась еда
        if ((state === "idle" || state === "moving" || state === "waiting" || state === "scouting") && !eatActive() && now > tripCooldownUntil) {
            if (storageReady() && freeSlots() <= o.storage.child.freeSlots.value && anyDeposit()) {
                startTrip([
                    "home",
                    "store",
                    "supply",
                    "city"
                ], "Инвентарь почти полон");
                return;
            }
            if (supplyReady() && homeReady() && cityReady() && o.autoEat.value && !eat.broken && hunger >= 0 && hunger <= o.autoEat.child.hunger.value && foodCount() === 0) {
                startTrip([
                    "home",
                    "store",
                    "supply",
                    "city"
                ], "Кончилась еда");
                return;
            }
        }
        if (wantsToEat(now)) startEat(now, "food");
        else if (wantsToDrink(now)) startEat(now, "potion");
        // открываем любой готовый сундук, мимо которого пробегаем
        if (!eatActive() && !userBusy()) {
            // Реальный готовый лут важнее обещания лута у другого таймера.
            for (const c of chests){
                if (isBlocked(c, now) || !canOpen(c)) continue;
                if (c.guessed && player.inventory.hand?.block) continue; // не поставить бы блок
                // таймер дошёл до нуля — кликаем сразу, не дожидаясь, пока пропадёт надпись
                const pre = preOpenDue(c, now);
                // таймер только что дошёл до нуля: открываем только «к нулю» (с выученной задержкой),
                // а не как «готовый» — иначе пустой сундук считался бы залутанным и его не проверяли бы
                const zw = inZeroWin(c, now);
                const timerVisible = now - c.lastTimerSeen < 400;
                const maybeReady = pre || !zw && (c.source === "ready" || o.open.fast.value && !timerVisible && effectiveReadyAt(c, now) <= now && now - c.lootedAt >= LOOT_GRACE_MS);
                if (!maybeReady) continue;
                if (pre) {
                    preOpen.tries++;
                    preOpen.nextAt = now + Math.max(500, o.zero.reopen.value * 1000);
                    dbg(`#${c.idx + 1}: таймер на нуле — открываю (попытка ${preOpen.tries}, ${((now - c.zeroAt) / 1000).toFixed(1)} с после нуля)`);
                } else {
                    c.opens = c.opens.filter((t)=>now - t < 30000);
                    if (c.opens.length >= 3) {
                        block(c, now, 60000, "other");
                        report(`Сундук #${c.idx + 1} открывается, но лут не забирается`, "пропускаю на минуту");
                        continue;
                    }
                    c.opens.push(now);
                }
                openTries = 0;
                if (target === c && leg.to === c.idx) learnTravel(c, now);
                if(state==="scouting") stopScout();
                startOpen(c, now, pre);
                return;
            }
        }
        if (["idle","moving","waiting","scouting"].includes(state) && scoutTick(now)) { infoChanged=false; return; }
        // появилась новая информация — сразу перестраиваем маршрут
        if (infoChanged && target && (state === "moving" || state === "waiting")) {
            infoChanged = false;
            replan(now);
            if (!target) return;
        }
        infoChanged = false;
        if (state === "idle" || !target) {
            replan(now);
            return;
        }
        const c = target;
        if (canOpen(c)) c.failCount = 0;
        if (state === "moving" && c.closeCheckSince==null) movingTick(c, now);
        if (state === "waiting") dodgeTick(c, now);
        else dodge.active = false;
        // бежим к сундуку, у которого стоит игрок, — цель (дальние от него клетки) обновляем по мере его движения
        if (state === "moving" && target === c && !walker.active && goalKind === "zone" && goalMode === "open" && o.pvp.keepAway.value && now - lastGoalAt > 2500 && dist(player.position, center(c)) < 16 && foesNear(center(c), o.open.distance.value + 7, now).length) setGoal(c);
        if (state === "moving" && goalMode === "peek" && target === c && !walker.active) {
            // подсмотрели: таймер есть — перестроится маршрут; таймера нет — идём открывать
            const inView = dist(eye(), center(c)) <= effVisNow();
            if (!inView) peekInViewAt = 0;
            else if (!peekInViewAt) peekInViewAt = now;
            const stuckInView = peekInViewAt > 0 && now - peekInViewAt > o.timers.waitSec.value * 1000 + 1500;
            if (readyChance(c, now) === null || stuckInView) {
                peekDoneFor = c.idx;
                dbg(`Подсмотрел #${c.idx + 1}: ${c.source === "timer" && c.readyAt > now ? `таймер ${c.timerText}` : "таймера нет — иду открывать"}`);
                setGoal(c);
            }
        }
        if (state === "waiting" && c.source === "timer" && c.readyAt - now > 40000 && waitSaid !== c.idx && now - waitSaidAt > 180000) {
            waitSaid = c.idx;
            waitSaidAt = now;
            const mmss = (ms)=>{
                const sec = Math.max(0, Math.ceil(ms / 1000));
                return `${Math.floor(sec / 60)}:${String(sec % 60).padStart(2, "0")}`;
            };
            // ближайшие другие сундуки — чтобы было видно, почему ждём именно здесь
            const others = chests.filter((x)=>x !== c && !isBlocked(x, now)).map((x)=>({
                    x,
                    t: effectiveReadyAt(x, now)
                })).sort((a, b)=>a.t - b.t).slice(0, 3).map(({ x, t })=>`#${x.idx + 1} ${x.source === "unknown" ? "?" : t <= now ? "готов, далеко" : (x.source === "timer" ? "" : "~") + mmss(t - now)}`);
            say(`Жду сундук #${c.idx + 1} (ещё ${mmss(c.readyAt - now)}) — сейчас нет более быстрой цели${others.length ? ` (${others.join(", ")})` : ""}.`);
        }
        if (state === "waiting" && !canOpen(c) && dist(eye(), center(c)) > o.open.distance.value + 1) goTo(c);
        if (now - lastPlanAt > REPLAN_MS) replan(now);
    };
    // ---------- свой ход, когда Baritone застрял ----------
    // Ведём персонажа по своей карте (navGrid) несколько секунд: стик в сторону
    // следующей клетки, бег, прыжки на ступеньку. Потом снова отдаём Baritone.
    const startWalker = (c, why)=>{
        if (!o.route.unstick.value || !grid?.ready || !grid.hasSources(gridSlot(c.idx)) || state !== "moving") return false;
        const now = Date.now();
        walker.uses = walker.uses.filter((t)=>now - t < 60000);
        if (walker.uses.length >= 6) return false;
        const wp = grid.stepToward(player.position, gridSlot(c.idx));
        if (!wp || wp.left <= 0) return false;
        walker.uses.push(now);
        try {
            session.baritone.forceCancel();
        } catch  {
            try {
                session.baritone.cancel();
            } catch  {}
        }
        walker = {
            active: true,
            c,
            until: now + 6000,
            startLeft: wp.left,
            bestLeft: wp.left,
            bestAt: now,
            wp,
            look: null,
            lastAt: now,
            uses: walker.uses,
            wpKey: "",
            wpAt: now,
            wpD: Infinity,
            hop: false
        };
        stats.unsticks++;
        leg.clean = false;
        dbg(`${why} — веду сам по карте (${wp.left.toFixed(0)} бл. до сундука #${c.idx + 1})`);
        return true;
    };
    const walkerStop = (resume)=>{
        if (!walker.active) return;
        walker.active = false;
        walker.wp = null;
        walker.look = null;
        if (resume && target && state === "moving") {
            const now = Date.now();
            moveWatch = {
                at: now,
                pos: {
                    ...player.position
                },
                stalls: moveWatch.stalls,
                spot: moveWatch.spot,
                nudged: false
            };
            progress = {
                at: now,
                d: Infinity
            };
            idleRepaths = 0;
            setGoal(target);
        }
    };
    const walkerTick = (c, now)=>{
        if (walker.c !== c) {
            walkerStop(true);
            return;
        }
        if (canOpen(c)) {
            walkerStop(false);
            return;
        }
        const wp = grid?.ready ? grid.stepToward(player.position, gridSlot(c.idx)) : null;
        if (!wp) {
            // в прыжке клетка под ногами может не определиться — недолго держим старую цель
            if (walker.wp && now - walker.lastAt < 600) return;
            walkerStop(true);
            return;
        }
        walker.wp = wp;
        walker.lastAt = now;
        // к следующей клетке не приближаемся полсекунды или она выше — подпрыгнем (плита, ступенька, свеча)
        const me = player.position;
        const key = `${wp.x},${wp.y},${wp.z}`;
        const dd = Math.hypot(wp.x - me.x, wp.z - me.z);
        if (key !== walker.wpKey) {
            walker.wpKey = key;
            walker.wpAt = now;
            walker.wpD = dd;
        } else if (dd < walker.wpD - 0.15) {
            walker.wpD = dd;
            walker.wpAt = now;
        }
        if (now - walker.wpAt > 500 && dd < 1.8 || wp.y - me.y > 0.3 && dd < 1.4) {
            walker.hop = true;
            walker.wpAt = now;
        }
        const ahead = wp.left > 0 && grid ? grid.stepToward({
            x: wp.x,
            y: wp.y,
            z: wp.z
        }, gridSlot(c.idx)) : null;
        walker.look = ahead && !ahead.climb ? {
            x: (wp.x + ahead.x) / 2,
            y: (wp.y + ahead.y) / 2,
            z: (wp.z + ahead.z) / 2
        } : {
            x: wp.x,
            y: wp.y,
            z: wp.z
        };
        if (wp.left < walker.bestLeft - 0.5) {
            walker.bestLeft = wp.left;
            walker.bestAt = now;
        }
        const gained = walker.startLeft - wp.left;
        if (gained >= 4 || now > walker.until || now - walker.bestAt > 2500) {
            dbg(`Свой ход: ${gained >= 4 ? "выбрался" : now - walker.bestAt > 2500 ? "не продвигаюсь" : "время вышло"} (+${gained.toFixed(0)} бл.), дальше Baritone`);
            walkerStop(true);
        }
    };
    const movingTick = (c, now)=>{
        if (walker.active) {
            walkerTick(c, now);
            return;
        }
        const b = getBaritone();
        const here = player.position;
        // 1) персонаж стоит на месте или дёргается туда-сюда (скалк, сенсоры, плиты)
        if (!canOpen(c)) {
            const pathing = !!b && b.isPathing;
            if (Math.hypot(here.x - moveWatch.pos.x, here.z - moveWatch.pos.z) > 0.6 || Math.abs(here.y - moveWatch.pos.y) > 1.2) {
                moveWatch.at = now;
                moveWatch.pos = {
                    ...here
                };
                moveWatch.nudged = false;
            } else if (pathing && !moveWatch.nudged && now - moveWatch.at > 800) {
                // Baritone идёт, а мы на месте (плита, ступенька, свеча) — подпрыгнем
                moveWatch.nudged = true;
                nudgeUntil = now + 500;
                dbg("Стою на месте — подпрыгиваю");
            } else if (now - moveWatch.at > (pathing ? 2200 : 3000)) {
                const sameSpot = moveWatch.spot && dist(moveWatch.spot, here) < 1.5;
                moveWatch.stalls = sameSpot ? moveWatch.stalls + 1 : 1;
                moveWatch.spot = {
                    ...here
                };
                moveWatch.at = now;
                moveWatch.pos = {
                    ...here
                };
                leg.clean = false;
                moveWatch.nudged = false;
                dbg(`Стою на месте (попытка ${moveWatch.stalls})`);
                if (startWalker(c, "Застрял")) return;
                if (moveWatch.stalls >= 4) {
                    stopMoving();
                    pathFailed(c, "Застрял по дороге");
                    return;
                }
                try {
                    b?.forceCancel();
                } catch  {}
                setGoal(c);
                return;
            }
        }
        // 2) долго нет прогресса к цели (ходим кругами)
        const d = dist(here, center(c));
        if (d < progress.d - 1) {
            progress.d = d;
            progress.at = now;
        } else if (now - progress.at > 15000) {
            progress = {
                at: now,
                d
            };
            if (startWalker(c, "Долго не приближаюсь")) return;
            pathFailed(c, "Не могу подойти");
            return;
        }
        // 3) Baritone стоит без пути
        if (b && !b.isPathing && !b.hasPath && !canOpen(c) && now - lastGoalAt > 2000) {
            idleRepaths++;
            if (idleRepaths >= 2 && startWalker(c, "Baritone стоит")) {
                idleRepaths = 0;
                return;
            }
            if (idleRepaths >= 4) {
                idleRepaths = 0;
                pathFailed(c, "Baritone не идёт");
                return;
            }
            setGoal(c);
        } else if (b?.isPathing) {
            idleRepaths = 0;
        }
        if (canOpen(c) && c.source === "timer" && now - c.lastTimerSeen < 1000) {
            stopMoving();
            state = "waiting";
        } else if (canOpen(c) && session.hasBaritone && !session.baritone.isPathing && c.source !== "ready") {
            state = "waiting";
        }
    };
    // ---------- отладка ----------
    const debugDump = ()=>{
        if(autoMode()) searchDiagnostic();
        const me = player.position;
        say(`§7Прыжков на препятствия ${jumps} · скорость ${Number.isFinite(motion.speed) ? (motion.speed * 20).toFixed(1) : "?"} бл/с`);
        const near = [];
        for (const e of session.entityState.entities.values()){
            if (e === player) continue;
            if (dist(e.position, me) > 12) continue;
            let name = "";
            try {
                name = e.name;
            } catch  {}
            if (!name) continue;
            const id = e instanceof EntityCreature ? e.identifier : e.constructor.name;
            near.push(`${id} "${name.replace(/§./g, "")}" ${dist(e.position, me).toFixed(0)}м`);
        }
        say(`§7Сущности с именем рядом (${near.length}): ${near.slice(0, 5).join(" | ") || "нет"}`);
        const b = getBaritone();
        say(`§7Baritone: ${b ? `${b.isPathing ? "идёт" : "стоит"}, событие ${lastEvent || "—"}` : "нет"} · состояние ${stateLabel[state]} · голод ${hunger < 0 ? "?" : hunger} · таймеры ×${globalTimerRate.toFixed(2)} · дорога ×${speedFactor.toFixed(2)} · прыжков ${jumps} · карта ${grid ? Math.round(grid.progress * 100) : 0}%`);
        say(`§7Маршрут: ${target ? `иду #${target.idx + 1} (${target.source})` : "цели нет"} · сундуков в списке ${chests.length}`);
        const zs = zonesNow();
        say(`§7v7: лут после нуля +${(zeroDelayMs() / 1000).toFixed(2)} с (${o.zero.mode.value}${Number.isFinite(refill.ms) ? `, выучено ${(refill.ms / 1000).toFixed(2)} с ×${refill.n}` : ", ещё не выучено"}) · свой бег ${drive.banned ? "запрещён сервером" : drive.mode || "нет"} · пауза на окне ${o.route.pauseOnScreen.value ? "да" : "нет"} · полных сундуков базы ${fullBoxes.size} · зоны: город ${zs.city.length}, спавн ${zs.spawn.length}${inSpawn() ? " (я на спавне)" : ""} · стопки ${seenMax.size ? [
            ...seenMax
        ].filter(([, n])=>n > 1).slice(0, 4).map(([k, n])=>`${k.replace(/^minecraft:/, "")}×${n}`).join(", ") || "—" : "—"}${maxHackFailed ? " (maxStack не меняется)" : ""}`);
    };
    // ---------- включение/выключение ----------
    ctx.onEnable(()=>{
        enabled = true;
        codeCache.clear(); // кэш блоков мог устареть, пока модуль был выключен
        state = "idle";
        target = null;
        lastPlanAt = 0;
        aim = null;
        lookTarget = null;
        baritoneLook = null;
        chestAim = null;
        keepMoving = false;
        aimVel = {
            yaw: 0,
            pitch: 0
        };
        motion = {
            heading: null,
            speed: 0,
            last: null
        };
        prevWant = null;
        eat.broken = false;
        eat.fails = 0;
        eat.phase = "";
        eat.method = 0;
        for (const c of chests){
            c.blockedUntil = 0;
            c.blockKind = "";
            c.blockedFrom = null;
            c.opens = [];
            c.emptyStreak = 0;
            c.openFails = 0;
        }
        clearPathBlocks();
        stranded = {
            at: 0,
            pos: null,
            saidAt: 0
        };
        stats = {
            loots: 0,
            items: 0,
            startedAt: Date.now(),
            trips: 0,
            deaths: 0,
            deposited: 0,
            unsticks: 0,
            hits: 0,
            flees: 0
        };
        flee = newFlee();
        dodge = {
            active: false,
            at: 0,
            checkAt: 0,
            cell: null
        };
        preOpen = newPreOpen();
        openIsPre = false;
        foes.clear();
        swings.clear();
        fleeTimes.length = 0;
        hurtAt = 0;
        lastHitAt = 0;
        lastHurtByPlayerAt = 0;
        lastHealth = -1;
        chatLock = {
            until: 0,
            at: 0,
            text: ""
        };
        nudgeUntil = 0;
        goalFails = 0;
        jumps = 0;
        // что лежит в хотбаре сейчас — своё, это не сдаём
        hotbarSnap = player.inventory.content.slice(0, 9).map((it)=>it?.definition.name ?? "");
        trip = newTrip();
        death = newDeath();
        teach = {
            kind: "",
            until: 0
        };
        walker.active = false;
        walker.wp = null;
        walker.look = null;
        walker.uses = [];
        wasInCity = false;
        afterDeath = false;
        awayByUser = false;
        awaySince = 0;
        awaySaidAt = 0;
        pauseUntil = 0;
        tripCooldownUntil = 0;
        cityFails = 0;
        homeFails = 0;
        lastPos = null;
        drinkBroken = false;
        drinkFails = 0;
        lastDrinkTry = 0;
        workingMethod = "";
        // уже выпитое зелье (эффект виден клиенту) — не пьём сразу второе
        invisUntil = 0;
        try {
            const ef = player.effects?.get("minecraft:invisibility");
            if (ef) invisUntil = Date.now() + (ef.duration > 0 ? ef.duration * 50 : 60000);
        } catch  {}
        cmdReply = {
            at: 0,
            text: "",
            kind: "",
            secs: 0,
            still: false
        };
        lastCmd = {
            text: "",
            at: 0,
            chat: false
        };
        warmStillSeen = false;
        // v7: полные сундуки базы — заново проверим после перезапуска; бег «сам» снова разрешён
        fullBoxes.clear();
        stepStuck = 0;
        lastStepJumpAt = 0;
        climbNow = false;
        zoneCache = {
            key: "",
            city: [],
            spawn: []
        };
        drive = {
            mode: "",
            inputTicks: 0,
            lastInput: 0,
            stall: 0,
            banned: false,
            corrections: [],
            dir: null,
            up: false,
            analogFailAt: 0,
            lastAt: 0
        };
        refill.live = 0;
        refill.reopenFill = 0;
        refill.los = [];
        if (autoMode()) {
            // включили в другом месте — ищем заново, иначе продолжаем со старыми таймерами
            if (search.anchor && dist(search.anchor, player.position) > o.search.radius.value) buildChests();
            search.lastCycleAt=0; search.running=false; search.job=null; search.anchor=null;
            say(`Автопоиск вокруг игрока: радиус ${o.search.radius.value}, высота ±${o.search.height.value}.`);
        } else if (chests.length === 0) say("Список сундуков пуст — добавь координаты в настройках.");
        say(`v${VERSION} включён. Created by Lunex_mcpe`);
        if (o.storage.value && !storageList().length) say("«Сдавать лут на базе» включено, но сундуки для лута не заданы — нажми «Запомнить сундук для лута» и открой сундук.");
        else if (o.storage.value && (!homeReady() || !cityReady())) say("Для сдачи лута нужны обе команды: на базу и в город (раздел «Телепорты»).");
        applySettings();
        widget.show();
        checkBaritoneAt = Date.now() + 2000;
    });
    ctx.onDisable(()=>{
        enabled = false;
        collecting=false; flushMemo(Date.now(),true); resetScout();
        try {
            driveStop("модуль выключен");
        } catch  {}
        flee = newFlee();
        dodge.active = false;
        walkerStop(false);
        abortTrip();
        teach = {
            kind: "",
            until: 0
        };
        if (session.hasBaritone) {
            session.baritone.cancel();
            if (savedSettings) session.baritone.setSettings(savedSettings);
        }
        savedSettings = null;
        baritone?.events.off("path_event", onPathEvent);
        baritone = null;
        try {
            player.rotationScheduler.cancel(ctx);
        } catch  {}
        aim = null;
        if (state === "looting" || state === "opening") closeChest();
        if (eat.moved && eat.phase && eat.phase !== "close") {
            // модуль выключили посреди еды — возвращаем предмет в руку
            try {
                const inv = player.inventory;
                if (openOwnInventory()) {
                    if (inv.content[eat.src]) safeMove(inv, eat.src, inv, eat.hand);
                    else if (inv.content[eat.hand]) safeMove(inv, eat.hand, inv, eat.src);
                }
            } catch  {}
        }
        closeOwnInventory();
        restoreMax();
        eat.phase = "";
        state = "idle";
        target = null;
        widget.hide();
        render(null, widget.root);
    });
    // ---------- HUD ----------
    const widget = ctx.createWidget({
        style: "hud",
        visible: false,
        placement: o.placement
    });
    widget.onDestroy(()=>render(null, widget.root));
    ctx.on("tick", ()=>{
        if (tickCount % 5 !== 0) return;
        if (!o.hud.value) {
            render(null, widget.root);
            return;
        }
        const now = Date.now();
        const me = player.position;
        const hc = o.hud.child;
        const style = hc.style.value;
        const full = style === "Полный", mini = style === "Минимальный";
        const list = chests.filter((c)=>!c.gone && !c.ignored);
        const readyKey = (c)=>isBlocked(c, now) ? Infinity : effectiveReadyAt(c, now);
        if (hc.sort.value === "По номеру") list.sort((a, b)=>a.idx - b.idx);
        else list.sort((a, b)=>readyKey(a) - readyKey(b) || a.idx - b.idx);
        const status = (c)=>{
            if (isBlocked(c, now)) return {
                t: "проп.",
                col: "#ff7a7a"
            };
            if (c.source === "unknown") return {
                t: "?",
                col: "#bbbbbb"
            };
            const r = effectiveReadyAt(c, now);
            if (r <= now) return c.source === "ready" ? {
                t: "готов",
                col: "#6dff8a"
            } : {
                t: "готов?",
                col: "#d6ff6d"
            };
            if (c.source === "ready") return {
                t: fmt(r - now),
                col: "#7ad7ff"
            }; // таймер на нуле — ждём, когда положат лут
            if (c.source === "timer") return {
                t: fmt(r - now),
                col: "#ffffff"
            };
            return {
                t: `~${fmt(r - now)}`,
                col: "#9a9a9a"
            };
        };
        const dim = "#9a9a9a";
        const chip = (c)=>{
            const st = status(c);
            const cur = c === target;
            return /*#__PURE__*/ h("div", {
                key: String(c.idx),
                style: {
                    color: cur ? "var(--primary)" : st.col,
                    fontWeight: cur ? "bold" : "normal"
                }
            }, /*#__PURE__*/ h("span", {
                style: {
                    color: cur ? "var(--primary)" : dim
                }
            }, `#${c.idx + 1}`), ` ${st.t}`);
        };
        /** Сетка сундуков: колонки — столбики (так они ровные и в lite-HUD), по строкам слева направо. */ const chipGrid = (items)=>{
            const cols = clamp(Math.round(hc.cols.value), 1, 12);
            const rowsMax = Math.round(hc.rows.value);
            const cap = rowsMax > 0 ? cols * rowsMax : Infinity;
            const shown = items.length > cap ? items.slice(0, cap > 1 ? cap - 1 : 1) : items;
            const cells = shown.map(chip);
            if (shown.length < items.length && cap > 1) cells.push(/*#__PURE__*/ h("div", {
                key: "more",
                style: {
                    color: dim
                }
            }, `+${items.length - shown.length}`));
            const columns = [];
            for(let j = 0; j < Math.min(cols, cells.length); j++){
                const col = [];
                for(let i = j; i < cells.length; i += cols)col.push(cells[i]);
                columns.push(/*#__PURE__*/ h("div", {
                    key: `k${j}`,
                    style: {
                        display: "flex",
                        flexDirection: "column"
                    }
                }, col));
            }
            return /*#__PURE__*/ h("div", {
                style: {
                    display: "flex",
                    flexDirection: "row",
                    gap: "0.65em",
                    marginTop: "0.1em"
                }
            }, columns);
        };
        const tripStep = trip.steps[0];
        const where = state === "trip" ? [
            tripStep ? stepName(tripStep) : "",
            trip.info
        ].filter(Boolean).join(": ") : state === "away" ? `до сундуков ${Math.round(nearestChestDist())}м` : state === "teach" ? `${Math.max(0, Math.ceil((teach.until - now) / 1000))} с` : "";
        let seen = 0;
        for (const f of foes.values())if (realFoe(f) && now - f.at < 1500 && dist(f.pos, me) < 48) seen++;
        const extra = [
            where,
            collecting ? `ручной скан: ${memoFor(worldKey()).size} координат` : "",
            state === "scouting" && scout.goal ? `точка ${Math.floor(scout.goal.q.x)}, ${Math.floor(scout.goal.q.z)}` : "",
            state === "flee" ? `${Math.round(flee.bestD)}/${o.pvp.fleeDist.value} бл.` : "",
            dodge.active && state === "waiting" ? "отхожу от игрока" : "",
            now - lastHitAt < 4000 ? "меня бьют!" : "",
            seen ? `игроков ${seen}` : "",
            eatActive() ? eat.kind === "potion" ? "пью зелье" : "ем" : "",
            walker.active ? "выбираюсь сам" : "",
            drive.mode ? "веду сам (Baritone встал)" : userBusy() ? "жду, пока закроешь окно" : "",
            climbNow ? "на лиане" : "",
            calmHere() && seen ? "спавн — не убегаю" : "",
            autoMode() && (search.cycles === 0 || !list.length) ? "ищу сундуки" : "",
            grid && !grid.ready && o.route.useMap.value ? `карта ${Math.round(grid.progress * 100)}%` : ""
        ].filter(Boolean).join(" · ");
        // в минимальном виде — только следующий сундук в той же строке
        const next = mini ? list.find((c)=>c !== target && !isBlocked(c, now)) : undefined;
        const head = /*#__PURE__*/ h("div", null, /*#__PURE__*/ h("span", {
            style: {
                color: "var(--primary)",
                fontWeight: "bold"
            }
        }, "AW"), ` ${stateLabel[state]}`, target ? /*#__PURE__*/ h("span", {
            style: {
                color: "#dddddd"
            }
        }, ` → #${target.idx + 1} ${dist(me, center(target)).toFixed(0)}м`) : null, next ? /*#__PURE__*/ h("span", {
            style: {
                color: status(next).col
            }
        }, ` · дальше #${next.idx + 1} ${status(next).t}`) : null, extra ? /*#__PURE__*/ h("span", {
            style: {
                color: "#ffd36d"
            }
        }, ` · ${extra}`) : null);
        const small = {
            color: "#b4b4b4",
            fontSize: "0.85em"
        };
        let statLine = null;
        if (!mini && (hc.stats.value || full)) {
            const elapsed = now - stats.startedAt;
            const perHour = elapsed > 60000 ? Math.round(stats.loots / (elapsed / 3600000)) : null;
            const pots = o.invis.value ? potionCount() : 0;
            const parts = [
                `лут ${stats.loots}${perHour !== null ? ` (${perHour}/ч)` : ""}`,
                `предм. ${stats.items}`,
                o.autoEat.value ? `голод ${hunger < 0 ? "?" : hunger}${eat.broken ? " (выкл.)" : ""}` : "",
                o.invis.value ? `нев. ${invisActive(now) ? invisUntil > now ? fmt(invisUntil - now) : "да" : "нет"}${pots ? ` ×${pots}` : ""}` : "",
                stats.trips ? `база ${stats.trips}×` : "",
                stats.deposited ? `сдал ${stats.deposited}` : "",
                stats.deaths ? `смертей ${stats.deaths}` : "",
                stats.hits ? `били ${stats.hits}×` : "",
                stats.flees ? `убегал ${stats.flees}×` : ""
            ].filter(Boolean).join(" · ");
            statLine = /*#__PURE__*/ h("div", {
                style: small
            }, parts);
        }
        let details = null;
        if (full) {
            const z = o.zero.mode.value;
            const parts = [
                `${autoMode() ? "найдено" : "сундуков"} ${list.length}`,
                `нуль +${(zeroDelayMs() / 1000).toFixed(1)} с${z === Z_LEARN ? Number.isFinite(refill.ms) ? " (выучено)" : " (учусь)" : ""}`,
                fullBoxes.size ? `полных сундуков базы ${fullBoxes.size}` : "",
                drive.banned ? "бег с окном выкл." : "",
                `v${VERSION}`
            ].filter(Boolean).join(" · ");
            details = /*#__PURE__*/ h("div", {
                style: small
            }, parts);
        }
        const scale = clamp(hc.scale.value, 50, 200) / 100;
        const bg = clamp(hc.bg.value, 0, 100);
        render(/*#__PURE__*/ h("div", {
            style: {
                fontSize: `calc(${(10 * scale).toFixed(2)}px * var(--hud-scale))`,
                padding: "0.2em 0.45em",
                borderRadius: "0.4em",
                background: `rgb(0 0 0 / ${bg}%)`,
                color: "white",
                whiteSpace: "nowrap",
                lineHeight: "1.2em"
            }
        }, head, statLine, details, !mini && list.length ? /*#__PURE__*/ h("div", {
            style: small
        }, chipGrid(list)) : null), widget.root);
    });
});
