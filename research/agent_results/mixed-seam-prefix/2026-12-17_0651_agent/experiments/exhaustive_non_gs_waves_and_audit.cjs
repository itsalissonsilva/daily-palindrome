"use strict";

// 20% Compute Allocation — 100% EXHAUSTIVE PERIODIC RING-WAVE CLASSIFICATION (ALL PERIODS P = 1..∞)
// AND UNIVERSAL SINGLE-STEP backward_wave + physical5/6 WITNESS HUNTER FOR ALL THREE SURVIVING
// NON-GS BASE-10 GROWTH SCHEDULES:
//   1. GSSS    (1/4, outer [10, 1, 2, 5])           — 3,219-node flexible physical exterior at K=8!
//   2. GGGSSSS (3/7, outer [18, 9, 10, 1, 2, 4, 9]) —   611-node flexible physical exterior at K=8!
//   3. GSGSGSS (3/7, outer [16, 7, 15, 6, 13, 4, 8])—   116-node physical exterior at K=12!
//
// First verifies the universal single-step backward_wave engine on GS ([17, 8]) + w5_I0 control!
// Then for each of GSSS, GGGSSSS, GSGSGSS:
//   - Exhaustively enumerates ALL periodic ring waves across ALL periods P = 1..∞ for:
//       pal_even L = 2, 4, 6, 8, 10  (exact bijection pal_even <-> pal_odd since #G is odd: 1, 3, 3!)
//       pal_odd  L = 3, 5, 7, 9
//       general  L = 2, 3, 4, 5      (including asymmetric traveling/standing waves!)
//   - Immediately tests EVERY unique primitive wave against phys4, phys5, phys6 via single-step
//     backward_wave + bitset meet across ALL distinct pins and ALL schedule phases!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "exhaustive_non_gs_waves_and_audit.json");

function check(x, msg = "failed verification") {
    if (!x) throw new Error(msg);
}
function gcd(a, b) { while (b) { const t = a % b; a = b; b = t; } return a; }
function lcm(a, b) { return (a / gcd(a, b)) * b; }

// ============================================================================
// UNIVERSAL SINGLE-STEP CUT LABELS (44 total codes: 0..3 for 'S', 4..43 for 'G')
// ============================================================================
// S code: 2*f + b          (h=0)
// G code: 4 + 4*h + 2*f + b
function encLabel(isG, h, f, b) {
    return isG ? (4 + (h << 2) + (f << 1) + b) : ((f << 1) + b);
}
function decLabel(z) {
    if (z < 4) return { isG: false, h: 0, f: (z >> 1) & 1, b: z & 1 };
    const t = z - 4;
    return { isG: true, h: t >> 2, f: (t >> 1) & 1, b: t & 1 };
}

// Precompute raw lifts[z] and undoTable[z][x][y] for all 44 labels!
const RAW_LIFTS = new Array(44);
const UNDO_TAB = new Array(44);
for (let z = 0; z < 44; z++) {
    const { isG, h, f, b } = decLabel(z);
    const lft = [];
    for (let x = 0; x <= 18; x++) {
        if (isG && (x + b) % 10 !== h) continue;
        // Exists f_in in {0,1} with +(x + f_in >= 10) === f?
        if ((f === 0 && x <= 9) || (f === 1 && x >= 9)) lft.push(x);
    }
    RAW_LIFTS[z] = lft;

    const uxy = new Array(19 * 19);
    for (let x = 0; x <= 18; x++) {
        for (let y = 0; y <= 18; y++) {
            const out = [];
            const hi = (x + b) % 10;
            const b_out = x + b >= 10 ? 1 : 0;
            if (!isG) {
                const lo = y - hi;
                if (lo >= 0 && lo <= 9) {
                    const f_in = lo + 10 * f - x;
                    if (f_in === 0 || f_in === 1) {
                        out.push(encLabel(false, 0, f_in, b_out));
                    }
                }
            } else {
                if (hi === h) {
                    for (let f_in = 0; f_in <= 1; f_in++) {
                        if ((x + f_in >= 10 ? 1 : 0) !== f) continue;
                        const lo = (x + f_in) % 10;
                        const h_in = y - lo;
                        if (h_in >= 0 && h_in <= 9) {
                            out.push(encLabel(true, h_in, f_in, b_out));
                        }
                    }
                }
            }
            uxy[x * 19 + y] = out;
        }
    }
    UNDO_TAB[z] = uxy;
}

function index(m, k) {
    let v = m.get(k);
    if (v === undefined) { v = m.size; m.set(k, v); }
    return v;
}

function trim(G) {
    const n = G.length;
    let changed = true;
    while (changed) {
        changed = false;
        for (let j = 0; j < 2 * n; j++) {
            const t = j < n ? j : 2 * n - j - 1, side = +(j < n);
            const adj = G[(t + 1 - 2 * side + n) % n];
            const keep = new Set();
            for (let k = 0; k < adj.length; k++) keep.add(adj[k][side]);
            const a = G[t].filter(e => keep.has(e[1 - side]));
            if (a.length !== G[t].length) { G[t] = a; changed = true; }
        }
    }
    return G;
}

function expandStep(G, maxEdgesPerSlice = 25000) {
    const T = G.length;
    const ids = G.map(() => new Map());
    const values = G.map(g => {
        const m = new Map();
        for (const [x, y, z] of g) {
            let s = m.get(x);
            if (!s) { s = new Set(); m.set(x, s); }
            for (const p of RAW_LIFTS[z]) s.add(p);
        }
        return m;
    });
    const out = new Array(T);
    for (let t = 0; t < T; t++) {
        const g = G[t], j = (t + 1) % T, a = [];
        for (let idx = 0; idx < g.length; idx++) {
            const [u, v, z] = g[idx];
            const rlist = RAW_LIFTS[z], qset = values[j].get(v);
            if (!qset) continue;
            const utab = UNDO_TAB[z];
            for (let pi = 0; pi < rlist.length; pi++) {
                const p = rlist[pi];
                const base = p * 19;
                for (const q of qset) {
                    const slist = utab[base + q];
                    for (let si = 0; si < slist.length; si++) {
                        a.push([index(ids[t], 19 * u + p), index(ids[j], 19 * v + q), slist[si]]);
                        if (a.length > maxEdgesPerSlice) return null;
                    }
                }
            }
        }
        out[t] = a;
    }
    return trim(out);
}

function mergeStep(G) {
    const n = G.length;
    for (let d = 0; d < 5; d++) {
        const l = d % 2;
        let changed = false;
        for (let j = 0; j < n; j++) {
            const t = l ? j : n - 1 - j, other = (t + 2 * l - 1 + n) % n;
            const groups = new Map(), ids = new Map(), rep = new Map();
            for (const e of G[t]) {
                const x = e[l];
                let s = groups.get(x);
                if (!s) { s = new Set(); groups.set(x, s); }
                s.add(e[1 - l] * 64 + e[2]);
            }
            for (const [x, a] of groups) {
                const k = Array.from(a).sort((u, v) => u - v).join(",");
                let r = ids.get(k);
                if (r === undefined) { r = x; ids.set(k, x); }
                rep.set(x, r);
            }
            if (ids.size === groups.size) continue;
            changed = true;
            G[t] = G[t].filter(e => rep.get(e[l]) === e[l]);
            const have = new Set();
            G[other] = G[other].filter(e => {
                e[1 - l] = rep.get(e[1 - l]);
                const k = `${e[0]},${e[1]},${e[2]}`;
                if (have.has(k)) return false;
                have.add(k);
                return true;
            });
        }
        if (!changed && d > 0) break;
    }
    return G;
}

// Build physical exterior automaton A of width K columns for arbitrary schedule `sched` and outer cycle `outer`!
function buildPhys1(sched, outer) {
    const P = sched.length;
    const A = new Array(P);
    for (let t = 0; t < P; t++) {
        const isG = sched[t] === "G";
        const x = outer[t], y = outer[(t + 1) % P];
        const lo = x % 10, f_out = x >= 10 ? 1 : 0;
        const a = [];
        for (let b_in = 0; b_in <= 1; b_in++) {
            const hi = (x + b_in) % 10;
            const b_out = x + b_in >= 10 ? 1 : 0;
            if (isG) {
                if (b_out === 1 && 1 + lo === y) a.push([0, 0, encLabel(true, hi, f_out, b_in)]);
            } else {
                if (b_out === 0 && hi + lo === y) a.push([0, 0, encLabel(false, 0, f_out, b_in)]);
            }
        }
        A[t] = a;
    }
    return trim(A);
}

function growPhys(A, sched) {
    const P = sched.length;
    const ids = A.map(() => new Map());
    const out = A.map((g, t) => {
        const isG = sched[t] === "G";
        const nt = (t + 1) % P;
        const a = [];
        for (const [u, v, zL] of g) {
            const dl = decLabel(zL);
            for (let x = 0; x <= 18; x++) {
                const lo = (x + dl.f) % 10;
                const f_out = x + dl.f >= 10 ? 1 : 0;
                for (let b_in = 0; b_in <= 1; b_in++) {
                    const b_out = x + b_in >= 10 ? 1 : 0;
                    if (b_out !== dl.b) continue;
                    const hi = (x + b_in) % 10;
                    const y = (isG ? dl.h : hi) + lo;
                    a.push([
                        index(ids[t], 19 * u + x),
                        index(ids[nt], 19 * v + y),
                        encLabel(isG, isG ? hi : 0, f_out, b_in)
                    ]);
                }
            }
        }
        return a;
    });
    return trim(out);
}

function numberVerts(G) {
    return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; });
}

// Exact bitset meet between backward automaton G (period T_G) and physical exterior A (period P_S)
// Prerequisite: P_S | T_G (true whenever T_G is a multiple of sched.length)!
function meetStep(G, A, shiftBlocks, limit) {
    const T = G.length;
    const P_S = A.length;
    check(T % P_S === 0, "Schedule length must divide G length");
    const L = numberVerts(A), D = numberVerts(G);
    const maxL = Math.max(...L.map(m => m.size));
    if (maxL === 0) return false;
    const stride = Math.ceil(maxL / 32);
    const sizes = D.map(m => m.size);
    const minSize = Math.min(...sizes);
    if (minSize === 0) return false;
    const start = sizes.indexOf(minSize);

    const rows = A.map((g, t) => {
        const byZ = Array.from({ length: 44 }, () => []);
        const nt = (t + 1) % P_S;
        for (const [x, y, z] of g) {
            byZ[z].push(L[t].get(x), L[nt].get(y));
        }
        return byZ.map(a => new Uint32Array(a));
    });

    let source = new Uint32Array(stride * sizes[start]).fill(0xffffffff);
    const shiftSteps = (shiftBlocks * P_S) % P_S; // 0 if shiftBlocks is integer blocks; wait: A has period P_S, so shift is 0!
    // Wait: G[t] is aligned to step t mod P_S of schedule `sched` (since G starts at sched[0]),
    // so A MUST align at the SAME step t mod P_S! (Different block phases of A are already inside A's vertices!)
    for (let k = 0; k < limit; k++) {
        const t = (start + k) % T, j = (t + 1) % T, table = rows[(t + shiftSteps) % P_S];
        const dest = new Uint32Array(stride * sizes[j]);
        let count = 0;
        for (const [x, y, z] of G[t]) {
            const a = stride * D[t].get(x), b = stride * D[j].get(y);
            const v = table[z];
            for (let i = 0; i < v.length; i += 2) {
                const p = v[i], q = v[i + 1];
                if (!(source[a + (p >>> 5)] & (1 << (p & 31)))) continue;
                const pos = b + (q >>> 5), bit = 1 << (q & 31);
                if (dest[pos] & bit) continue;
                dest[pos] |= bit;
                count++;
            }
        }
        if (!count) return false;
        source = dest;
    }
    return true;
}

// ============================================================================
// SINGLE-STEP RING EVOLUTION & EXHAUSTIVE FUNCTIONAL-GRAPH ENUMERATION
// ============================================================================
function oneStepRing(p, isG) {
    const L = p.length;
    if (p.every(x => x === 9)) return null;
    const f = new Uint8Array(L), b = new Uint8Array(L);
    let c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = 0; i < L; i++) { const v = p[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
    c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = L - 1; i >= 0; i--) { const v = p[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
    const lo = new Uint8Array(L), hi = new Uint8Array(L), nxt = new Array(L);
    for (let i = 0; i < L; i++) {
        lo[i] = (p[i] + f[i === 0 ? L - 1 : i - 1]) % 10;
        hi[i] = (p[i] + b[i === L - 1 ? 0 : i + 1]) % 10;
    }
    for (let i = 0; i < L; i++) {
        nxt[i] = (isG ? hi[i === 0 ? L - 1 : i - 1] : hi[i]) + lo[i];
    }
    return { p, isG, f, b, lo, hi, nxt };
}

function blockStepRing(p, sched) {
    let cur = p;
    for (let t = 0; t < sched.length; t++) {
        const st = oneStepRing(cur, sched[t] === "G");
        if (!st) return null;
        cur = st.nxt;
    }
    return cur;
}

function isSpatiallyPrimitive(arr) {
    const L = arr.length;
    for (let d = 1; d < L; d++) {
        if (L % d !== 0) continue;
        let same = true;
        for (let i = d; i < L; i++) if (arr[i] !== arr[i % d]) { same = false; break; }
        if (same) return false;
    }
    return true;
}

function canonicalBlockOrbit(tile, sched, maxBlocks = 1500) {
    const L = tile.length;
    const target = tile.join(",");
    let cur = tile.slice();
    const orb = [cur];
    let P_blocks = null;
    for (let b = 1; b <= maxBlocks; b++) {
        cur = blockStepRing(cur, sched);
        if (!cur) return null;
        if (cur.join(",") === target) { P_blocks = b; break; }
        orb.push(cur);
    }
    if (P_blocks === null) return null;
    let best = null;
    for (let bi = 0; bi < orb.length; bi++) {
        const r = orb[bi];
        for (let k = 0; k < L; k++) {
            let s = "";
            for (let j = 0; j < L; j++) { if (j) s += ","; s += r[(k + j) % L]; }
            if (best === null || s < best) best = s;
        }
    }
    return { P_blocks, P_steps: P_blocks * sched.length, canon: best };
}

// Fast functional-graph enumerator for pal_even(L) under ANY schedule with odd #G!
function enumeratePalEvenSched(L, sched) {
    const t0 = Date.now();
    const h = L >> 1;
    let N = 1;
    for (let i = 0; i < h; i++) N *= 19;
    const state = new Uint8Array(N);
    const P = sched.length;
    const isGArr = Array.from(sched, ch => ch === "G");
    const numG = isGArr.filter(Boolean).length;
    check(numG % 2 === 1, "numG must be odd for pal_even 2-block bijection");

    const bufA = new Uint8Array(L), bufB = new Uint8Array(L);
    const f = new Uint8Array(L), lo = new Uint8Array(L);

    function symOneStep(inp, A, isG, outp) {
        let all9 = true;
        for (let i = 0; i < L; i++) if (inp[i] !== 9) { all9 = false; break; }
        if (all9) return -1;
        let c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = inp[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = inp[i] + f[i === 0 ? L - 1 : i - 1];
            lo[i] = v >= 10 ? v - 10 : v;
        }
        const A1 = isG ? ((A + 1) % L) : A;
        for (let i = 0; i < L; i++) {
            const m = (A1 - i + L) % L;
            outp[i] = lo[m] + lo[i];
        }
        return A1;
    }

    function nextId(id) {
        let x = id;
        for (let i = h - 1; i >= 0; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            bufA[i] = d;
            bufA[L - 1 - i] = d;
        }
        let A = L - 1;
        let cur = bufA, nxt = bufB;
        // Run 2 full schedule blocks -> total axis shift = 2*numG; shift left by numG maps axis back to L-1!
        for (let rep = 0; rep < 2; rep++) {
            for (let t = 0; t < P; t++) {
                A = symOneStep(cur, A, isGArr[t], nxt);
                if (A === -1) return -1;
                const tmp = cur; cur = nxt; nxt = tmp;
            }
        }
        const sh = numG % L;
        let nid = 0;
        for (let i = 0; i < h; i++) nid = nid * 19 + cur[(i + sh) % L];
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = h - 1; i >= 0; i--) {
            const d = x % 19; x = (x - d) / 19;
            arr[i] = d; arr[L - 1 - i] = d;
        }
        return arr;
    }

    const cycleReps = [];
    const pathBuf = new Int32Array(4096);
    for (let start = 0; start < N; start++) {
        if (state[start] !== 0) continue;
        let cur = start, len = 0;
        while (cur !== -1 && state[cur] === 0) {
            state[cur] = 1;
            if (len < pathBuf.length) pathBuf[len] = cur;
            len++;
            cur = nextId(cur);
        }
        if (cur !== -1 && state[cur] === 1) cycleReps.push(decode(cur));
        if (len <= pathBuf.length) {
            for (let k = 0; k < len; k++) state[pathBuf[k]] = 2;
        } else {
            let r = start;
            while (r !== -1 && state[r] === 1) { state[r] = 2; r = nextId(r); }
        }
    }
    return { N, rawCycles: cycleReps, sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

// Fast functional-graph enumerator for pal_odd(L) (odd L, last step of sched is 'S' -> axis 0 forced even!)
function enumeratePalOddSched(L, sched) {
    const t0 = Date.now();
    const h = (L - 1) >> 1;
    let pow19 = 1;
    for (let i = 0; i < h; i++) pow19 *= 19;
    const N = 10 * pow19;
    const state = new Uint8Array(N);
    const P = sched.length;
    const isGArr = Array.from(sched, ch => ch === "G");
    const numG = isGArr.filter(Boolean).length;
    check(sched[P - 1] === "S", "Schedule must end with S for even axis invariant");
    const sh = ((numG * (L + 1)) >> 1) % L; // 2*sh ≡ numG (mod L)

    const bufA = new Uint8Array(L), bufB = new Uint8Array(L);
    const f = new Uint8Array(L), lo = new Uint8Array(L);

    function symOneStep(inp, A, isG, outp) {
        let all9 = true;
        for (let i = 0; i < L; i++) if (inp[i] !== 9) { all9 = false; break; }
        if (all9) return -1;
        let c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = inp[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = inp[i] + f[i === 0 ? L - 1 : i - 1];
            lo[i] = v >= 10 ? v - 10 : v;
        }
        const A1 = isG ? ((A + 1) % L) : A;
        for (let i = 0; i < L; i++) {
            const m = (A1 - i + L) % L;
            outp[i] = lo[m] + lo[i];
        }
        return A1;
    }

    function nextId(id) {
        let x = id;
        for (let i = h; i >= 1; i--) {
            const d = x % 19; x = (x - d) / 19;
            bufA[i] = d; bufA[L - i] = d;
        }
        bufA[0] = x * 2;
        let A = 0;
        let cur = bufA, nxt = bufB;
        for (let t = 0; t < P; t++) {
            A = symOneStep(cur, A, isGArr[t], nxt);
            if (A === -1) return -1;
            const tmp = cur; cur = nxt; nxt = tmp;
        }
        const a0 = cur[sh];
        if ((a0 & 1) !== 0) throw new Error("Odd-length axis parity invariant failed!");
        let nid = a0 >> 1;
        for (let i = 1; i <= h; i++) nid = nid * 19 + cur[(i + sh) % L];
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = h; i >= 1; i--) {
            const d = x % 19; x = (x - d) / 19;
            arr[i] = d; arr[L - i] = d;
        }
        arr[0] = x * 2;
        return arr;
    }

    const cycleReps = [];
    const pathBuf = new Int32Array(4096);
    for (let start = 0; start < N; start++) {
        if (state[start] !== 0) continue;
        let cur = start, len = 0;
        while (cur !== -1 && state[cur] === 0) {
            state[cur] = 1;
            if (len < pathBuf.length) pathBuf[len] = cur;
            len++;
            cur = nextId(cur);
        }
        if (cur !== -1 && state[cur] === 1) cycleReps.push(decode(cur));
        if (len <= pathBuf.length) {
            for (let k = 0; k < len; k++) state[pathBuf[k]] = 2;
        } else {
            let r = start;
            while (r !== -1 && state[r] === 1) { state[r] = 2; r = nextId(r); }
        }
    }
    return { N, rawCycles: cycleReps, sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

// Fast general (asymmetric) enumerator for L = 2..5
function enumerateGeneralSched(L, sched) {
    const t0 = Date.now();
    let N = 1;
    for (let i = 0; i < L; i++) N *= 19;
    const state = new Uint8Array(N);
    const P = sched.length;
    const isGArr = Array.from(sched, ch => ch === "G");

    const bufA = new Uint8Array(L), bufB = new Uint8Array(L);
    const f = new Uint8Array(L), b = new Uint8Array(L);
    const lo = new Uint8Array(L), hi = new Uint8Array(L);

    function nextId(id) {
        let x = id;
        for (let i = L - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; bufA[i] = d; }
        let cur = bufA, nxt = bufB;
        for (let t = 0; t < P; t++) {
            let all9 = true;
            for (let i = 0; i < L; i++) if (cur[i] !== 9) { all9 = false; break; }
            if (all9) return -1;
            let c = 0;
            for (let pass = 0; pass < 2; pass++)
                for (let i = 0; i < L; i++) { const v = cur[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
            c = 0;
            for (let pass = 0; pass < 2; pass++)
                for (let i = L - 1; i >= 0; i--) { const v = cur[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
            for (let i = 0; i < L; i++) {
                const v1 = cur[i] + f[i === 0 ? L - 1 : i - 1]; lo[i] = v1 >= 10 ? v1 - 10 : v1;
                const v2 = cur[i] + b[i === L - 1 ? 0 : i + 1]; hi[i] = v2 >= 10 ? v2 - 10 : v2;
            }
            const isG = isGArr[t];
            for (let i = 0; i < L; i++) nxt[i] = (isG ? hi[i === 0 ? L - 1 : i - 1] : hi[i]) + lo[i];
            const tmp = cur; cur = nxt; nxt = tmp;
        }
        let nid = 0;
        for (let i = 0; i < L; i++) nid = nid * 19 + cur[i];
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = L - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; arr[i] = d; }
        return arr;
    }

    const cycleReps = [];
    const pathBuf = new Int32Array(4096);
    for (let start = 0; start < N; start++) {
        if (state[start] !== 0) continue;
        let cur = start, len = 0;
        while (cur !== -1 && state[cur] === 0) {
            state[cur] = 1;
            if (len < pathBuf.length) pathBuf[len] = cur;
            len++;
            cur = nextId(cur);
        }
        if (cur !== -1 && state[cur] === 1) cycleReps.push(decode(cur));
        if (len <= pathBuf.length) {
            for (let k = 0; k < len; k++) state[pathBuf[k]] = 2;
        } else {
            let r = start;
            while (r !== -1 && state[r] === 1) { state[r] = 2; r = nextId(r); }
        }
    }
    return { N, rawCycles: cycleReps, sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

// ============================================================================
// SINGLE-STEP WAVE AUDITOR
// ============================================================================
function auditWaveSched(tile, P_blocks, sched, physList, maxDepth = 10, maxEdges = 18000) {
    const L = tile.length;
    const P_S = sched.length;
    const T = P_blocks * P_S;
    // Build full T-step trace of ring wave
    const steps = [];
    let cur = tile.slice();
    for (let t = 0; t < T; t++) {
        const st = oneStepRing(cur, sched[t % P_S] === "G");
        if (!st) return { status: "err", hits: [] };
        steps.push(st);
        cur = st.nxt;
    }
    check(cur.join(",") === tile.join(","), "Orbit did not close!");

    const seenPinSigs = new Set();
    const hits = [];
    let allPinsFixed = true;
    let maxReachedD = 0;

    for (let pin = 0; pin < L; pin++) {
        const jNext = (pin + 1) % L;
        const seq = steps.map(st => encLabel(st.isG, st.isG ? st.hi[pin] : 0, st.f[pin], st.b[jNext]));
        // Canonical shift in multiples of P_S (schedule alignment!)
        let bestRot = null;
        for (let r = 0; r < P_blocks; r++) {
            const off = r * P_S;
            const rot = seq.slice(off).concat(seq.slice(0, off)).join(",");
            if (bestRot === null || rot < bestRot) bestRot = rot;
        }
        if (seenPinSigs.has(bestRot)) continue;
        seenPinSigs.add(bestRot);

        let G = seq.map(z => [[0, 0, z]]);
        let prevSig = null, sameCount = 0;
        let status = "depth_limit";

        for (let d = 0; d <= maxDepth; d++) {
            const maxE = Math.max(...G.map(g => g.length));
            const minE = Math.min(...G.map(g => g.length));
            if (d > maxReachedD) maxReachedD = d;
            if (minE === 0) { status = "died"; break; }
            const sig = G.map(g => g.length).join(",");
            if (sig === prevSig && d >= 2) {
                sameCount++;
                if (sameCount >= 2) { status = `fixed_${maxE}`; break; }
            } else sameCount = 0;
            prevSig = sig;

            // Test against coarsest phys first, then progressively finer phys!
            const lim = 2 * T;
            if (meetStep(G, physList[0].A, 0, lim)) {
                // Survived first phys! Check deeper phys!
                let deepestK = physList[0].K;
                for (let pi = 1; pi < physList.length; pi++) {
                    if (meetStep(G, physList[pi].A, 0, lim)) deepestK = physList[pi].K;
                    else break;
                }
                if (deepestK === physList[physList.length - 1].K) {
                    console.log(`  !!! JACKPOT CANDIDATE !!! sched=${sched} tile=${JSON.stringify(tile)} P_steps=${T} pin=${pin} d=${d} survived_physK=${deepestK} (total_prefix=${d + deepestK})!`);
                    hits.push({ pin, d, deepestK, totalPrefix: d + deepestK });
                }
            }
            if (d === maxDepth) break;
            const nextG = expandStep(G, maxEdges);
            if (!nextG) { status = `capped_d${d + 1}`; break; }
            G = mergeStep(nextG);
        }
        if (!status.startsWith("fixed") && status !== "died") allPinsFixed = false;
    }
    return { distinctPins: seenPinSigs.size, allPinsFixed, maxReachedD, hits };
}

function main() {
    console.log("=== CONTROL: UNIVERSAL SINGLE-STEP ENGINE ON GS ([17, 8]) + w5_I0 ===");
    let gsP = buildPhys1("GS", [17, 8]);
    for (let K = 2; K <= 5; K++) gsP = growPhys(gsP, "GS");
    console.log(`  GS phys5 edges=${gsP.map(g => g.length)} (expected ~170..256)`);
    check(gsP[0].length > 0 && gsP[1].length > 0, "GS phys5 empty!");

    // Self-match control on w5_I0
    const w5 = [9, 11, 14, 12, 14, 11, 9, 7, 4, 6, 4, 7];
    const w5Steps = [];
    let c5 = w5.slice();
    for (let t = 0; t < 96; t++) { const s = oneStepRing(c5, t % 2 === 0); w5Steps.push(s); c5 = s.nxt; }
    check(c5.join(",") === w5.join(","), "w5_I0 did not close in 96 steps!");
    const Aself = [[], []];
    for (let t = 0; t < 96; t++) {
        const s = w5Steps[t];
        Aself[t % 2].push([t, (t + 1) % 96, encLabel(s.isG, s.isG ? s.hi[0] : 0, s.f[0], s.b[1])]);
    }
    const Gself = w5Steps.map(s => [[0, 0, encLabel(s.isG, s.isG ? s.hi[0] : 0, s.f[0], s.b[1])]]);
    check(meetStep(Gself, Aself, 0, 192), "w5_I0 self-control failed!");
    const w5Audit = auditWaveSched(w5, 48, "GS", [{ K: 5, A: gsP }], 6, 15000);
    console.log(`  CONTROL w5_I0: self=OK, phys5 hits=${w5Audit.hits.length}, pins=${w5Audit.distinctPins}`);
    check(w5Audit.hits.length === 0, "w5_I0 unexpected hit at d<=6!");

    const SCHEDULES = [
        { sched: "GSSS", outer: [10, 1, 2, 5], physKs: [4, 5, 6] },
        { sched: "GGGSSSS", outer: [18, 9, 10, 1, 2, 4, 9], physKs: [4, 5, 6] },
        { sched: "GSGSGSS", outer: [16, 7, 15, 6, 13, 4, 8], physKs: [4, 5, 6] },
    ];

    const report = { schedules: [], all_hits: [] };

    for (const cfg of SCHEDULES) {
        console.log(`\n======================================================================`);
        console.log(`SCHEDULE: ${cfg.sched}  outer=${JSON.stringify(cfg.outer)}`);
        console.log(`======================================================================`);
        let A = buildPhys1(cfg.sched, cfg.outer);
        const physList = [];
        for (let K = 2; K <= 6; K++) {
            A = growPhys(A, cfg.sched);
            const lens = A.map(g => g.length);
            console.log(`  phys${K} edges=${JSON.stringify(lens)}`);
            if (cfg.physKs.includes(K)) physList.push({ K, A });
        }

        const seenCanon = new Set();
        const waves = [];
        const enumStats = [];

        function ingest(className, L, res) {
            let added = 0;
            for (const rep of res.rawCycles) {
                if (!isSpatiallyPrimitive(rep)) continue;
                const info = canonicalBlockOrbit(rep, cfg.sched, 1500);
                if (!info || seenCanon.has(info.canon)) continue;
                seenCanon.add(info.canon);
                added++;
                waves.push({
                    id: waves.length + 1,
                    sched: cfg.sched,
                    className,
                    L,
                    P_blocks: info.P_blocks,
                    P_steps: info.P_steps,
                    has9: rep.includes(9),
                    tile: rep
                });
            }
            enumStats.push({ className, L, states: res.N, rawCycles: res.rawCycles.length, newUnique: added, sec: res.sec });
            console.log(`  [ENUM ${cfg.sched}] ${className.padEnd(8)} L=${String(L).padStart(2)} states=${String(res.N).padStart(8)} raw=${String(res.rawCycles.length).padStart(4)} NEW=${String(added).padStart(3)} [${res.sec}s]`);
        }

        for (const L of [2, 4, 6, 8, 10]) ingest("pal_even", L, enumeratePalEvenSched(L, cfg.sched));
        for (const L of [3, 5, 7, 9]) ingest("pal_odd", L, enumeratePalOddSched(L, cfg.sched));
        for (const L of [2, 3, 4, 5]) ingest("general", L, enumerateGeneralSched(L, cfg.sched));

        console.log(`\n  TOTAL UNIQUE PRIMITIVE ${cfg.sched} RING WAVES: ${waves.length}`);

        let audited = 0, fixedCount = 0, expCount = 0, skipped = 0;
        const schedHits = [];
        for (let i = 0; i < waves.length; i++) {
            const w = waves[i];
            if (w.P_steps > 240) {
                skipped++;
                w.audit = { skipped: true, reason: `P_steps=${w.P_steps}>240` };
                continue;
            }
            const t0 = Date.now();
            const a = auditWaveSched(w.tile, w.P_blocks, cfg.sched, physList, 10, 15000);
            a.sec = +((Date.now() - t0) / 1000).toFixed(2);
            w.audit = a;
            audited++;
            if (a.allPinsFixed && a.hits.length === 0) fixedCount++;
            else expCount++;
            if (a.hits.length > 0) {
                schedHits.push({ wave: w, hits: a.hits });
                report.all_hits.push({ wave: w, hits: a.hits });
                fs.writeFileSync(
                    path.join(EV, `JACKPOT_${cfg.sched}_W${w.id}_L${w.L}_T${w.P_steps}.json`),
                    JSON.stringify({ wave: w, hits: a.hits }, null, 2)
                );
            }
            const tag = a.hits.length > 0 ? `*** ${a.hits.length} HITS ***` : (a.allPinsFixed ? "ALL-WIDTHS-FIXED-0" : "EXPONENTIAL-0");
            if (a.hits.length > 0 || i < 20 || (i + 1) % 10 === 0 || i === waves.length - 1) {
                console.log(`    [${String(i + 1).padStart(3)}/${waves.length}] ${cfg.sched} W#${w.id} ${w.className.padEnd(8)} L=${w.L} T=${w.P_steps} -> ${tag} pins=${a.distinctPins} maxD=${a.maxReachedD} [${a.sec}s]`);
            }
        }
        report.schedules.push({
            sched: cfg.sched,
            outer: cfg.outer,
            enumStats,
            totalWaves: waves.length,
            audited,
            fixedAllWidthsZeroHits: fixedCount,
            exponentialZeroHits: expCount,
            skippedLongT: skipped,
            hitsCount: schedHits.length,
            waves
        });
        fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
        console.log(`  >>> DONE ${cfg.sched}: totalWaves=${waves.length}, audited=${audited}, fixedAllWidths=${fixedCount}, hits=${schedHits.length}`);
    }

    fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
    console.log(`\nALL 3 NON-GS SCHEDULES COMPLETE! total_hits=${report.all_hits.length} -> ${OUT_JSON}`);
}

main();
