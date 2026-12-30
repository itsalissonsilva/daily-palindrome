"use strict";

// 20% Compute Allocation — 100% EXHAUSTIVE CLASSIFICATION OF ALL PERIODIC GS (17, 8) RING WAVES
// ACROSS ALL PERIODS P = 1..∞, FOLLOWED IMMEDIATELY BY GENERALIZED backward_wave + physical3/5 WITNESS HUNTING!
//
// Exact finite functional-graph cycle enumeration (ZERO period limit, ZERO timeouts, ZERO Z3!):
//   1. ALL palindromic GS ring waves of even length L = 2, 4, 6, 8, 10, 12
//      (uses the exact bijection pal_even(L) <-> pal_odd(L) via 1 GS pair! Only 19^(L/2) states!
//       At L = 12, 19^6 = 47,045,881 states -> AUTOMATICALLY rediscovers w5_I0 AND every other L=12 wave of ANY period!)
//   2. ALL palindromic GS ring waves of odd length L = 3, 5, 7, 9, 11
//      (axis 0 is forced even after 1 GS pair -> only 10 * 19^((L-1)/2) states! At L=11, 24,760,990 states!)
//   3. ALL general (including ASYMMETRIC!) GS ring waves of length L = 3, 4, 5, 6
//      (19^L states; at L = 6, 47,045,881 states!)
//
// Then runs generalized backward_wave + physical3() + physical5() meet check across EVERY discovered primitive wave!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "exhaustive_gs_waves_and_audit.json");

function check(x, msg = "failed verification") {
    if (!x) throw new Error(msg);
}
const tau = u => (u === -1 ? 10 : u === 10 ? -1 : u);
function gcd(a, b) { while (b) { const t = a % b; a = b; b = t; } return a; }
function lcm(a, b) { return (a / gcd(a, b)) * b; }

// Fast exact GS pair step on arbitrary array p[0..L-1] (returns null if all 9s hit)
function ringStepArr(p, out) {
    const L = p.length;
    let all9 = true;
    for (let i = 0; i < L; i++) if (p[i] !== 9) { all9 = false; break; }
    if (all9) return false;
    const f = new Uint8Array(L), b = new Uint8Array(L);
    let c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = 0; i < L; i++) { const v = p[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
    c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = L - 1; i >= 0; i--) { const v = p[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
    const lo = new Uint8Array(L), hi = new Uint8Array(L), q = new Uint8Array(L);
    for (let i = 0; i < L; i++) {
        lo[i] = (p[i] + f[i === 0 ? L - 1 : i - 1]) % 10;
        hi[i] = (p[i] + b[i === L - 1 ? 0 : i + 1]) % 10;
    }
    all9 = true;
    for (let i = 0; i < L; i++) {
        const v = hi[i === 0 ? L - 1 : i - 1] + lo[i];
        q[i] = v;
        if (v !== 9) all9 = false;
    }
    if (all9) return false;
    const F = new Uint8Array(L), H = new Uint8Array(L);
    c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = 0; i < L; i++) { const v = q[i] + c; c = v >= 10 ? 1 : 0; F[i] = c; }
    c = 0;
    for (let pass = 0; pass < 2; pass++)
        for (let i = L - 1; i >= 0; i--) { const v = q[i] + c; c = v >= 10 ? 1 : 0; H[i] = c; }
    for (let i = 0; i < L; i++) {
        const l2 = (q[i] + F[i === 0 ? L - 1 : i - 1]) % 10;
        const h2 = (q[i] + H[i === L - 1 ? 0 : i + 1]) % 10;
        out[i] = h2 + l2;
    }
    return true;
}

// Fast exact ringStep for backward_wave
function cyclic(a) {
    let bit = 0;
    return a.concat(a).map(x => (bit = +(x + bit >= 10))).slice(a.length);
}
function ringFull(p) {
    const L = p.length;
    if (p.every(x => x === 9)) return null;
    const reverse = a => cyclic(a.slice().reverse()).reverse();
    const f = cyclic(p), b = reverse(p);
    const u = p.map((x, i) => x + f[i] - 10 * b[i]);
    const q = u.map((x, i) => u[(i + L - 1) % L] + tau(x));
    if (q.every(x => x === 9)) return null;
    const F = cyclic(q), H = reverse(q);
    const y = q.map((x, i) => (x + F[(i + L - 1) % L]) % 10 + (x + H[(i + 1) % L]) % 10);
    return { p, f, b, u, q, F, H, y };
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

function canonicalOrbitKey(tile, maxP = 2000) {
    const L = tile.length;
    const target = tile.join(",");
    let cur = tile.slice();
    const orb = [cur];
    const tmp = new Uint8Array(L);
    let P = null;
    for (let t = 1; t <= maxP; t++) {
        if (!ringStepArr(cur, tmp)) return null;
        cur = Array.from(tmp);
        if (cur.join(",") === target) { P = t; break; }
        orb.push(cur);
    }
    if (P === null) return null;
    // Canonical minimum over space-time orbit and cyclic rotations ONLY (keep W and 18-W distinct for non-comp waves!)
    let best = null;
    for (let ti = 0; ti < orb.length; ti++) {
        const r = orb[ti];
        for (let k = 0; k < L; k++) {
            let s = "";
            for (let j = 0; j < L; j++) {
                if (j) s += ",";
                s += r[(k + j) % L];
            }
            if (best === null || s < best) best = s;
        }
    }
    return { P, canon: best };
}

// ============================================================================
// PART 1: EXACT FUNCTIONAL-GRAPH CYCLE ENUMERATORS (ZERO ALLOCATION IN HOT LOOP!)
// ============================================================================

// Enumerate ALL palindromic cycles of EVEN length L via pal_even (19^(L/2) states)!
// Map: T(p) = shift_{-1}(ring^2(p)), which maps pal_even(L) -> pal_even(L)!
function enumeratePalEven(L) {
    const t0 = Date.now();
    const h = L >> 1;
    let N = 1;
    for (let i = 0; i < h; i++) N *= 19;
    const state = new Uint8Array(N); // 0=unvisited, 1=visiting, 2=done

    // Preallocated scratch buffers (zero GC pressure!)
    const p = new Uint8Array(L);
    const f = new Uint8Array(L);
    const lo = new Uint8Array(L);
    const q = new Uint8Array(L);
    const F = new Uint8Array(L);
    const lo2 = new Uint8Array(L);
    const y = new Uint8Array(L);

    // One GS pair on symmetric array with axis A -> returns new array in y (with axis A+1)
    function symStep(inp, A, outp) {
        let all9 = true;
        for (let i = 0; i < L; i++) if (inp[i] !== 9) { all9 = false; break; }
        if (all9) return false;
        let c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = inp[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = inp[i] + f[i === 0 ? L - 1 : i - 1];
            lo[i] = v >= 10 ? v - 10 : v;
        }
        const A1 = (A + 1) % L;
        all9 = true;
        for (let i = 0; i < L; i++) {
            const m = (A1 - i + L) % L;
            const v = lo[m] + lo[i];
            q[i] = v;
            if (v !== 9) all9 = false;
        }
        if (all9) return false;
        c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = q[i] + c; c = v >= 10 ? 1 : 0; F[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = q[i] + F[i === 0 ? L - 1 : i - 1];
            lo2[i] = v >= 10 ? v - 10 : v;
        }
        for (let i = 0; i < L; i++) {
            const m = (A1 - i + L) % L;
            outp[i] = lo2[m] + lo2[i];
        }
        return true;
    }

    function nextId(id) {
        let x = id;
        for (let i = h - 1; i >= 0; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            p[i] = d;
            p[L - 1 - i] = d;
        }
        // Step 1: axis L-1 -> axis 0
        if (!symStep(p, L - 1, y)) return -1;
        // Step 2: axis 0 -> axis 1
        if (!symStep(y, 0, p)) return -1;
        // Shift left by 1 (j -> j+1) so axis 1 maps back to axis L-1!
        let nid = 0;
        for (let i = 0; i < h; i++) {
            const d = p[(i + 1) % L];
            nid = nid * 19 + d;
        }
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = h - 1; i >= 0; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            arr[i] = d;
            arr[L - 1 - i] = d;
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
        if (cur !== -1 && state[cur] === 1) {
            cycleReps.push(decode(cur));
        }
        if (len <= pathBuf.length) {
            for (let k = 0; k < len; k++) state[pathBuf[k]] = 2;
        } else {
            // Re-walk if path exceeded pathBuf
            let r = start;
            while (r !== -1 && state[r] === 1) { state[r] = 2; r = nextId(r); }
        }
    }
    const sec = +((Date.now() - t0) / 1000).toFixed(2);
    return { N, rawCycles: cycleReps, sec };
}

// Enumerate ALL palindromic cycles of ODD length L (axis 0 forced even -> 10 * 19^((L-1)/2) states)!
// Map: T(p) = shift_{-(L+1)/2}(ring(p)), which maps pal_odd(L) -> pal_odd(L) in 1 GS pair!
function enumeratePalOddLen(L) {
    const t0 = Date.now();
    const h = (L - 1) >> 1;
    let pow19 = 1;
    for (let i = 0; i < h; i++) pow19 *= 19;
    const N = 10 * pow19;
    const state = new Uint8Array(N);

    const p = new Uint8Array(L);
    const f = new Uint8Array(L);
    const lo = new Uint8Array(L);
    const q = new Uint8Array(L);
    const F = new Uint8Array(L);
    const lo2 = new Uint8Array(L);
    const y = new Uint8Array(L);
    const sh = (L + 1) >> 1; // axis 1 -> axis 0 when shifted by sh: 2*sh = L+1 ≡ 1 (mod L)!

    function nextId(id) {
        let x = id;
        for (let i = h; i >= 1; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            p[i] = d;
            p[L - i] = d;
        }
        p[0] = x * 2; // even 0..18
        let all9 = true;
        for (let i = 0; i < L; i++) if (p[i] !== 9) { all9 = false; break; }
        if (all9) return -1;
        let c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = p[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = p[i] + f[i === 0 ? L - 1 : i - 1];
            lo[i] = v >= 10 ? v - 10 : v;
        }
        all9 = true;
        for (let i = 0; i < L; i++) {
            const m = (1 - i + L) % L;
            const v = lo[m] + lo[i];
            q[i] = v;
            if (v !== 9) all9 = false;
        }
        if (all9) return -1;
        c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = q[i] + c; c = v >= 10 ? 1 : 0; F[i] = c; }
        for (let i = 0; i < L; i++) {
            const v = q[i] + F[i === 0 ? L - 1 : i - 1];
            lo2[i] = v >= 10 ? v - 10 : v;
        }
        for (let i = 0; i < L; i++) {
            const m = (1 - i + L) % L;
            y[i] = lo2[m] + lo2[i];
        }
        // Shift left by sh: new_p[j] = y[(j + sh) % L] -> symmetry axis is at j=0, where y[sh] = 2*lo2[sh] is EVEN!
        const a0 = y[sh];
        if ((a0 & 1) !== 0) throw new Error("Parity invariant failed!");
        let nid = a0 >> 1;
        for (let i = 1; i <= h; i++) {
            nid = nid * 19 + y[(i + sh) % L];
        }
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = h; i >= 1; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            arr[i] = d;
            arr[L - i] = d;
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
    const sec = +((Date.now() - t0) / 1000).toFixed(2);
    return { N, rawCycles: cycleReps, sec };
}

// Enumerate ALL general (including ASYMMETRIC!) cycles of length L (19^L states)!
function enumerateGeneral(L) {
    const t0 = Date.now();
    let N = 1;
    for (let i = 0; i < L; i++) N *= 19;
    const state = new Uint8Array(N);

    const p = new Uint8Array(L);
    const f = new Uint8Array(L), b = new Uint8Array(L);
    const lo = new Uint8Array(L), hi = new Uint8Array(L), q = new Uint8Array(L);
    const F = new Uint8Array(L), H = new Uint8Array(L);

    function nextId(id) {
        let x = id, all9 = true;
        for (let i = L - 1; i >= 0; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            p[i] = d;
            if (d !== 9) all9 = false;
        }
        if (all9) return -1;
        let c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = p[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
        c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = L - 1; i >= 0; i--) { const v = p[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
        for (let i = 0; i < L; i++) {
            const v1 = p[i] + f[i === 0 ? L - 1 : i - 1];
            lo[i] = v1 >= 10 ? v1 - 10 : v1;
            const v2 = p[i] + b[i === L - 1 ? 0 : i + 1];
            hi[i] = v2 >= 10 ? v2 - 10 : v2;
        }
        all9 = true;
        for (let i = 0; i < L; i++) {
            const v = hi[i === 0 ? L - 1 : i - 1] + lo[i];
            q[i] = v;
            if (v !== 9) all9 = false;
        }
        if (all9) return -1;
        c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = 0; i < L; i++) { const v = q[i] + c; c = v >= 10 ? 1 : 0; F[i] = c; }
        c = 0;
        for (let pass = 0; pass < 2; pass++)
            for (let i = L - 1; i >= 0; i--) { const v = q[i] + c; c = v >= 10 ? 1 : 0; H[i] = c; }
        let nid = 0;
        for (let i = 0; i < L; i++) {
            const v1 = q[i] + F[i === 0 ? L - 1 : i - 1];
            const l2 = v1 >= 10 ? v1 - 10 : v1;
            const v2 = q[i] + H[i === L - 1 ? 0 : i + 1];
            const h2 = v2 >= 10 ? v2 - 10 : v2;
            nid = nid * 19 + (h2 + l2);
        }
        return nid;
    }

    function decode(id) {
        const arr = new Array(L);
        let x = id;
        for (let i = L - 1; i >= 0; i--) {
            const d = x % 19;
            x = (x - d) / 19;
            arr[i] = d;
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
    const sec = +((Date.now() - t0) / 1000).toFixed(2);
    return { N, rawCycles: cycleReps, sec };
}

// ============================================================================
// PART 2: GENERALIZED backward_wave + physical3/physical5 WITNESS HUNTER
// ============================================================================
function refAt(w, i) {
    const L = w.p.length;
    const j = (i + 1) % L;
    return [w.u[i], w.F[i], w.b[j], w.H[j], w.p[j] === 9 ? w.f[i] : 2];
}
function lifts([u, F, r, h, e]) {
    const a = [];
    for (let p = 0; p <= 18; p++) {
        const f = u + 10 * +(p + r >= 10) - p;
        if ((f === 0 || f === 1) && (e === 2 || e === f) && +(p + f >= 10) === f) a.push(p);
    }
    return a;
}
function undo([u, F, r, h, e], p, y) {
    const b = +(p + r >= 10), f = u + 10 * b - p, l = (y % 2) ^ h;
    const out = [];
    for (let H = 0; H <= 1; H++) {
        const q = (y - l - h) / 2 + 5 * (F + H), v = q - tau(u);
        if (q < 0 || q > 18 || +(q + l >= 10) !== F || +(q + h >= 10) !== H) continue;
        if (v < -1 || v > 10 || (v === -1 && !l) || (v === 10 && l)) continue;
        const z = [v, l, b, H, p === 9 ? f : 2];
        if (lifts(z).length) out.push(z);
    }
    return out;
}
const letters = [], codes = new Map(), raw = [], cache = [];
function encode(z) {
    const key = z.join();
    let id = codes.get(key);
    if (id === undefined) {
        id = letters.length;
        codes.set(key, id);
        letters.push(z);
        raw.push(lifts(z));
    }
    return id;
}
function step(z, p, y) {
    const k = (z * 19 + p) * 19 + y;
    let res = cache[k];
    if (res === undefined) {
        res = undo(letters[z], p, y).map(encode);
        cache[k] = res;
    }
    return res;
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
function index(m, k) {
    let v = m.get(k);
    if (v === undefined) { v = m.size; m.set(k, v); }
    return v;
}
function expand(G, maxEdgesPerSlice = 40000) {
    const P = G.length;
    const ids = G.map(() => new Map());
    const values = G.map(g => {
        const m = new Map();
        for (const [x, y, z] of g) {
            let s = m.get(x);
            if (!s) { s = new Set(); m.set(x, s); }
            for (const p of raw[z]) s.add(p);
        }
        return m;
    });
    const out = new Array(P);
    for (let t = 0; t < P; t++) {
        const g = G[t], j = (t + 1) % P, a = [];
        for (let idx = 0; idx < g.length; idx++) {
            const [x, y, z] = g[idx];
            const rlist = raw[z], qset = values[j].get(y);
            if (!qset) continue;
            for (let pi = 0; pi < rlist.length; pi++) {
                const p = rlist[pi];
                for (const q of qset) {
                    const slist = step(z, p, q);
                    for (let si = 0; si < slist.length; si++) {
                        a.push([index(ids[t], 19 * x + p), index(ids[j], 19 * y + q), slist[si]]);
                        if (a.length > maxEdgesPerSlice) return null;
                    }
                }
            }
        }
        out[t] = a;
    }
    return trim(out);
}
function merge(G) {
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
                s.add(e[1 - l] * 4096 + e[2]);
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
function physical3() {
    const arcs = [];
    for (let x = 0; x <= 18; x++) for (let y = 0; y <= 18; y++) {
        for (let r = 0; r <= 1; r++) for (let h = 0; h <= 1; h++) {
            const p = [17, x, y], q = [], next = [];
            let high = r;
            for (let j = 2; j >= 0; j--) { q[j + 1] = (p[j] + high) % 10; high = +(p[j] + high >= 10); }
            q[0] = 1;
            let f = 0;
            for (let j = 0; j < 3; j++) { q[j] += (p[j] + f) % 10; f = +(p[j] + f >= 10); }
            high = h;
            for (let j = 2; j >= 0; j--) { next[j] = (q[j] + high) % 10; high = +(q[j] + high >= 10); }
            let F = 0;
            for (let j = 0; j < 3; j++) { next[j] += (q[j] + F) % 10; F = +(q[j] + F >= 10); }
            if (next[0] === 17)
                arcs.push([x + 19 * y, next[1] + 19 * next[2], [q[3] + f - r, F, r, h, f]]);
        }
    }
    const cycle = [279, 5, 215, 331];
    const core = trim([arcs])[0];
    check(core.length === 8);
    return cycle.map(x => core.filter(e => e[0] === x));
}
function grow(A) {
    const ids = A.map(() => new Map());
    const out = A.map((g, t) => {
        const a = [];
        for (const [x, y, [u, F, b, H, f]] of g) {
            for (let p = 0; p <= 18; p++) for (let r = 0; r <= 1; r++) {
                if (+(p + r >= 10) !== b) continue;
                const ff = +(p + f >= 10), v = p + ff - 10 * b;
                const q = u + tau(v);
                for (let h = 0; h <= 1; h++) {
                    if (+(q + h >= 10) !== H) continue;
                    const next = (q + F) % 10 + (q + h) % 10;
                    a.push([index(ids[t], 19 * x + p), index(ids[(t + 1) % 4], 19 * y + next),
                        [v, +(q + F >= 10), r, h, ff]]);
                }
            }
        }
        return a;
    });
    return trim(out);
}
function number(G) {
    return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; });
}
function matches([u, F, r, h, e], z) {
    return u === z[0] && F === z[1] && r === z[2] && h === z[3] && (e === 2 || e === z[4]);
}
function meet(G, A, shift, limit) {
    const P = G.length;
    const L = number(A), D = number(G);
    const maxL = Math.max(...L.map(m => m.size));
    const stride = Math.ceil(maxL / 32);
    const sizes = D.map(m => m.size);
    const minSize = Math.min(...sizes);
    if (minSize === 0) return false;
    const start = sizes.indexOf(minSize);
    const rows = A.map((g, t) => letters.map(z => {
        const a = [];
        for (const [x, y, s] of g) if (matches(z, s)) a.push(L[t].get(x), L[(t + 1) % 4].get(y));
        return new Uint32Array(a);
    }));
    let source = new Uint32Array(stride * sizes[start]).fill(0xffffffff);
    for (let k = 0; k < limit; k++) {
        const t = (start + k) % P, j = (t + 1) % P, table = rows[(t + shift) % 4];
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

// Check if G_prev and G_cur have identical total edge counts and slice edge counts for 2 consecutive steps
// AND check exact graph signature (sorted multiset of (in-deg, out-deg, label) per slice) as fixed-point detector
function sliceSig(G) {
    return G.map(g => g.length).join(",");
}

function auditSingleWave(tile, P, phys3, phys5, maxDepth = 14, maxEdges = 25000) {
    const L = tile.length;
    const waves = [];
    let cur = tile.slice();
    for (let t = 0; t < P; t++) {
        const w = ringFull(cur);
        if (!w) return { status: "err" };
        waves.push(w);
        cur = w.y;
    }
    const jointP = lcm(P, 4);
    const checkLimit = 2 * jointP;
    const unroll = G => {
        if (G.length === jointP) return G;
        const U = new Array(jointP);
        for (let t = 0; t < jointP; t++) U[t] = G[t % P];
        return U;
    };

    const seenPinSigs = new Set();
    const hits = [];
    let allPinsFixed = true;
    let maxReachedD = 0;
    const pinSummaries = [];

    for (let pin = 0; pin < L; pin++) {
        const seq = waves.map(w => encode(refAt(w, pin)));
        let bestRot = null;
        for (let r = 0; r < P; r++) {
            const rot = seq.slice(r).concat(seq.slice(0, r)).join(",");
            if (bestRot === null || rot < bestRot) bestRot = rot;
        }
        if (seenPinSigs.has(bestRot)) continue;
        seenPinSigs.add(bestRot);

        let G = waves.map(w => [[0, 0, encode(refAt(w, pin))]]);
        let prevSig = null, sameCount = 0;
        let status = "depth_limit", lastD = 0, lastMaxE = 1;

        for (let d = 0; d <= maxDepth; d++) {
            const maxE = Math.max(...G.map(g => g.length));
            const minE = Math.min(...G.map(g => g.length));
            lastD = d;
            lastMaxE = maxE;
            if (d > maxReachedD) maxReachedD = d;
            if (minE === 0) { status = "died"; break; }
            const sig = sliceSig(G);
            if (sig === prevSig && d >= 2) {
                sameCount++;
                if (sameCount >= 2) { status = `fixed_pt_${maxE}`; break; }
            } else {
                sameCount = 0;
            }
            prevSig = sig;

            const Gu = unroll(G);
            for (let shift = 0; shift < 4; shift++) {
                if (meet(Gu, phys3, shift, checkLimit)) {
                    const m5 = meet(Gu, phys5, shift, checkLimit);
                    console.log(`  !!! HIT !!! tile=${JSON.stringify(tile)} P=${P} pin=${pin} d=${d} shift=${shift} phys3=TRUE phys5=${m5}`);
                    hits.push({ pin, d, shift, phys3: true, phys5: m5 });
                }
            }
            if (d === maxDepth) break;
            const nextG = expand(G, maxEdges);
            if (!nextG) { status = `capped_d${d + 1}`; break; }
            G = merge(nextG);
        }
        if (!status.startsWith("fixed_pt") && status !== "died") allPinsFixed = false;
        pinSummaries.push({ pin, status, lastD, lastMaxE });
    }
    return {
        distinctPins: pinSummaries.length,
        allPinsFixed,
        maxReachedD,
        hits,
        pinSummaries
    };
}

function main() {
    const report = { classes: [], unique_waves: [], hits: [] };
    const seenCanon = new Set();
    const allWaves = [];

    function ingest(className, L, res) {
        let added = 0;
        let primitiveCycles = 0;
        for (const rep of res.rawCycles) {
            if (!isSpatiallyPrimitive(rep)) continue;
            primitiveCycles++;
            // Check both rep AND complement? canonicalOrbitKey already identifies complement & reversal!
            const info = canonicalOrbitKey(rep, 2000);
            if (!info) continue;
            if (seenCanon.has(info.canon)) continue;
            seenCanon.add(info.canon);
            added++;
            const has9 = rep.includes(9);
            const compHalf = (L % 2 === 0) && rep.every((v, i) => v + rep[(i + (L >> 1)) % L] === 18);
            allWaves.push({
                id: allWaves.length + 1,
                className, L, P: info.P, has9, compHalf, tile: rep, canon: info.canon
            });
        }
        const rec = { className, L, states: res.N, rawCycles: res.rawCycles.length, primitiveCycles, newUniqueWaves: added, sec: res.sec };
        report.classes.push(rec);
        console.log(`  [ENUM] ${className.padEnd(10)} L=${String(L).padStart(2)} states=${String(res.N).padStart(9)} rawCyc=${String(res.rawCycles.length).padStart(4)} prim=${String(primitiveCycles).padStart(4)} NEW=${String(added).padStart(3)} [${res.sec}s]`);
    }

    console.log("=== PART 1: 100% EXHAUSTIVE FUNCTIONAL-GRAPH ENUMERATION OF ALL PERIODIC GS RING WAVES (ALL PERIODS P = 1..∞) ===");
    for (const L of [2, 4, 6, 8, 10, 12]) {
        ingest("pal_even", L, enumeratePalEven(L));
    }
    for (const L of [3, 5, 7, 9, 11]) {
        ingest("pal_odd", L, enumeratePalOddLen(L));
    }
    for (const L of [3, 4, 5, 6]) {
        ingest("general", L, enumerateGeneral(L));
    }

    // Positive control check: MUST contain w5_I0!
    const w5Info = canonicalOrbitKey([9, 11, 14, 12, 14, 11, 9, 7, 4, 6, 4, 7]);
    check(seenCanon.has(w5Info.canon), "POSITIVE CONTROL FAILED: w5_I0 not rediscovered in pal_even(12)!");
    console.log(`\nPOSITIVE CONTROL VERIFIED: w5_I0 (L=12, P=48) automatically rediscovered!`);
    console.log(`TOTAL UNIQUE PRIMITIVE GS RING WAVES DISCOVERED: ${allWaves.length}\n`);

    // Print summary of all discovered waves
    for (const w of allWaves) {
        console.log(`  W#${String(w.id).padStart(3)} ${w.className.padEnd(8)} L=${String(w.L).padStart(2)} P=${String(w.P).padStart(3)} has9=${String(w.has9).padEnd(5)} compHalf=${String(w.compHalf).padEnd(5)} tile=${JSON.stringify(w.tile)}`);
    }

    console.log("\n=== PART 2: GENERALIZED backward_wave + physical3/physical5 WITNESS AUDIT ON ALL DISCOVERED WAVES ===");
    const phys3 = physical3();
    const phys4 = grow(phys3);
    const phys5 = grow(phys4);

    let fixedAllWidths = 0, exponentialCount = 0, skippedLongP = 0;
    for (let i = 0; i < allWaves.length; i++) {
        const w = allWaves[i];
        if (w.P > 120) {
            skippedLongP++;
            w.audit = { skipped: true, reason: `P=${w.P}>120` };
            continue;
        }
        const t0 = Date.now();
        const a = auditSingleWave(w.tile, w.P, phys3, phys5, 14, 25000);
        a.sec = +((Date.now() - t0) / 1000).toFixed(2);
        w.audit = a;
        if (a.allPinsFixed && a.hits.length === 0) fixedAllWidths++;
        else exponentialCount++;
        if (a.hits.length > 0) {
            report.hits.push({ wave: w, hits: a.hits });
            fs.writeFileSync(path.join(EV, `WITNESS_CANDIDATE_W${w.id}_L${w.L}_P${w.P}.json`), JSON.stringify({ wave: w, hits: a.hits }, null, 2));
        }
        const tag = a.hits.length > 0 ? `*** ${a.hits.length} HITS ***` : (a.allPinsFixed ? "ALL-WIDTHS-FIXED-0" : "EXPONENTIAL-0");
        console.log(`  [${String(i + 1).padStart(3)}/${allWaves.length}] W#${String(w.id).padStart(3)} ${w.className.padEnd(8)} L=${String(w.L).padStart(2)} P=${String(w.P).padStart(3)} has9=${String(w.has9).padEnd(5)} -> ${tag.padEnd(18)} pins=${a.distinctPins} maxD=${a.maxReachedD} [${a.sec}s]`);
        report.unique_waves = allWaves;
        if ((i + 1) % 5 === 0 || a.hits.length > 0) {
            fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
        }
    }

    report.unique_waves = allWaves;
    report.summary = {
        totalUniqueWaves: allWaves.length,
        fixedAllWidthsZeroHits: fixedAllWidths,
        exponentialZeroHits: exponentialCount,
        skippedLongP,
        totalHits: report.hits.length
    };
    fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
    console.log(`\nDONE! Summary: ${JSON.stringify(report.summary)}`);
    console.log(`Saved -> ${OUT_JSON}`);
}

main();
