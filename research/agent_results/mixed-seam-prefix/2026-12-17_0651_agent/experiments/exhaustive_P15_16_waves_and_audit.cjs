"use strict";

// 20% Compute Allocation — Deep K = 2..12 Exterior Survival & 100% Exhaustive Periodic Ring Census
// (ZERO skipped waves!) for ALL FIVE brand-new P = 15..16 base-10 growth schedules:
//   1. GSGSGSGSGSGSGSS  (P=15, #G=7/15, odd  #G)
//   2. GGGSSSGGSSSGSSSS (P=16, #G=6/16, EVEN #G)
//   3. GGGSSSGSSGGGSSSS (P=16, #G=7/16, odd  #G)
//   4. GSGSGSGSGSGSSGSS (P=16, #G=7/16, odd  #G)
//   5. GSGSSSGSSSGSSGSS (P=16, #G=5/16, odd  #G; minN=1 at K=8 -> test K=9..12 extinction!)

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "exhaustive_P15_16_waves_and_audit.json");
const COV_JSONL = path.join(EV, "coverage.jsonl");

function check(x, msg = "failed verification") { if (!x) throw new Error(msg); }

function encLabel(isG, h, f, b) { return isG ? (4 + (h << 2) + (f << 1) + b) : ((f << 1) + b); }
function decLabel(z) {
    if (z < 4) return { isG: false, h: 0, f: (z >> 1) & 1, b: z & 1 };
    const t = z - 4;
    return { isG: true, h: t >> 2, f: (t >> 1) & 1, b: t & 1 };
}

const RAW_LIFTS = new Array(44);
const UNDO_TAB = new Array(44);
for (let z = 0; z < 44; z++) {
    const { isG, h, f, b } = decLabel(z);
    const lft = [];
    for (let x = 0; x <= 18; x++) {
        if (isG && (x + b) % 10 !== h) continue;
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
                    if (f_in === 0 || f_in === 1) out.push(encLabel(false, 0, f_in, b_out));
                }
            } else if (hi === h) {
                for (let f_in = 0; f_in <= 1; f_in++) {
                    if ((x + f_in >= 10 ? 1 : 0) !== f) continue;
                    const lo = (x + f_in) % 10;
                    const h_in = y - lo;
                    if (h_in >= 0 && h_in <= 9) out.push(encLabel(true, h_in, f_in, b_out));
                }
            }
            uxy[x * 19 + y] = out;
        }
    }
    UNDO_TAB[z] = uxy;
}

function index(m, k) { let v = m.get(k); if (v === undefined) { v = m.size; m.set(k, v); } return v; }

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

function expandStep(G, maxEdgesPerSlice = 12000, maxTotEdges = 400000) {
    const T = G.length;
    const ids = G.map(() => new Map());
    const values = G.map(g => {
        const m = new Map();
        for (const [x, y, z] of g) {
            let s = m.get(x); if (!s) { s = new Set(); m.set(x, s); }
            for (const p of RAW_LIFTS[z]) s.add(p);
        }
        return m;
    });
    const out = new Array(T);
    let tot = 0;
    for (let t = 0; t < T; t++) {
        const g = G[t], j = (t + 1) % T, a = [];
        for (let idx = 0; idx < g.length; idx++) {
            const [u, v, z] = g[idx];
            const rlist = RAW_LIFTS[z], qset = values[j].get(v);
            if (!qset) continue;
            const utab = UNDO_TAB[z];
            for (let pi = 0; pi < rlist.length; pi++) {
                const p = rlist[pi], base = p * 19;
                for (const q of qset) {
                    const slist = utab[base + q];
                    for (let si = 0; si < slist.length; si++) {
                        a.push([index(ids[t], 19 * u + p), index(ids[j], 19 * v + q), slist[si]]);
                        if (a.length > maxEdgesPerSlice || ++tot > maxTotEdges) return null;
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
        const l = d % 2; let changed = false;
        for (let j = 0; j < n; j++) {
            const t = l ? j : n - 1 - j, other = (t + 2 * l - 1 + n) % n;
            const groups = new Map(), ids = new Map(), rep = new Map();
            for (const e of G[t]) {
                const x = e[l]; let s = groups.get(x); if (!s) { s = new Set(); groups.set(x, s); }
                s.add(e[1 - l] * 64 + e[2]);
            }
            for (const [x, a] of groups) {
                const k = Array.from(a).sort((u, v) => u - v).join(",");
                let r = ids.get(k); if (r === undefined) { r = x; ids.set(k, x); }
                rep.set(x, r);
            }
            if (ids.size === groups.size) continue;
            changed = true;
            G[t] = G[t].filter(e => rep.get(e[l]) === e[l]);
            const have = new Set();
            G[other] = G[other].filter(e => {
                e[1 - l] = rep.get(e[1 - l]);
                const k = `${e[0]},${e[1]},${e[2]}`;
                if (have.has(k)) return false; have.add(k); return true;
            });
        }
        if (!changed && d > 0) break;
    }
    return G;
}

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
            if (isG) { if (b_out === 1 && 1 + lo === y) a.push([0, 0, encLabel(true, hi, f_out, b_in)]); }
            else { if (b_out === 0 && hi + lo === y) a.push([0, 0, encLabel(false, 0, f_out, b_in)]); }
        }
        A[t] = a;
    }
    return trim(A);
}

function growPhys(A, sched, maxEdges = 120000) {
    const P = sched.length;
    const ids = A.map(() => new Map());
    const out = A.map((g, t) => {
        const isG = sched[t] === "G", nt = (t + 1) % P, a = [];
        for (const [u, v, zL] of g) {
            const dl = decLabel(zL);
            for (let x = 0; x <= 18; x++) {
                const lo = (x + dl.f) % 10, f_out = x + dl.f >= 10 ? 1 : 0;
                for (let b_in = 0; b_in <= 1; b_in++) {
                    const b_out = x + b_in >= 10 ? 1 : 0;
                    if (b_out !== dl.b) continue;
                    const hi = (x + b_in) % 10;
                    const y = (isG ? dl.h : hi) + lo;
                    a.push([index(ids[t], 19 * u + x), index(ids[nt], 19 * v + y), encLabel(isG, isG ? hi : 0, f_out, b_in)]);
                    if (a.length > maxEdges) return null;
                }
            }
        }
        return a;
    });
    if (out.some(x => x === null)) return null;
    return trim(out);
}

function numberVerts(G) { return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; }); }

function prepPhys(A) {
    const P_S = A.length, L = numberVerts(A), sizesA = L.map(m => m.size);
    const maxL = Math.max(...sizesA), stride = Math.ceil(maxL / 32);
    const rows = A.map((g, t) => {
        const byZ = Array.from({ length: 44 }, () => []);
        const nt = (t + 1) % P_S;
        for (const [x, y, z] of g) byZ[z].push(L[t].get(x), L[nt].get(y));
        return byZ.map(a => new Uint32Array(a));
    });
    return { P_S, L, sizesA, maxL, stride, rows };
}

function meetStepPrepped(G, Pinfo, limit) {
    const T = G.length, { P_S, maxL, stride, rows } = Pinfo;
    check(T % P_S === 0, "Schedule length must divide G length");
    if (maxL === 0) return false;
    const D = numberVerts(G), sizes = D.map(m => m.size), minSize = Math.min(...sizes);
    if (minSize === 0) return false;
    const start = sizes.indexOf(minSize);
    let source = new Uint32Array(stride * sizes[start]).fill(0xffffffff);
    for (let k = 0; k < limit; k++) {
        const t = (start + k) % T, j = (t + 1) % T, table = rows[t % P_S];
        const dest = new Uint32Array(stride * sizes[j]);
        let count = 0;
        for (const [x, y, z] of G[t]) {
            const a = stride * D[t].get(x), b = stride * D[j].get(y), v = table[z];
            for (let i = 0; i < v.length; i += 2) {
                const p = v[i], q = v[i + 1];
                if (!(source[a + (p >>> 5)] & (1 << (p & 31)))) continue;
                const pos = b + (q >>> 5), bit = 1 << (q & 31);
                if (dest[pos] & bit) continue;
                dest[pos] |= bit; count++;
            }
        }
        if (!count) return false;
        source = dest;
    }
    return true;
}

function hasExactProductCyclePrepped(G, Pinfo) {
    const T = G.length, { P_S, sizesA, rows } = Pinfo;
    check(T % P_S === 0, "Schedule length must divide G length");
    const D = numberVerts(G), sizesG = D.map(m => m.size);
    if (Math.min(...sizesA) === 0 || Math.min(...sizesG) === 0) return false;
    let prod = new Array(T);
    for (let t = 0; t < T; t++) {
        const nt = (t + 1) % T, nA = sizesA[t % P_S], nAN = sizesA[nt % P_S], aTab = rows[t % P_S];
        const edges = [];
        for (const [u, v, z] of G[t]) {
            const gu = D[t].get(u), gv = D[nt].get(v), alist = aTab[z];
            for (let i = 0; i < alist.length; i += 2) edges.push([gu * nA + alist[i], gv * nAN + alist[i + 1], z]);
        }
        prod[t] = edges;
    }
    prod = trim(prod);
    return Math.min(...prod.map(g => g.length)) > 0;
}

function oneStepRing(p, isG) {
    const L = p.length;
    if (p.every(x => x === 9)) return null;
    const f = new Uint8Array(L), b = new Uint8Array(L);
    let c = 0;
    for (let pass = 0; pass < 2; pass++) for (let i = 0; i < L; i++) { const v = p[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
    c = 0;
    for (let pass = 0; pass < 2; pass++) for (let i = L - 1; i >= 0; i--) { const v = p[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
    const lo = new Uint8Array(L), hi = new Uint8Array(L), nxt = new Array(L);
    for (let i = 0; i < L; i++) { lo[i] = (p[i] + f[i === 0 ? L - 1 : i - 1]) % 10; hi[i] = (p[i] + b[i === L - 1 ? 0 : i + 1]) % 10; }
    for (let i = 0; i < L; i++) nxt[i] = (isG ? hi[i === 0 ? L - 1 : i - 1] : hi[i]) + lo[i];
    return { p, isG, f, b, lo, hi, nxt };
}

function blockStepRing(p, sched) {
    let cur = p;
    for (let t = 0; t < sched.length; t++) { const st = oneStepRing(cur, sched[t] === "G"); if (!st) return null; cur = st.nxt; }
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
    const L = tile.length, target = tile.join(",");
    let cur = tile.slice(); const orb = [cur]; let P_blocks = null;
    for (let b = 1; b <= maxBlocks; b++) {
        cur = blockStepRing(cur, sched); if (!cur) return null;
        if (cur.join(",") === target) { P_blocks = b; break; }
        orb.push(cur);
    }
    if (P_blocks === null) return null;
    let best = null;
    for (let bi = 0; bi < orb.length; bi++) {
        const r = orb[bi];
        for (let k = 0; k < L; k++) {
            let s = ""; for (let j = 0; j < L; j++) { if (j) s += ","; s += r[(k + j) % L]; }
            if (best === null || s < best) best = s;
        }
    }
    return { P_blocks, P_steps: P_blocks * sched.length, canon: best };
}

function symOneStep(inp, A, isG, outp, L, f, lo) {
    let all9 = true; for (let i = 0; i < L; i++) if (inp[i] !== 9) { all9 = false; break; }
    if (all9) return -1;
    let c = 0;
    for (let pass = 0; pass < 2; pass++) for (let i = 0; i < L; i++) { const v = inp[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
    for (let i = 0; i < L; i++) { const v = inp[i] + f[i === 0 ? L - 1 : i - 1]; lo[i] = v >= 10 ? v - 10 : v; }
    const A1 = isG ? ((A + 1) % L) : A;
    for (let i = 0; i < L; i++) outp[i] = lo[(A1 - i + L) % L] + lo[i];
    return A1;
}

function runFunctionalGraph(N, nextId, decode) {
    const state = new Uint8Array(N), cycleReps = [], pathBuf = new Int32Array(4096);
    for (let start = 0; start < N; start++) {
        if (state[start] !== 0) continue;
        let cur = start, len = 0;
        while (cur !== -1 && state[cur] === 0) { state[cur] = 1; if (len < pathBuf.length) pathBuf[len] = cur; len++; cur = nextId(cur); }
        if (cur !== -1 && state[cur] === 1) cycleReps.push(decode(cur));
        if (len <= pathBuf.length) { for (let k = 0; k < len; k++) state[pathBuf[k]] = 2; }
        else { let r = start; while (r !== -1 && state[r] === 1) { state[r] = 2; r = nextId(r); } }
    }
    return cycleReps;
}

function enumeratePalEvenBetween(L, sched) {
    const t0 = Date.now(), h = L >> 1; let N = 1; for (let i = 0; i < h; i++) N *= 19;
    const P = sched.length, isGArr = Array.from(sched, ch => ch === "G"), numG = isGArr.filter(Boolean).length;
    const reps = (numG % 2 === 1) ? 2 : 1, sh = ((numG * reps) >> 1) % L;
    const bufA = new Uint8Array(L), bufB = new Uint8Array(L), f = new Uint8Array(L), lo = new Uint8Array(L);
    function nextId(id) {
        let x = id; for (let i = h - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; bufA[i] = d; bufA[L - 1 - i] = d; }
        let A = L - 1, cur = bufA, nxt = bufB;
        for (let rep = 0; rep < reps; rep++) for (let t = 0; t < P; t++) { A = symOneStep(cur, A, isGArr[t], nxt, L, f, lo); if (A === -1) return -1; const tmp = cur; cur = nxt; nxt = tmp; }
        let nid = 0; for (let i = 0; i < h; i++) nid = nid * 19 + cur[(i + sh) % L]; return nid;
    }
    function decode(id) { const arr = new Array(L); let x = id; for (let i = h - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; arr[i] = d; arr[L - 1 - i] = d; } return arr; }
    return { N, rawCycles: runFunctionalGraph(N, nextId, decode), sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

function enumeratePalEvenOnAxis(L, sched) {
    const t0 = Date.now(), h = L >> 1; let pow19 = 1; for (let i = 1; i < h; i++) pow19 *= 19; const N = 100 * pow19;
    const P = sched.length, isGArr = Array.from(sched, ch => ch === "G"), numG = isGArr.filter(Boolean).length;
    check(numG % 2 === 0 && sched[P - 1] === "S", "On-axis even-L requires even #G and trailing S");
    const sh = (numG >> 1) % L;
    const bufA = new Uint8Array(L), bufB = new Uint8Array(L), f = new Uint8Array(L), lo = new Uint8Array(L);
    function nextId(id) {
        let x = id; for (let i = h - 1; i >= 1; i--) { const d = x % 19; x = (x - d) / 19; bufA[i] = d; bufA[L - i] = d; }
        bufA[h] = (x % 10) * 2; x = (x - (x % 10)) / 10; bufA[0] = x * 2;
        let A = 0, cur = bufA, nxt = bufB;
        for (let t = 0; t < P; t++) { A = symOneStep(cur, A, isGArr[t], nxt, L, f, lo); if (A === -1) return -1; const tmp = cur; cur = nxt; nxt = tmp; }
        const na0 = cur[sh], nah = cur[(h + sh) % L];
        if ((na0 & 1) !== 0 || (nah & 1) !== 0) throw new Error("Even-L on-axis parity invariant failed!");
        let nid = (na0 >> 1) * 10 + (nah >> 1); for (let i = 1; i < h; i++) nid = nid * 19 + cur[(i + sh) % L]; return nid;
    }
    function decode(id) { const arr = new Array(L); let x = id; for (let i = h - 1; i >= 1; i--) { const d = x % 19; x = (x - d) / 19; arr[i] = d; arr[L - i] = d; } arr[h] = (x % 10) * 2; x = (x - (x % 10)) / 10; arr[0] = x * 2; return arr; }
    return { N, rawCycles: runFunctionalGraph(N, nextId, decode), sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

function enumeratePalOddSched(L, sched) {
    const t0 = Date.now(), h = (L - 1) >> 1; let pow19 = 1; for (let i = 0; i < h; i++) pow19 *= 19; const N = 10 * pow19;
    const P = sched.length, isGArr = Array.from(sched, ch => ch === "G"), numG = isGArr.filter(Boolean).length;
    check(sched[P - 1] === "S", "Schedule must end with S");
    const sh = (numG % 2 === 0) ? ((numG >> 1) % L) : (((numG * (L + 1)) >> 1) % L);
    const bufA = new Uint8Array(L), bufB = new Uint8Array(L), f = new Uint8Array(L), lo = new Uint8Array(L);
    function nextId(id) {
        let x = id; for (let i = h; i >= 1; i--) { const d = x % 19; x = (x - d) / 19; bufA[i] = d; bufA[L - i] = d; }
        bufA[0] = x * 2; let A = 0, cur = bufA, nxt = bufB;
        for (let t = 0; t < P; t++) { A = symOneStep(cur, A, isGArr[t], nxt, L, f, lo); if (A === -1) return -1; const tmp = cur; cur = nxt; nxt = tmp; }
        const a0 = cur[sh]; if ((a0 & 1) !== 0) throw new Error("Odd-L parity failed!");
        let nid = a0 >> 1; for (let i = 1; i <= h; i++) nid = nid * 19 + cur[(i + sh) % L]; return nid;
    }
    function decode(id) { const arr = new Array(L); let x = id; for (let i = h; i >= 1; i--) { const d = x % 19; x = (x - d) / 19; arr[i] = d; arr[L - i] = d; } arr[0] = x * 2; return arr; }
    return { N, rawCycles: runFunctionalGraph(N, nextId, decode), sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

function enumerateGeneralSched(L, sched) {
    const t0 = Date.now(); let N = 1; for (let i = 0; i < L; i++) N *= 19;
    const P = sched.length, isGArr = Array.from(sched, ch => ch === "G");
    const bufA = new Uint8Array(L), bufB = new Uint8Array(L), f = new Uint8Array(L), b = new Uint8Array(L), lo = new Uint8Array(L), hi = new Uint8Array(L);
    function nextId(id) {
        let x = id; for (let i = L - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; bufA[i] = d; }
        let cur = bufA, nxt = bufB;
        for (let t = 0; t < P; t++) {
            let all9 = true; for (let i = 0; i < L; i++) if (cur[i] !== 9) { all9 = false; break; }
            if (all9) return -1;
            let c = 0; for (let pass = 0; pass < 2; pass++) for (let i = 0; i < L; i++) { const v = cur[i] + c; c = v >= 10 ? 1 : 0; f[i] = c; }
            c = 0; for (let pass = 0; pass < 2; pass++) for (let i = L - 1; i >= 0; i--) { const v = cur[i] + c; c = v >= 10 ? 1 : 0; b[i] = c; }
            for (let i = 0; i < L; i++) { const v1 = cur[i] + f[i === 0 ? L - 1 : i - 1]; lo[i] = v1 >= 10 ? v1 - 10 : v1; const v2 = cur[i] + b[i === L - 1 ? 0 : i + 1]; hi[i] = v2 >= 10 ? v2 - 10 : v2; }
            const isG = isGArr[t]; for (let i = 0; i < L; i++) nxt[i] = (isG ? hi[i === 0 ? L - 1 : i - 1] : hi[i]) + lo[i];
            const tmp = cur; cur = nxt; nxt = tmp;
        }
        let nid = 0; for (let i = 0; i < L; i++) nid = nid * 19 + cur[i]; return nid;
    }
    function decode(id) { const arr = new Array(L); let x = id; for (let i = L - 1; i >= 0; i--) { const d = x % 19; x = (x - d) / 19; arr[i] = d; } return arr; }
    return { N, rawCycles: runFunctionalGraph(N, nextId, decode), sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

function auditWaveSched(tile, P_blocks, sched, physPrepped, maxDepth = 9, maxEdgesPerSlice = 12000, maxTotEdges = 400000) {
    const L = tile.length, P_S = sched.length, T = P_blocks * P_S;
    const steps = []; let cur = tile.slice();
    for (let t = 0; t < T; t++) { const st = oneStepRing(cur, sched[t % P_S] === "G"); if (!st) return { status: "err", hits: [] }; steps.push(st); cur = st.nxt; }
    check(cur.join(",") === tile.join(","), "Orbit did not close!");
    const seenPinSigs = new Set(), hits = []; let maxReachedD = 0;
    for (let pin = 0; pin < L; pin++) {
        const jNext = (pin + 1) % L;
        const seq = steps.map(st => encLabel(st.isG, st.isG ? st.hi[pin] : 0, st.f[pin], st.b[jNext]));
        let bestRot = seq.join(",");
        if (P_blocks <= 120) {
            for (let r = 1; r < P_blocks; r++) {
                const off = r * P_S; const rot = seq.slice(off).concat(seq.slice(0, off)).join(",");
                if (rot < bestRot) bestRot = rot;
            }
        }
        if (seenPinSigs.has(bestRot)) continue;
        seenPinSigs.add(bestRot);
        let G = seq.map(z => [[0, 0, z]]);
        let prevSig = null, sameCount = 0;
        for (let d = 0; d <= maxDepth; d++) {
            const lens = G.map(g => g.length), minE = Math.min(...lens);
            if (d > maxReachedD) maxReachedD = d;
            if (minE === 0) break;
            const sig = lens.join(",");
            if (sig === prevSig && d >= 2) { if (++sameCount >= 2) break; } else sameCount = 0;
            prevSig = sig;
            const lim = Math.min(2 * T, T + 20 * P_S);
            if (meetStepPrepped(G, physPrepped[0].Pinfo, lim)) {
                let deepestIdx = 0;
                for (let pi = 1; pi < physPrepped.length; pi++) {
                    if (meetStepPrepped(G, physPrepped[pi].Pinfo, lim)) deepestIdx = pi; else break;
                }
                const lastP = physPrepped[physPrepped.length - 1];
                if (deepestIdx === physPrepped.length - 1) {
                    const exactCycle = hasExactProductCyclePrepped(G, lastP.Pinfo);
                    console.log(`  *** CANDIDATE sched=${sched} tile=${JSON.stringify(tile)} T=${T} pin=${pin} d=${d} physK=${lastP.K} exactCycle=${exactCycle} ***`);
                    if (exactCycle) hits.push({ pin, d, deepestK: lastP.K, totalPrefix: d + lastP.K, exactCycle: true });
                }
            }
            if (d === maxDepth) break;
            const nextG = expandStep(G, maxEdgesPerSlice, maxTotEdges);
            if (!nextG) break;
            G = mergeStep(nextG);
        }
    }
    return { distinctPins: seenPinSigs.size, maxReachedD, hits };
}

function main() {
    const tAll = Date.now();
    const SCHEDULES = [
        { sched: "GSGSSSGSSSGSSGSS", outer: [14,5,10,1,2,5,10,1,3,6,12,3,6,12,3,7] },
        { sched: "GSGSGSGSGSGSGSS",  outer: [17,8,17,8,17,8,17,8,16,7,15,6,13,4,8] },
        { sched: "GGGSSSGGSSSGSSSS", outer: [18,9,10,1,2,4,9,10,1,2,5,10,1,2,4,9] },
        { sched: "GGGSSSGSSGGGSSSS", outer: [18,9,10,1,3,6,13,4,9,18,9,10,1,2,4,9] },
        { sched: "GSGSGSGSGSGSSGSS", outer: [17,8,17,8,17,8,16,7,15,6,12,3,6,13,4,8] },
    ];
    const report = { schedules: [], all_hits: [] };
    for (const cfg of SCHEDULES) {
        const numG = Array.from(cfg.sched).filter(c => c === "G").length;
        console.log(`\n=== ${cfg.sched} (P=${cfg.sched.length}, #G=${numG}, ${numG % 2 === 0 ? "EVEN" : "ODD"}) ===`);
        let A = buildPhys1(cfg.sched, cfg.outer);
        const physPrepped = [], physGrowth = [];
        let diedAtK = null;
        for (let K = 2; K <= 12; K++) {
            const nxt = growPhys(A, cfg.sched, 120000);
            if (!nxt) { physGrowth.push({ K, status: "capped" }); console.log(`  phys${K}: capped`); break; }
            A = nxt;
            const lens = A.map(g => g.length), minE = Math.min(...lens), maxE = Math.max(...lens);
            physGrowth.push({ K, minE, maxE });
            console.log(`  phys${K}: minE=${minE} maxE=${maxE}`);
            if (minE === 0) { diedAtK = K; console.log(`  >>> EXTERIOR DIED AT K=${K}! ${cfg.sched} IMPOSSIBLE ACROSS ALL INTERIORS & WIDTHS! <<<`); break; }
            if (K >= 4 && K <= 8) physPrepped.push({ K, Pinfo: prepPhys(A) });
        }
        if (diedAtK !== null) {
            report.schedules.push({ sched: cfg.sched, outer: cfg.outer, numG, diedAtK, physGrowth, totalWaves: 0, audited: 0, hitsCount: 0 });
            fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
            continue;
        }
        const seenCanon = new Set(), waves = [], enumStats = [];
        function ingest(className, L, res) {
            let added = 0;
            for (const rep of res.rawCycles) {
                if (!isSpatiallyPrimitive(rep)) continue;
                const info = canonicalBlockOrbit(rep, cfg.sched, 1500);
                if (!info || seenCanon.has(info.canon)) continue;
                seenCanon.add(info.canon); added++;
                waves.push({ id: waves.length + 1, sched: cfg.sched, className, L, P_blocks: info.P_blocks, P_steps: info.P_steps, tile: rep });
            }
            enumStats.push({ className, L, states: res.N, rawCycles: res.rawCycles.length, newUnique: added, sec: res.sec });
            console.log(`  [ENUM ${cfg.sched}] ${className.padEnd(13)} L=${String(L).padStart(2)} raw=${String(res.rawCycles.length).padStart(4)} NEW=${String(added).padStart(3)} [${res.sec}s]`);
        }
        for (const L of [2, 4, 6, 8, 10]) ingest("pal_even_betw", L, enumeratePalEvenBetween(L, cfg.sched));
        if (numG % 2 === 0) for (const L of [2, 4, 6, 8, 10]) ingest("pal_even_onax", L, enumeratePalEvenOnAxis(L, cfg.sched));
        for (const L of [3, 5, 7, 9]) ingest("pal_odd", L, enumeratePalOddSched(L, cfg.sched));
        for (const L of [2, 3, 4, 5]) ingest("general", L, enumerateGeneralSched(L, cfg.sched));
        console.log(`  TOTAL UNIQUE PRIMITIVE ${cfg.sched} WAVES: ${waves.length}`);

        const schedHits = [];
        for (let i = 0; i < waves.length; i++) {
            const w = waves[i], t0 = Date.now();
            const a = auditWaveSched(w.tile, w.P_blocks, cfg.sched, physPrepped, 8, 12000, 400000);
            a.sec = +((Date.now() - t0) / 1000).toFixed(2);
            w.audit = a;
            if (a.hits.length > 0) {
                schedHits.push({ wave: w, hits: a.hits });
                report.all_hits.push({ sched: cfg.sched, wave: w, hits: a.hits });
                fs.writeFileSync(path.join(EV, `JACKPOT_P15_16_${cfg.sched}_W${w.id}.json`), JSON.stringify({ wave: w, hits: a.hits }, null, 2));
            }
            if (a.hits.length > 0 || i < 5 || (i + 1) % 25 === 0 || i === waves.length - 1) {
                console.log(`    [${String(i + 1).padStart(3)}/${waves.length}] ${cfg.sched} W#${w.id} L=${w.L} T=${w.P_steps} -> hits=${a.hits.length} d<=${a.maxReachedD} [${a.sec}s]`);
            }
        }
        report.schedules.push({ sched: cfg.sched, outer: cfg.outer, numG, diedAtK: null, physGrowth, enumStats, totalWaves: waves.length, audited: waves.length, hitsCount: schedHits.length, waves });
        report.elapsedSec = +((Date.now() - tAll) / 1000).toFixed(2);
        fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
        console.log(`  >>> DONE ${cfg.sched}: totalWaves=${waves.length}, audited=${waves.length}/${waves.length}, hits=${schedHits.length}`);
    }
    report.elapsedSec = +((Date.now() - tAll) / 1000).toFixed(2);
    fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
    console.log(`\nALL 5 P=15..16 SCHEDULES COMPLETE in ${report.elapsedSec}s! total_exact_hits=${report.all_hits.length}`);
    fs.appendFileSync(COV_JSONL, JSON.stringify({
        batch_id: "exhaustive_P15_16_waves_and_audit",
        family: "base10_P15_16_ring_waves",
        schedules: report.schedules.map(s => ({ sched: s.sched, numG: s.numG, diedAtK: s.diedAtK, totalWaves: s.totalWaves, audited: s.audited, hitsCount: s.hitsCount })),
        total_exact_hits: report.all_hits.length,
        elapsed_sec: report.elapsedSec,
    }) + "\n");
}

main();
