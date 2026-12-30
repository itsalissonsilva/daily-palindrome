"use strict";

// 20% Compute Allocation — Rigorous Certification & Completion Suite:
//   Part 1: Explicit-bijection graph isomorphism proof (G_{d1} ≅ G_{d2}) certifying
//           ALL-WIDTHS (n = 1..∞) non-existence of physical bridges for EVERY fixed-point GS wave
//           (all 3 pairs=2 longer w=10..12 GS waves + all fixed-point waves from exhaustive GS census)!
//   Part 2: Deeper physical6() audit (maxEdges = 260k) of the 4 exponential pairs=4 longer GS waves
//           (w8_L18, w11_L24 P=48, w12_L26 P=104, w12_L26 P=52)!
//   Part 3: Complete the 283-wave GS census to 100% (283/283!) by auditing ALL 48 skipped long-period
//           (P > 120) GS waves at d = 0..8 against physical3() / physical5() / physical6()!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "certify_fixedpoints_and_deep_audit.json");
const COV_JSONL = path.join(EV, "coverage.jsonl");

function check(x, msg = "failed verification") { if (!x) throw new Error(msg); }
const tau = u => (u === -1 ? 10 : u === 10 ? -1 : u);
function gcd(a, b) { while (b) { const t = a % b; a = b; b = t; } return a; }
function lcm(a, b) { return (a / gcd(a, b)) * b; }

function cyclic(a) {
    let bit = 0;
    return a.concat(a).map(x => (bit = +(x + bit >= 10))).slice(a.length);
}
function ringStep(p) {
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
function buildWaves(tile, maxP = 2000) {
    const waves = [];
    let cur = tile.slice();
    const target = tile.join(",");
    for (let t = 0; t < maxP; t++) {
        const w = ringStep(cur);
        if (!w) return null;
        waves.push(w);
        cur = w.y;
        if (cur.join(",") === target) return waves;
    }
    return null;
}
function refAt(w, i) {
    const L = w.p.length, j = (i + 1) % L;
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
    if (!codes.has(key)) {
        codes.set(key, letters.length);
        letters.push(z);
        raw.push(lifts(z));
    }
    return codes.get(key);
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
function expand(G, maxEdgesPerSlice = 260000) {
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

// Re-index vertices densely 0..V_t-1
function denseCopy(G) {
    const P = G.length;
    const maps = G.map(g => {
        const m = new Map();
        for (const e of g) index(m, e[0]);
        return m;
    });
    return G.map((g, t) => {
        const nt = (t + 1) % P;
        return g.map(([u, v, z]) => [maps[t].get(u), maps[nt].get(v), z]);
    });
}

// Construct & EXPLICITLY VERIFY exact slice-preserving graph isomorphism phi: G1 -> G2!
// Uses iterative Weisfeiler-Leman color refinement + exact backtracking if any color class has size > 1,
// then verifies 1-to-1 bijection AND exact edge-set equality on every slice t = 0..P-1!
function verifyExactIsomorphism(G1raw, G2raw) {
    const P = G1raw.length;
    if (G2raw.length !== P) return { iso: false, reason: "period_mismatch" };
    const G1 = denseCopy(G1raw), G2 = denseCopy(G2raw);
    for (let t = 0; t < P; t++) {
        if (G1[t].length !== G2[t].length) return { iso: false, reason: `edge_count_slice_${t}` };
    }

    function refine(G) {
        const nV = G.map(g => {
            let m = -1;
            for (const [u] of g) if (u > m) m = u;
            return m + 1;
        });
        const outAdj = G.map((g, t) => {
            const a = Array.from({ length: nV[t] }, () => []);
            for (const [u, v, z] of g) a[u].push([v, z]);
            return a;
        });
        const inAdj = G.map((g, t) => {
            const a = Array.from({ length: nV[t] }, () => []);
            const prev = G[(t + P - 1) % P];
            for (const [u, v, z] of prev) a[v].push([u, z]);
            return a;
        });
        let col = nV.map(n => new Int32Array(n).fill(0));
        for (let iter = 0; iter < 30; iter++) {
            let changed = false;
            const newCol = new Array(P);
            for (let t = 0; t < P; t++) {
                const pt = (t + P - 1) % P, nt = (t + 1) % P;
                const sigs = new Array(nV[t]);
                const map = new Map();
                const nc = new Int32Array(nV[t]);
                for (let u = 0; u < nV[t]; u++) {
                    const os = outAdj[t][u].map(([v, z]) => `${col[nt][v]}:${z}`).sort().join(",");
                    const is = inAdj[t][u].map(([v, z]) => `${col[pt][v]}:${z}`).sort().join(",");
                    sigs[u] = `${col[t][u]}|${os}|${is}`;
                }
                const uniq = Array.from(new Set(sigs)).sort();
                uniq.forEach((s, idx) => map.set(s, idx));
                for (let u = 0; u < nV[t]; u++) nc[u] = map.get(sigs[u]);
                if (uniq.length !== new Set(col[t]).size) changed = true;
                newCol[t] = nc;
            }
            col = newCol;
            if (!changed) break;
        }
        return { nV, col, outAdj, inAdj };
    }

    const r1 = refine(G1), r2 = refine(G2);
    for (let t = 0; t < P; t++) {
        if (r1.nV[t] !== r2.nV[t]) return { iso: false, reason: `vert_count_slice_${t}` };
    }

    // Build canonical color-class matching per slice
    const phi = new Array(P);
    let maxBucket = 1;
    for (let t = 0; t < P; t++) {
        const b1 = new Map(), b2 = new Map();
        for (let u = 0; u < r1.nV[t]; u++) {
            const c = r1.col[t][u];
            if (!b1.has(c)) b1.set(c, []);
            b1.get(c).push(u);
        }
        for (let u = 0; u < r2.nV[t]; u++) {
            const c = r2.col[t][u];
            if (!b2.has(c)) b2.set(c, []);
            b2.get(c).push(u);
        }
        if (b1.size !== b2.size) return { iso: false, reason: `color_count_slice_${t}` };
        const pT = new Int32Array(r1.nV[t]).fill(-1);
        for (const [c, list1] of b1) {
            const list2 = b2.get(c);
            if (!list2 || list2.length !== list1.length) return { iso: false, reason: `bucket_mismatch_slice_${t}` };
            if (list1.length > maxBucket) maxBucket = list1.length;
            if (list1.length === 1) pT[list1[0]] = list2[0];
        }
        phi[t] = pT;
    }

    // If every color class is singleton, directly verify phi! Otherwise fill remaining via backtracking!
    function verifyPhi(mapArr) {
        for (let t = 0; t < P; t++) {
            const nt = (t + 1) % P;
            const seen = new Set();
            for (let u = 0; u < mapArr[t].length; u++) {
                const v = mapArr[t][u];
                if (v < 0 || v >= r2.nV[t] || seen.has(v)) return false;
                seen.add(v);
            }
            const set2 = new Set(G2[t].map(([u, v, z]) => `${u},${v},${z}`));
            if (set2.size !== G2[t].length) return false;
            for (const [u, v, z] of G1[t]) {
                const k = `${mapArr[t][u]},${mapArr[nt][v]},${z}`;
                if (!set2.has(k)) return false;
            }
        }
        return true;
    }

    if (maxBucket === 1) {
        const ok = verifyPhi(phi);
        return { iso: ok, maxBucket: 1, totalVerts: r1.nV.reduce((a, b) => a + b, 0), totalEdges: G1.reduce((a, b) => a + b.length, 0) };
    }

    // Backtracking refinement on non-singleton buckets
    const edgeSet2 = G2.map(g => new Set(g.map(([u, v, z]) => `${u},${v},${z}`)));
    const used2 = r2.nV.map(n => new Uint8Array(n));
    for (let t = 0; t < P; t++) {
        for (let u = 0; u < r1.nV[t]; u++) if (phi[t][u] !== -1) used2[t][phi[t][u]] = 1;
    }
    const unassigned = [];
    for (let t = 0; t < P; t++) {
        const b2 = new Map();
        for (let u = 0; u < r2.nV[t]; u++) {
            const c = r2.col[t][u];
            if (!b2.has(c)) b2.set(c, []);
            b2.get(c).push(u);
        }
        for (let u = 0; u < r1.nV[t]; u++) {
            if (phi[t][u] === -1) unassigned.push({ t, u, cands: b2.get(r1.col[t][u]) });
        }
    }
    unassigned.sort((a, b) => a.cands.length - b.cands.length);
    let steps = 0;
    function bt(idx) {
        if (idx === unassigned.length) return verifyPhi(phi);
        if (++steps > 500000) return false;
        const { t, u, cands } = unassigned[idx];
        const pt = (t + P - 1) % P, nt = (t + 1) % P;
        for (const cand of cands) {
            if (used2[t][cand]) continue;
            let ok = true;
            for (const [v, z] of r1.outAdj[t][u]) {
                if (phi[nt][v] !== -1 && !edgeSet2[t].has(`${cand},${phi[nt][v]},${z}`)) { ok = false; break; }
            }
            if (!ok) continue;
            for (const [v, z] of r1.inAdj[t][u]) {
                if (phi[pt][v] !== -1 && !edgeSet2[pt].has(`${phi[pt][v]},${cand},${z}`)) { ok = false; break; }
            }
            if (!ok) continue;
            phi[t][u] = cand;
            used2[t][cand] = 1;
            if (bt(idx + 1)) return true;
            phi[t][u] = -1;
            used2[t][cand] = 0;
        }
        return false;
    }
    const ok = bt(0);
    return { iso: ok, maxBucket, btSteps: steps, totalVerts: r1.nV.reduce((a, b) => a + b, 0), totalEdges: G1.reduce((a, b) => a + b.length, 0) };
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
function number(G) { return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; }); }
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

function unroll(G, jointP) {
    const P = G.length;
    if (P === jointP) return G;
    const U = new Array(jointP);
    for (let t = 0; t < jointP; t++) U[t] = G[t % P];
    return U;
}

function getDistinctPins(waves) {
    const L = waves[0].p.length, P = waves.length;
    const seen = new Set(), pins = [];
    for (let pin = 0; pin < L; pin++) {
        const seq = waves.map(w => encode(refAt(w, pin)));
        let best = null;
        for (let r = 0; r < P; r++) {
            const rot = seq.slice(r).concat(seq.slice(0, r)).join(",");
            if (best === null || rot < best) best = rot;
        }
        if (!seen.has(best)) { seen.add(best); pins.push(pin); }
    }
    return pins;
}

function certifyFixedPointGS(name, tile, phys3, phys5, maxD = 25) {
    const waves = buildWaves(tile, 2000);
    check(waves !== null, `Could not build waves for ${name}`);
    const P = waves.length, jointP = lcm(P, 4), lim = Math.max(2 * jointP, 96);
    const pins = getDistinctPins(waves);
    const pinCerts = [];
    let allCertified = true;

    for (const pin of pins) {
        let G = waves.map(w => [[0, 0, encode(refAt(w, pin))]]);
        const history = [];
        let certified = null;
        let hits = 0;

        for (let d = 0; d <= maxD; d++) {
            const Gu = unroll(G, jointP);
            for (let sh = 0; sh < 4; sh++) {
                if (meet(Gu, phys3, sh, lim)) {
                    const m5 = meet(Gu, phys5, sh, lim);
                    if (m5) hits++;
                }
            }
            // Check isomorphism against ANY previous depth dPrev < d!
            const sig = G.map(g => g.length).join(",");
            for (let prev = history.length - 1; prev >= 0; prev--) {
                if (history[prev].sig === sig) {
                    const iso = verifyExactIsomorphism(history[prev].G, G);
                    if (iso.iso) {
                        certified = {
                            d1: history[prev].d,
                            d2: d,
                            cycleLen: d - history[prev].d,
                            maxE: Math.max(...G.map(g => g.length)),
                            totalVerts: iso.totalVerts,
                            totalEdges: iso.totalEdges,
                            maxBucket: iso.maxBucket,
                            hitsUpToD2: hits,
                        };
                        break;
                    }
                }
            }
            if (certified) break;
            history.push({ d, sig, G: denseCopy(G) });
            if (d === maxD) break;
            const nxt = expand(G, 50000);
            if (!nxt) break;
            G = merge(nxt);
            if (Math.min(...G.map(g => g.length)) === 0) {
                certified = { diedAt: d + 1, hitsUpToD2: hits };
                break;
            }
        }
        if (!certified || certified.hitsUpToD2 > 0) allCertified = false;
        pinCerts.push({ pin, certified, hits });
    }
    return { name, L: tile.length, P, distinctPins: pins.length, allCertified, pinCerts };
}

function deepAuditGS(name, tile, phys3, phys5, phys6, maxD = 20, maxEdges = 260000) {
    const t0 = Date.now();
    const waves = buildWaves(tile, 2000);
    if (!waves) return { name, status: "period_exceeded" };
    const P = waves.length, jointP = lcm(P, 4), lim = Math.max(2 * jointP, 96);
    const pins = getDistinctPins(waves);
    const hits = [], pinStats = [];

    for (const pin of pins) {
        let G = waves.map(w => [[0, 0, encode(refAt(w, pin))]]);
        const prof = [];
        let cappedAt = null, diedAt = null;
        for (let d = 0; d <= maxD; d++) {
            const maxE = Math.max(...G.map(g => g.length));
            const minE = Math.min(...G.map(g => g.length));
            prof.push(`${d}:${maxE}`);
            if (minE === 0) { diedAt = d; break; }
            const Gu = unroll(G, jointP);
            for (let sh = 0; sh < 4; sh++) {
                if (meet(Gu, phys3, sh, lim)) {
                    const m5 = meet(Gu, phys5, sh, lim);
                    const m6 = m5 ? meet(Gu, phys6, sh, lim) : false;
                    if (m5 || m6) {
                        console.log(`  *** DEEP HIT ${name} pin=${pin} d=${d} sh=${sh} m5=${m5} m6=${m6} ***`);
                        hits.push({ pin, d, sh, m5, m6, m_phys6: d + 6 });
                    }
                }
            }
            if (d === maxD) break;
            const nxt = expand(G, maxEdges);
            if (!nxt) { cappedAt = d + 1; break; }
            G = merge(nxt);
        }
        pinStats.push({ pin, diedAt, cappedAt, maxDReached: prof.length - 1, profile: prof.join(" ") });
    }
    return { name, L: tile.length, P, distinctPins: pins.length, hits, pinStats, sec: +((Date.now() - t0) / 1000).toFixed(2) };
}

function main() {
    const tAll = Date.now();
    console.log("Building GS physical3 -> physical5 -> physical6 automata...");
    const phys3 = physical3();
    const phys4 = grow(phys3);
    const phys5 = grow(phys4);
    const phys6 = grow(phys5);
    console.log(`  phys3=${phys3.map(g => g.length)} phys5=${phys5.map(g => g.length)} phys6=${phys6.map(g => g.length)}`);

    const out = { part1_fixedpoint_certs: [], part2_deep_longer_gs: [], part3_longP_gs_waves: [] };

    // PART 1: Explicit-bijection graph isomorphism proofs for ALL fixed-point GS waves!
    console.log("\n=== PART 1: EXPLICIT-BIJECTION ALL-WIDTHS FIXED-POINT ISOMORPHISM PROOFS ===");
    const longerSrc = JSON.parse(fs.readFileSync(path.join(EV, "audit_longer_gs_w8_12_waves.json"), "utf8"));
    const gsCensus = JSON.parse(fs.readFileSync(path.join(EV, "exhaustive_gs_waves_and_audit.json"), "utf8"));

    const fpTargets = [];
    for (const r of longerSrc.results) {
        if (r.name.includes("pairs2")) fpTargets.push({ name: r.name, tile: r.tile });
    }
    for (const w of gsCensus.unique_waves) {
        if (w.audit && w.audit.allPinsFixed && (!w.audit.hits || w.audit.hits.length === 0)) {
            fpTargets.push({ name: `GS_census_W${w.id}_L${w.L}_P${w.P}`, tile: w.tile });
        }
    }
    console.log(`  Found ${fpTargets.length} fixed-point GS waves to certify via explicit bijection!`);
    for (const tgt of fpTargets) {
        const cert = certifyFixedPointGS(tgt.name, tgt.tile, phys3, phys5, 25);
        out.part1_fixedpoint_certs.push(cert);
        console.log(`  [CERT] ${cert.name} (L=${cert.L}, P=${cert.P}, pins=${cert.distinctPins}): ALL_CERTIFIED=${cert.allCertified} -> ${JSON.stringify(cert.pinCerts)}`);
    }

    // PART 2: Deeper physical6() audit of the 4 exponential pairs=4 longer GS waves!
    console.log("\n=== PART 2: DEEPER physical6() AUDIT OF 4 EXPONENTIAL pairs=4 LONGER GS WAVES ===");
    for (const r of longerSrc.results) {
        if (r.name.includes("pairs4")) {
            console.log(`  Auditing ${r.name} (L=${r.L}, P=${r.P}, zero9=${r.zeroInternal9})...`);
            const res = deepAuditGS(r.name, r.tile, phys3, phys5, phys6, 20, 260000);
            res.zeroInternal9 = r.zeroInternal9;
            out.part2_deep_longer_gs.push(res);
            console.log(`  >>> ${res.name}: hits=${res.hits.length}, sec=${res.sec}s, pins=${res.pinStats.map(p => `p${p.pin}:d${p.maxDReached}(cap${p.cappedAt})`).join(", ")}`);
        }
    }

    // PART 3: Audit ALL 48 skipped long-period (P > 120) GS waves to reach 283/283 (100%!) coverage!
    const skippedGS = gsCensus.unique_waves.filter(w => w.audit && w.audit.skipped);
    console.log(`\n=== PART 3: AUDITING ALL ${skippedGS.length} SKIPPED LONG-PERIOD (P > 120) GS WAVES ===`);
    let part3Hits = 0;
    for (let i = 0; i < skippedGS.length; i++) {
        const w = skippedGS[i];
        const res = deepAuditGS(`GS_W${w.id}_L${w.L}_P${w.P}`, w.tile, phys3, phys5, phys6, 8, 20000);
        out.part3_longP_gs_waves.push(res);
        part3Hits += res.hits.length;
        if (res.hits.length > 0 || i < 10 || (i + 1) % 10 === 0 || i === skippedGS.length - 1) {
            console.log(`  [${String(i + 1).padStart(2)}/${skippedGS.length}] GS W#${w.id} L=${w.L} P=${w.P} pins=${res.distinctPins} hits=${res.hits.length} maxD=${Math.max(...res.pinStats.map(p => p.maxDReached))} [${res.sec}s]`);
        }
        fs.writeFileSync(OUT_JSON, JSON.stringify(out, null, 2));
    }

    out.elapsedSec = +((Date.now() - tAll) / 1000).toFixed(2);
    fs.writeFileSync(OUT_JSON, JSON.stringify(out, null, 2));
    console.log(`\nDONE ALL 3 PARTS in ${out.elapsedSec}s! FP_certified=${out.part1_fixedpoint_certs.filter(c => c.allCertified).length}/${out.part1_fixedpoint_certs.length}, part2_hits=${out.part2_deep_longer_gs.reduce((a, b) => a + b.hits.length, 0)}, part3_hits=${part3Hits}`);

    const covRec = {
        batch_id: "certify_fixedpoints_and_deep_longer_gs_and_longP",
        family: "gs_fixedpoint_isomorphism_and_complete_283_audit",
        fixedpoint_certified: out.part1_fixedpoint_certs.filter(c => c.allCertified).length,
        fixedpoint_total: out.part1_fixedpoint_certs.length,
        deep_longer_gs_hits: out.part2_deep_longer_gs.reduce((a, b) => a + b.hits.length, 0),
        longP_gs_audited: out.part3_longP_gs_waves.length,
        longP_gs_hits: part3Hits,
        elapsed_sec: out.elapsedSec
    };
    fs.appendFileSync(COV_JSONL, JSON.stringify(covRec) + "\n");
}

main();
