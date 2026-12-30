"use strict";

// 20% Compute Allocation — High-Cap (600k edges) Explicit-Bijection All-Widths (n = 1..∞) Fixed-Point Hunter
// targeting ALL remaining slow-growing catalogued GS waves (including w3_C0_14_0, w2_C33, w6_L14_0/2/3/4,
// L8_birth_1/2/14/15/18/19/22/23)!
// Low-RAM safe (< 300 MB RAM): checks exact time-shifted graph isomorphism G_{d2}[(t+dt)%P] ≅ G_{d1}[t]
// via explicit verified bijection phi[t], plus meet(G_d, phys3, sh) = EMPTY for ALL d = 0..d2 & sh = 0..3!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "certify_remaining_catalog_fixedpoints.json");
const COV_JSONL = path.join(EV, "coverage.jsonl");

function check(x, msg = "failed") { if (!x) throw new Error(msg); }
const tau = u => (u === -1 ? 10 : u === 10 ? -1 : u);
function gcd(a, b) { while (b) { const t = a % b; a = b; b = t; } return a; }
function lcm(a, b) { return (a / gcd(a, b)) * b; }

function cyclic(a) { let bit = 0; return a.concat(a).map(x => (bit = +(x + bit >= 10))).slice(a.length); }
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
function buildWaves(tile, maxP = 600) {
    const waves = []; let cur = tile.slice(); const target = tile.join(",");
    for (let t = 0; t < maxP; t++) {
        const w = ringStep(cur); if (!w) return null;
        waves.push(w); cur = w.y;
        if (cur.join(",") === target) return waves;
    }
    return null;
}
function refAt(w, i) { const L = w.p.length, j = (i + 1) % L; return [w.u[i], w.F[i], w.b[j], w.H[j], w.p[j] === 9 ? w.f[i] : 2]; }
function lifts([u, F, r, h, e]) {
    const a = [];
    for (let p = 0; p <= 18; p++) {
        const f = u + 10 * +(p + r >= 10) - p;
        if ((f === 0 || f === 1) && (e === 2 || e === f) && +(p + f >= 10) === f) a.push(p);
    }
    return a;
}
function undo([u, F, r, h, e], p, y) {
    const b = +(p + r >= 10), f = u + 10 * b - p, l = (y % 2) ^ h, out = [];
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
function encode(z) { const k = z.join(); if (!codes.has(k)) { codes.set(k, letters.length); letters.push(z); raw.push(lifts(z)); } return codes.get(k); }
function step(z, p, y) { const k = (z * 19 + p) * 19 + y; let r = cache[k]; if (r === undefined) { r = undo(letters[z], p, y).map(encode); cache[k] = r; } return r; }
function index(m, k) { let v = m.get(k); if (v === undefined) { v = m.size; m.set(k, v); } return v; }
function trim(G) {
    const n = G.length; let changed = true;
    while (changed) {
        changed = false;
        for (let j = 0; j < 2 * n; j++) {
            const t = j < n ? j : 2 * n - j - 1, side = +(j < n);
            const adj = G[(t + 1 - 2 * side + n) % n], keep = new Set();
            for (let k = 0; k < adj.length; k++) keep.add(adj[k][side]);
            const a = G[t].filter(e => keep.has(e[1 - side]));
            if (a.length !== G[t].length) { G[t] = a; changed = true; }
        }
    }
    return G;
}
function expand(G, maxTot = 600000) {
    const P = G.length, ids = G.map(() => new Map());
    const values = G.map(g => {
        const m = new Map();
        for (const [x, y, z] of g) { let s = m.get(x); if (!s) { s = new Set(); m.set(x, s); } for (const p of raw[z]) s.add(p); }
        return m;
    });
    const out = new Array(P); let tot = 0;
    for (let t = 0; t < P; t++) {
        const g = G[t], j = (t + 1) % P, a = [];
        for (const [x, y, z] of g) {
            const qset = values[j].get(y); if (!qset) continue;
            for (const p of raw[z]) for (const q of qset) for (const s of step(z, p, q)) {
                a.push([index(ids[t], 19 * x + p), index(ids[j], 19 * y + q), s]);
                if (++tot > maxTot) return null;
            }
        }
        out[t] = a;
    }
    return trim(out);
}
function merge(G) {
    const n = G.length;
    for (let d = 0; d < 5; d++) {
        const l = d % 2; let changed = false;
        for (let j = 0; j < n; j++) {
            const t = l ? j : n - 1 - j, other = (t + 2 * l - 1 + n) % n;
            const groups = new Map(), ids = new Map(), rep = new Map();
            for (const e of G[t]) { const x = e[l]; let s = groups.get(x); if (!s) { s = new Set(); groups.set(x, s); } s.add(e[1 - l] * 4096 + e[2]); }
            for (const [x, a] of groups) { const k = Array.from(a).sort((u, v) => u - v).join(","); let r = ids.get(k); if (r === undefined) { r = x; ids.set(k, x); } rep.set(x, r); }
            if (ids.size === groups.size) continue;
            changed = true;
            G[t] = G[t].filter(e => rep.get(e[l]) === e[l]);
            const have = new Set();
            G[other] = G[other].filter(e => { e[1 - l] = rep.get(e[1 - l]); const k = `${e[0]},${e[1]},${e[2]}`; if (have.has(k)) return false; have.add(k); return true; });
        }
        if (!changed && d > 0) break;
    }
    return G;
}
function denseCopy(G) {
    const P = G.length, maps = G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; });
    return G.map((g, t) => g.map(([u, v, z]) => [maps[t].get(u), maps[(t + 1) % P].get(v), z]));
}
function rotateSlices(G, dt) { const P = G.length; return Array.from({ length: P }, (_, t) => G[(t + dt) % P]); }

function verifyIsoUnshifted(G1raw, G2raw) {
    const P = G1raw.length;
    const G1 = denseCopy(G1raw), G2 = denseCopy(G2raw);
    for (let t = 0; t < P; t++) if (G1[t].length !== G2[t].length) return { iso: false };
    function refine(G) {
        const nV = G.map(g => { let m = -1; for (const [u] of g) if (u > m) m = u; return m + 1; });
        const outAdj = G.map((g, t) => { const a = Array.from({ length: nV[t] }, () => []); for (const [u, v, z] of g) a[u].push([v, z]); return a; });
        const inAdj = G.map((g, t) => { const a = Array.from({ length: nV[t] }, () => []); for (const [u, v, z] of G[(t + P - 1) % P]) a[v].push([u, z]); return a; });
        let col = nV.map(n => new Int32Array(n).fill(0));
        for (let iter = 0; iter < 25; iter++) {
            let changed = false; const newCol = new Array(P);
            for (let t = 0; t < P; t++) {
                const pt = (t + P - 1) % P, nt = (t + 1) % P, sigs = new Array(nV[t]), map = new Map(), nc = new Int32Array(nV[t]);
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
            col = newCol; if (!changed) break;
        }
        return { nV, col, outAdj, inAdj };
    }
    const r1 = refine(G1), r2 = refine(G2);
    for (let t = 0; t < P; t++) if (r1.nV[t] !== r2.nV[t]) return { iso: false };
    const phi = new Array(P); let maxBucket = 1;
    for (let t = 0; t < P; t++) {
        const b1 = new Map(), b2 = new Map();
        for (let u = 0; u < r1.nV[t]; u++) { const c = r1.col[t][u]; if (!b1.has(c)) b1.set(c, []); b1.get(c).push(u); }
        for (let u = 0; u < r2.nV[t]; u++) { const c = r2.col[t][u]; if (!b2.has(c)) b2.set(c, []); b2.get(c).push(u); }
        if (b1.size !== b2.size) return { iso: false };
        const pT = new Int32Array(r1.nV[t]).fill(-1);
        for (const [c, l1] of b1) {
            const l2 = b2.get(c); if (!l2 || l2.length !== l1.length) return { iso: false };
            if (l1.length > maxBucket) maxBucket = l1.length;
            if (l1.length === 1) pT[l1[0]] = l2[0];
        }
        phi[t] = pT;
    }
    function verifyPhi(mapArr) {
        for (let t = 0; t < P; t++) {
            const nt = (t + 1) % P, seen = new Set();
            for (let u = 0; u < mapArr[t].length; u++) { const v = mapArr[t][u]; if (v < 0 || v >= r2.nV[t] || seen.has(v)) return false; seen.add(v); }
            const set2 = new Set(G2[t].map(([u, v, z]) => `${u},${v},${z}`));
            if (set2.size !== G2[t].length) return false;
            for (const [u, v, z] of G1[t]) if (!set2.has(`${mapArr[t][u]},${mapArr[nt][v]},${z}`)) return false;
        }
        return true;
    }
    if (maxBucket === 1) return { iso: verifyPhi(phi), maxBucket: 1, totalVerts: r1.nV.reduce((a, b) => a + b, 0), totalEdges: G1.reduce((a, b) => a + b.length, 0) };
    const edgeSet2 = G2.map(g => new Set(g.map(([u, v, z]) => `${u},${v},${z}`)));
    const used2 = r2.nV.map(n => new Uint8Array(n));
    for (let t = 0; t < P; t++) for (let u = 0; u < r1.nV[t]; u++) if (phi[t][u] !== -1) used2[t][phi[t][u]] = 1;
    const unassigned = [];
    for (let t = 0; t < P; t++) {
        const b2 = new Map();
        for (let u = 0; u < r2.nV[t]; u++) { const c = r2.col[t][u]; if (!b2.has(c)) b2.set(c, []); b2.get(c).push(u); }
        for (let u = 0; u < r1.nV[t]; u++) if (phi[t][u] === -1) unassigned.push({ t, u, cands: b2.get(r1.col[t][u]) });
    }
    unassigned.sort((a, b) => a.cands.length - b.cands.length);
    let steps = 0;
    function bt(idx) {
        if (idx === unassigned.length) return verifyPhi(phi);
        if (++steps > 200000) return false;
        const { t, u, cands } = unassigned[idx], pt = (t + P - 1) % P, nt = (t + 1) % P;
        for (const cand of cands) {
            if (used2[t][cand]) continue;
            let ok = true;
            for (const [v, z] of r1.outAdj[t][u]) if (phi[nt][v] !== -1 && !edgeSet2[t].has(`${cand},${phi[nt][v]},${z}`)) { ok = false; break; }
            if (!ok) continue;
            for (const [v, z] of r1.inAdj[t][u]) if (phi[pt][v] !== -1 && !edgeSet2[pt].has(`${phi[pt][v]},${cand},${z}`)) { ok = false; break; }
            if (!ok) continue;
            phi[t][u] = cand; used2[t][cand] = 1;
            if (bt(idx + 1)) return true;
            phi[t][u] = -1; used2[t][cand] = 0;
        }
        return false;
    }
    return { iso: bt(0), maxBucket, btSteps: steps, totalVerts: r1.nV.reduce((a, b) => a + b, 0), totalEdges: G1.reduce((a, b) => a + b.length, 0) };
}
function findShiftIso(G1, G2) {
    const P = G1.length, l1 = G1.map(g => g.length), l2 = G2.map(g => g.length);
    for (let dt = 0; dt < P; dt++) {
        let m = true;
        for (let t = 0; t < P; t++) if (l1[t] !== l2[(t + dt) % P]) { m = false; break; }
        if (!m) continue;
        const r = verifyIsoUnshifted(G1, rotateSlices(G2, dt));
        if (r.iso) return { ...r, dt };
    }
    return { iso: false };
}
function physical3() {
    const arcs = [];
    for (let x = 0; x <= 18; x++) for (let y = 0; y <= 18; y++) for (let r = 0; r <= 1; r++) for (let h = 0; h <= 1; h++) {
        const p = [17, x, y], q = [], next = [];
        let high = r; for (let j = 2; j >= 0; j--) { q[j + 1] = (p[j] + high) % 10; high = +(p[j] + high >= 10); }
        q[0] = 1; let f = 0; for (let j = 0; j < 3; j++) { q[j] += (p[j] + f) % 10; f = +(p[j] + f >= 10); }
        high = h; for (let j = 2; j >= 0; j--) { next[j] = (q[j] + high) % 10; high = +(q[j] + high >= 10); }
        let F = 0; for (let j = 0; j < 3; j++) { next[j] += (q[j] + F) % 10; F = +(q[j] + F >= 10); }
        if (next[0] === 17) arcs.push([x + 19 * y, next[1] + 19 * next[2], [q[3] + f - r, F, r, h, f]]);
    }
    const cycle = [279, 5, 215, 331], core = trim([arcs])[0];
    check(core.length === 8);
    return cycle.map(x => core.filter(e => e[0] === x));
}
function number(G) { return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; }); }
function matches([u, F, r, h, e], z) { return u === z[0] && F === z[1] && r === z[2] && h === z[3] && (e === 2 || e === z[4]); }
function meet(G, A, shift, limit) {
    const P = G.length, L = number(A), D = number(G);
    const maxL = Math.max(...L.map(m => m.size)), stride = Math.ceil(maxL / 32);
    const sizes = D.map(m => m.size), minSize = Math.min(...sizes);
    if (minSize === 0) return false;
    const start = sizes.indexOf(minSize);
    const rows = A.map((g, t) => letters.map(z => {
        const a = []; for (const [x, y, s] of g) if (matches(z, s)) a.push(L[t].get(x), L[(t + 1) % 4].get(y));
        return new Uint32Array(a);
    }));
    let source = new Uint32Array(stride * sizes[start]).fill(0xffffffff);
    for (let k = 0; k < limit; k++) {
        const t = (start + k) % P, j = (t + 1) % P, table = rows[(t + shift) % 4];
        const dest = new Uint32Array(stride * sizes[j]); let count = 0;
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
function getDistinctPins(waves) {
    const L = waves[0].p.length, P = waves.length, seen = new Set(), pins = [];
    for (let pin = 0; pin < L; pin++) {
        const seq = waves.map(w => encode(refAt(w, pin)));
        let best = null;
        for (let r = 0; r < P; r++) { const rot = seq.slice(r).concat(seq.slice(0, r)).join(","); if (best === null || rot < best) best = rot; }
        if (!seen.has(best)) { seen.add(best); pins.push(pin); }
    }
    return pins;
}

function main() {
    const tAll = Date.now();
    const phys3 = physical3();
    const cat = JSON.parse(fs.readFileSync(path.join(EV, "catalog_w6_and_birth_waves_audit.json"), "utf8"));
    const byName = new Map(cat.map(c => [c.name, c.rep]));
    byName.set("w3_C0_14_0", [9, 0, 14, 0, 9, 18, 4, 18]);
    byName.set("w2_C33", [9, 3, 3, 9, 15, 15]);

    const targets = [
        "w3_C0_14_0", "w2_C33",
        "w6_L14_0_p56", "w6_L14_2_p70", "w6_L14_3_p84", "w6_L14_4_p147",
        "L12_birth_1_p87", "L8_birth_1_p48", "L8_birth_2_p48",
        "L8_birth_14_p48", "L8_birth_15_p48", "L8_birth_18_p48",
        "L8_birth_19_p48", "L8_birth_22_p48", "L8_birth_23_p48"
    ];

    const results = [];
    for (const name of targets) {
        const t0 = Date.now();
        const tile = byName.get(name);
        const waves = buildWaves(tile, 600);
        const P = waves.length, jointP = lcm(P, 4), lim = Math.max(2 * jointP, 96);
        const pins = getDistinctPins(waves);
        const pinCerts = [];
        let allCert = true;
        for (const pin of pins) {
            let G = waves.map(w => [[0, 0, encode(refAt(w, pin))]]);
            const history = [];
            let cert = null, hits = 0, profile = [];
            for (let d = 0; d <= 36; d++) {
                const totE = G.reduce((a, b) => a + b.length, 0);
                profile.push(`${d}:${totE}`);
                const Gu = P === jointP ? G : Array.from({ length: jointP }, (_, t) => G[t % P]);
                for (let sh = 0; sh < 4; sh++) if (meet(Gu, phys3, sh, lim)) hits++;
                for (let prev = history.length - 1; prev >= 0; prev--) {
                    if (history[prev].totE !== totE) continue;
                    const si = findShiftIso(history[prev].G, G);
                    if (si.iso) {
                        cert = { d1: history[prev].d, d2: d, step: d - history[prev].d, dt: si.dt, totalVerts: si.totalVerts, totalEdges: si.totalEdges, maxBucket: si.maxBucket, phys3HitsUpToD2: hits };
                        break;
                    }
                }
                if (cert) break;
                // Only store history for smaller graphs to stay ultra-low-RAM!
                if (totE <= 160000) history.push({ d, totE, G: denseCopy(G) });
                if (d === 36) break;
                const nxt = expand(G, 600000);
                if (!nxt) break;
                G = merge(nxt);
                if (Math.min(...G.map(g => g.length)) === 0) { cert = { diedAt: d + 1, phys3HitsUpToD2: hits }; break; }
            }
            if (!cert || cert.phys3HitsUpToD2 > 0) allCert = false;
            pinCerts.push({ pin, cert, hits, lastEdges: profile[profile.length - 1] });
        }
        const sec = +((Date.now() - t0) / 1000).toFixed(2);
        results.push({ name, L: tile.length, P, distinctPins: pins.length, allCertified: allCert, pinCerts, sec });
        console.log(`[${allCert ? "ALL-WIDTHS PROVED" : "GROWING          "}] ${name.padEnd(18)} (L=${String(tile.length).padStart(2)}, P=${String(P).padStart(3)}, pins=${pins.length}): ${pinCerts.map(p => p.cert ? `p${p.pin}:d${p.cert.d1}->d${p.cert.d2}(dt=${p.cert.dt},E=${p.cert.totalEdges})` : `p${p.pin}:${p.lastEdges}`).join(" | ")} [${sec}s]`);
        fs.writeFileSync(OUT_JSON, JSON.stringify({ nProved: results.filter(r => r.allCertified).length, total: results.length, elapsed_sec: +((Date.now() - tAll) / 1000).toFixed(2), results }, null, 2));
    }
    const nProved = results.filter(r => r.allCertified).length;
    console.log(`\nDONE! CERTIFIED ${nProved} / ${results.length} MORE CATALOGUED GS WAVES ACROSS ALL WIDTHS n = 1..∞ in ${((Date.now() - tAll) / 1000).toFixed(1)}s!`);
    fs.appendFileSync(COV_JSONL, JSON.stringify({
        batch_id: "certify_remaining_catalog_fixedpoints_600k",
        family: "gs_all_widths_fixedpoint_bijections",
        certified: results.filter(r => r.allCertified).map(r => r.name),
        n_certified: nProved,
        n_tested: results.length
    }) + "\n");
}

main();
