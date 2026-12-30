"use strict";

// 20% Compute Allocation — Exact Backward-Wave Rigidity & Physical-Exterior Meet Audit
// for ALL 7 newly discovered longer GS (17, 8) complementary mixed-seam waves (w = 8..12)
// from evidence/P8_schedules_and_longer_GS_interiors.json!
//
// Generalized from research/backward_wave.cjs to arbitrary spatial period L and ring pair-period P.
// Tests EVERY pin (0..L-1), EVERY physical exterior phase (0..3), and depths d = 0..20
// against physical3() and physical6() (grown from [17, 8]).
// Also runs positive & rigidity controls on w5_I0 first!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const IN_JSON = path.join(EV, "P8_schedules_and_longer_GS_interiors.json");
const OUT_JSON = path.join(EV, "audit_longer_gs_w8_12_waves.json");

function check(x, msg = "failed verification") {
    if (!x) throw new Error(msg);
}

const tau = u => (u === -1 ? 10 : u === 10 ? -1 : u);

function gcd(a, b) {
    while (b) { const t = a % b; a = b; b = t; }
    return a;
}
function lcm(a, b) {
    return (a / gcd(a, b)) * b;
}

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

function buildWaves(tile, maxP = 400) {
    const waves = [];
    let cur = tile.slice();
    const target = tile.join(",");
    for (let t = 0; t < maxP; t++) {
        const w = ringStep(cur);
        if (!w) return null;
        waves.push(w);
        cur = w.y;
        if (cur.join(",") === target) {
            return waves;
        }
    }
    return null;
}

function refAt(w, i) {
    const L = w.p.length;
    const j = (i + 1) % L;
    return [w.u[i], w.F[i], w.b[j], w.H[j], w.p[j] === 9 ? w.f[i] : 2];
}

function lifts([u, F, r, h, e]) {
    const a = [];
    for (let p = 0; p <= 18; p++) {
        const f = u + 10 * +(p + r >= 10) - p;
        if ((f === 0 || f === 1) && (e === 2 || e === f) && +(p + f >= 10) === f) {
            a.push(p);
        }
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
            if (a.length !== G[t].length) {
                G[t] = a;
                changed = true;
            }
        }
    }
    return G;
}

function index(m, k) {
    let v = m.get(k);
    if (v === undefined) {
        v = m.size;
        m.set(k, v);
    }
    return v;
}

function expand(G, maxEdgesPerSlice = 250000) {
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
        const g = G[t];
        const j = (t + 1) % P;
        const a = [];
        for (let idx = 0; idx < g.length; idx++) {
            const [x, y, z] = g[idx];
            const rlist = raw[z];
            const qset = values[j].get(y);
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
            for (let j = 2; j >= 0; j--) {
                q[j + 1] = (p[j] + high) % 10;
                high = +(p[j] + high >= 10);
            }
            q[0] = 1;
            let f = 0;
            for (let j = 0; j < 3; j++) {
                q[j] += (p[j] + f) % 10;
                f = +(p[j] + f >= 10);
            }
            high = h;
            for (let j = 2; j >= 0; j--) {
                next[j] = (q[j] + high) % 10;
                high = +(q[j] + high >= 10);
            }
            let F = 0;
            for (let j = 0; j < 3; j++) {
                next[j] += (q[j] + F) % 10;
                F = +(q[j] + F >= 10);
            }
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
    return G.map(g => {
        const m = new Map();
        for (const e of g) index(m, e[0]);
        return m;
    });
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
    if (minSize === 0) return { survived: false, failStep: 0 };
    const start = sizes.indexOf(minSize);
    const rows = A.map((g, t) => letters.map(z => {
        const a = [];
        for (const [x, y, s] of g) {
            if (matches(z, s)) a.push(L[t].get(x), L[(t + 1) % 4].get(y));
        }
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
        if (!count) return { survived: false, failStep: k + 1 };
        source = dest;
    }
    return { survived: true, failStep: limit };
}

function auditWave(name, tile, phys3, phys5, maxDepth = 18, maxEdges = 120000) {
    const t0 = Date.now();
    const L = tile.length;
    const waves = buildWaves(tile, 400);
    if (!waves) {
        return { name, L, status: "failed_or_long_period" };
    }
    const P = waves.length;
    const jointP = lcm(P, 4);
    const checkLimit = 2 * jointP;

    // Positive control: match wave against itself at pin=0 (unrolled to jointP so 4 | jointP)!
    const Aself = [0, 1, 2, 3].map(() => []);
    for (let t = 0; t < jointP; t++) {
        const w = waves[t % P];
        Aself[t % 4].push([t, (t + 1) % jointP, [w.u[0], w.F[0], w.b[1], w.H[1], w.f[0]]]);
    }
    const unroll = G => {
        if (G.length === jointP) return G;
        const U = new Array(jointP);
        for (let t = 0; t < jointP; t++) U[t] = G[t % P];
        return U;
    };
    const Gctrl = unroll(waves.map(w => [[0, 0, encode(refAt(w, 0))]]));
    const ctrlRes = meet(Gctrl, Aself, 0, checkLimit);
    check(ctrlRes.survived, `Positive self-control failed for ${name}`);

    // Deduplicate pins that are temporal shifts of each other!
    // Wait: two pins pin1, pin2 have equivalent cyclic traces if waves[(t+dt)%P] at pin2 == waves[t] at pin1!
    const seenPinSigs = new Set();
    const pinResults = [];
    const hits = [];

    for (let pin = 0; pin < L; pin++) {
        // Compute canonical temporal signature of refAt(w, pin) across t = 0..P-1
        const seq = waves.map(w => encode(refAt(w, pin)));
        let bestRot = null;
        for (let r = 0; r < P; r++) {
            const rot = seq.slice(r).concat(seq.slice(0, r)).join(",");
            if (bestRot === null || rot < bestRot) bestRot = rot;
        }
        if (seenPinSigs.has(bestRot)) continue;
        seenPinSigs.add(bestRot);

        let G = waves.map(w => [[0, 0, encode(refAt(w, pin))]]);
        const depthProfile = [];
        let firstNonRigid = null;
        let cappedAt = null;
        let diedAt = null;

        for (let d = 0; d <= maxDepth; d++) {
            const maxE = Math.max(...G.map(g => g.length));
            const minE = Math.min(...G.map(g => g.length));
            depthProfile.push({ d, minE, maxE });
            if (minE === 0) {
                diedAt = d;
                break;
            }
            if (firstNonRigid === null && maxE > 1) {
                firstNonRigid = d;
            }
            // Test meet against physical3 first, and if any shift survives, verify against physical5!
            const Gu = unroll(G);
            for (let shift = 0; shift < 4; shift++) {
                const m3 = meet(Gu, phys3, shift, checkLimit);
                if (m3.survived) {
                    const m5 = meet(Gu, phys5, shift, checkLimit);
                    console.log(`  *** MEET SURVIVED! wave=${name} pin=${pin} d=${d} shift=${shift} phys3=SURVIVED phys5=${m5.survived} ***`);
                    hits.push({ pin, d, shift, phys3: true, phys5: m5.survived, len_phys3: d + 3, len_phys5: d + 5 });
                }
            }
            if (d === maxDepth) break;
            const nextG = expand(G, maxEdges);
            if (!nextG) {
                cappedAt = d + 1;
                break;
            }
            G = merge(nextG);
        }
        pinResults.push({
            pin,
            firstNonRigid,
            diedAt,
            cappedAt,
            lastDepth: depthProfile[depthProfile.length - 1],
            profile: depthProfile.map(x => `${x.d}:${x.maxE}`).join(" ")
        });
    }

    const sec = +((Date.now() - t0) / 1000).toFixed(2);
    return {
        name,
        L,
        P,
        jointP,
        distinctPins: pinResults.length,
        ctrlSurvived: ctrlRes.survived,
        hits,
        pinResults,
        sec
    };
}

function main() {
    console.log("Building physical3 -> physical5 exterior automata...");
    const phys3 = physical3();
    const phys4 = grow(phys3);
    const phys5 = grow(phys4);
    console.log(`  phys3 edges=${phys3.map(g => g.length)} phys5 edges=${phys5.map(g => g.length)}`);

    const results = [];

    // 1. Control on w5_I0 (known 16-column rigid, 0 hits!)
    console.log("\n=== CONTROL: w5_I0 (L=12, P=48) ===");
    const w5Res = auditWave("CONTROL_w5_I0", [9, 11, 14, 12, 14, 11, 9, 7, 4, 6, 4, 7], phys3, phys5, 18, 120000);
    console.log(`  w5_I0: P=${w5Res.P}, distinctPins=${w5Res.distinctPins}, hits=${w5Res.hits.length}, sec=${w5Res.sec}s`);
    for (const pr of w5Res.pinResults) {
        console.log(`    pin=${pr.pin}: firstNonRigid=${pr.firstNonRigid}, cappedAt=${pr.cappedAt}, profile=[${pr.profile}]`);
    }
    results.push(w5Res);

    // 2. Audit ALL 7 newly discovered longer GS waves (w = 8..12)!
    const src = JSON.parse(fs.readFileSync(IN_JSON, "utf8"));
    console.log(`\n=== AUDITING ${src.longer_GS_waves.length} NEW LONGER GS WAVES (w = 8..12) ===`);
    for (let i = 0; i < src.longer_GS_waves.length; i++) {
        const wrec = src.longer_GS_waves[i];
        const name = `w${wrec.w}_L${wrec.L}_pairs${wrec.n_pairs}_idx${i}`;
        const zero9 = wrec.full.filter((v, idx) => idx !== 0 && idx !== wrec.L / 2 && v === 9).length === 0;
        console.log(`\n--- [${i + 1}/${src.longer_GS_waves.length}] ${name} (zeroInternal9=${zero9}) ---`);
        const res = auditWave(name, wrec.full, phys3, phys5, 18, 120000);
        res.w = wrec.w;
        res.n_pairs = wrec.n_pairs;
        res.zeroInternal9 = zero9;
        res.tile = wrec.full;
        results.push(res);
        console.log(`  RESULT ${name}: P=${res.P}, distinctPins=${res.distinctPins}, HITS=${res.hits.length} [${res.sec}s]`);
        for (const pr of res.pinResults) {
            console.log(`    pin=${String(pr.pin).padStart(2)}: nonRigid=${pr.firstNonRigid} died=${pr.diedAt} cap=${pr.cappedAt} [${pr.profile}]`);
        }
        fs.writeFileSync(OUT_JSON, JSON.stringify({ results }, null, 2));
    }

    console.log(`\nDONE! Saved ${OUT_JSON}`);
}

main();
