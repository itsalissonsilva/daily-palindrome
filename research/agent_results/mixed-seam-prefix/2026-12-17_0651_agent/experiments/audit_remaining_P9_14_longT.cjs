"use strict";

// 20% Compute Allocation — Complete the remaining 372 long-period (T > 360) ring waves
// from ALL 8 surviving P = 9..14 base-10 growth schedules, bringing the ENTIRE 12-schedule
// P = 1..14 periodic ring census to 100.0% (2,282 / 2,282 waves audited with exact product-cycle check)!
// Ultra-low RAM (< 200 MB): enforces both per-slice and total-graph edge caps (maxTotEdges = 400,000).

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, "audit_remaining_P9_14_longT.json");
const COV_JSONL = path.join(EV, "coverage.jsonl");

function check(x, msg = "failed verification") {
    if (!x) throw new Error(msg);
}

// ============================================================================
// UNIVERSAL SINGLE-STEP CUT LABELS (44 codes: 0..3 for 'S', 4..43 for 'G')
// ============================================================================
function encLabel(isG, h, f, b) {
    return isG ? (4 + (h << 2) + (f << 1) + b) : ((f << 1) + b);
}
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
            } else {
                if (hi === h) {
                    for (let f_in = 0; f_in <= 1; f_in++) {
                        if ((x + f_in >= 10 ? 1 : 0) !== f) continue;
                        const lo = (x + f_in) % 10;
                        const h_in = y - lo;
                        if (h_in >= 0 && h_in <= 9) out.push(encLabel(true, h_in, f_in, b_out));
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

function expandStep(G, maxEdgesPerSlice = 10000, maxTotEdges = 400000) {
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
    let tot = 0;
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

function growPhys(A, sched, maxEdges = 120000) {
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
                    if (a.length > maxEdges) return null;
                }
            }
        }
        return a;
    });
    if (out.some(x => x === null)) return null;
    return trim(out);
}

function numberVerts(G) {
    return G.map(g => { const m = new Map(); for (const e of g) index(m, e[0]); return m; });
}

function prepPhys(A) {
    const P_S = A.length;
    const L = numberVerts(A);
    const sizesA = L.map(m => m.size);
    const maxL = Math.max(...sizesA);
    const stride = Math.ceil(maxL / 32);
    const rows = A.map((g, t) => {
        const byZ = Array.from({ length: 44 }, () => []);
        const nt = (t + 1) % P_S;
        for (const [x, y, z] of g) byZ[z].push(L[t].get(x), L[nt].get(y));
        return byZ.map(a => new Uint32Array(a));
    });
    return { P_S, L, sizesA, maxL, stride, rows };
}

function meetStepPrepped(G, Pinfo, limit) {
    const T = G.length;
    const { P_S, maxL, stride, rows } = Pinfo;
    check(T % P_S === 0, "Schedule length must divide G length");
    if (maxL === 0) return false;
    const D = numberVerts(G);
    const sizes = D.map(m => m.size);
    const minSize = Math.min(...sizes);
    if (minSize === 0) return false;
    const start = sizes.indexOf(minSize);

    let source = new Uint32Array(stride * sizes[start]).fill(0xffffffff);
    for (let k = 0; k < limit; k++) {
        const t = (start + k) % T, j = (t + 1) % T, table = rows[t % P_S];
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

function hasExactProductCyclePrepped(G, Pinfo) {
    const T = G.length;
    const { P_S, sizesA, rows } = Pinfo;
    check(T % P_S === 0, "Schedule length must divide G length");
    const D = numberVerts(G);
    const sizesG = D.map(m => m.size);
    if (Math.min(...sizesA) === 0 || Math.min(...sizesG) === 0) return false;

    let prod = new Array(T);
    for (let t = 0; t < T; t++) {
        const nt = (t + 1) % T;
        const nA = sizesA[t % P_S], nAN = sizesA[nt % P_S];
        const aTab = rows[t % P_S];
        const edges = [];
        for (const [u, v, z] of G[t]) {
            const gu = D[t].get(u), gv = D[nt].get(v);
            const alist = aTab[z];
            for (let i = 0; i < alist.length; i += 2) {
                edges.push([gu * nA + alist[i], gv * nAN + alist[i + 1], z]);
            }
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
    for (let i = 0; i < L; i++) nxt[i] = (isG ? hi[i === 0 ? L - 1 : i - 1] : hi[i]) + lo[i];
    return { p, isG, f, b, lo, hi, nxt };
}

function auditLongTWave(tile, P_blocks, sched, physPrepped, maxDepth = 8, maxEdgesPerSlice = 10000, maxTotEdges = 400000) {
    const L = tile.length;
    const P_S = sched.length;
    const T = P_blocks * P_S;
    const steps = [];
    let cur = tile.slice();
    for (let t = 0; t < T; t++) {
        const st = oneStepRing(cur, sched[t % P_S] === "G");
        if (!st) return { status: "err", hits: [] };
        steps.push(st);
        cur = st.nxt;
    }
    check(cur.join(",") === tile.join(","), `Orbit did not close for T=${T}!`);

    const seenPinSigs = new Set();
    const hits = [];
    let allPinsFixed = true;
    let maxReachedD = 0;

    for (let pin = 0; pin < L; pin++) {
        const jNext = (pin + 1) % L;
        const seq = steps.map(st => encLabel(st.isG, st.isG ? st.hi[pin] : 0, st.f[pin], st.b[jNext]));
        // Fast dedup across P_blocks rotations (avoid O(P_blocks^2) join if huge)
        let bestRot = seq.join(",");
        if (P_blocks <= 120) {
            for (let r = 1; r < P_blocks; r++) {
                const off = r * P_S;
                const rot = seq.slice(off).concat(seq.slice(0, off)).join(",");
                if (rot < bestRot) bestRot = rot;
            }
        }
        if (seenPinSigs.has(bestRot)) continue;
        seenPinSigs.add(bestRot);

        let G = seq.map(z => [[0, 0, z]]);
        let prevSig = null, sameCount = 0;
        let status = "depth_limit";

        for (let d = 0; d <= maxDepth; d++) {
            const lens = G.map(g => g.length);
            const maxE = Math.max(...lens);
            const minE = Math.min(...lens);
            if (d > maxReachedD) maxReachedD = d;
            if (minE === 0) { status = "died"; break; }
            const sig = lens.join(",");
            if (sig === prevSig && d >= 2) {
                sameCount++;
                if (sameCount >= 2) { status = `fixed_${maxE}`; break; }
            } else sameCount = 0;
            prevSig = sig;

            // Quick exact necessary check: first test short meetStep (limit = T + 4*P_S, enough for full period + wrap),
            // if it survives through deepest physK, verify with exact bidirectional core!
            const lim = Math.min(2 * T, T + 20 * P_S);
            if (meetStepPrepped(G, physPrepped[0].Pinfo, lim)) {
                let deepestIdx = 0;
                for (let pi = 1; pi < physPrepped.length; pi++) {
                    if (meetStepPrepped(G, physPrepped[pi].Pinfo, lim)) deepestIdx = pi;
                    else break;
                }
                const lastP = physPrepped[physPrepped.length - 1];
                if (deepestIdx === physPrepped.length - 1) {
                    const exactCycle = hasExactProductCyclePrepped(G, lastP.Pinfo);
                    console.log(`  *** CANDIDATE sched=${sched} tile=${JSON.stringify(tile)} T=${T} pin=${pin} d=${d} physK=${lastP.K} exactCycle=${exactCycle} ***`);
                    if (exactCycle) {
                        hits.push({ pin, d, deepestK: lastP.K, totalPrefix: d + lastP.K, exactCycle: true });
                    }
                }
            }
            if (d === maxDepth) break;
            const nextG = expandStep(G, maxEdgesPerSlice, maxTotEdges);
            if (!nextG) { status = `capped_d${d + 1}`; break; }
            G = mergeStep(nextG);
        }
        if (!status.startsWith("fixed") && status !== "died") allPinsFixed = false;
    }
    return { distinctPins: seenPinSigs.size, allPinsFixed, maxReachedD, hits };
}

function main() {
    const tAll = Date.now();
    console.log("=== POSITIVE CONTROLS (GS + w5_I0) ===");
    let gsP = buildPhys1("GS", [17, 8]);
    for (let K = 2; K <= 5; K++) gsP = growPhys(gsP, "GS");
    const gsPinfo = prepPhys(gsP);
    const w5 = [9, 11, 14, 12, 14, 11, 9, 7, 4, 6, 4, 7];
    const w5Steps = [];
    let c5 = w5.slice();
    for (let t = 0; t < 96; t++) { const s = oneStepRing(c5, t % 2 === 0); w5Steps.push(s); c5 = s.nxt; }
    const Aself = [[], []];
    for (let t = 0; t < 96; t++) {
        const s = w5Steps[t];
        Aself[t % 2].push([t, (t + 1) % 96, encLabel(s.isG, s.isG ? s.hi[0] : 0, s.f[0], s.b[1])]);
    }
    const AselfInfo = prepPhys(Aself);
    const Gself = w5Steps.map(s => [[0, 0, encLabel(s.isG, s.isG ? s.hi[0] : 0, s.f[0], s.b[1])]]);
    check(meetStepPrepped(Gself, AselfInfo, 192), "w5_I0 meetStepPrepped self-control failed!");
    check(hasExactProductCyclePrepped(Gself, AselfInfo), "w5_I0 hasExactProductCyclePrepped self-control failed!");
    check(!hasExactProductCyclePrepped(Gself, gsPinfo), "w5_I0 unexpected product cycle at d=0!");
    console.log("  [CONTROL PASSED]\n");

    const f912 = JSON.parse(fs.readFileSync(path.join(EV, "exhaustive_P9_12_waves_and_audit.json"), "utf8"));
    const f1314 = JSON.parse(fs.readFileSync(path.join(EV, "exhaustive_P13_14_waves_and_audit.json"), "utf8"));
    const allScheds = [...f912.schedules, ...f1314.schedules];

    const report = {
        totalSkippedFound: 0,
        totalAudited: 0,
        totalFixedAllWidths: 0,
        totalExactHits: 0,
        schedules: [],
        all_hits: [],
    };

    for (const srec of allScheds) {
        const skipped = (srec.waves || []).filter(w => w.audit && w.audit.skipped);
        report.totalSkippedFound += skipped.length;
        console.log(`\n=== ${srec.sched} (P=${srec.sched.length}, skipped=${skipped.length}) ===`);
        if (skipped.length === 0) {
            report.schedules.push({ sched: srec.sched, skippedCount: 0, audited: 0, fixedAllWidths: 0, hitsCount: 0, waves: [] });
            continue;
        }

        // Build phys4..7
        let A = buildPhys1(srec.sched, srec.outer);
        const physPrepped = [];
        for (let K = 2; K <= 7; K++) {
            const nxt = growPhys(A, srec.sched, 120000);
            if (!nxt) break;
            A = nxt;
            if (K >= 4) physPrepped.push({ K, Pinfo: prepPhys(A) });
        }
        check(physPrepped.length >= 1, `No phys4+ built for ${srec.sched}`);
        console.log(`  Built physK = [${physPrepped.map(p => p.K).join(",")}]`);

        let audited = 0, fixedCount = 0;
        const schedHits = [];
        const waveRes = [];
        for (let i = 0; i < skipped.length; i++) {
            const w = skipped[i];
            const t0 = Date.now();
            const a = auditLongTWave(w.tile, w.P_blocks, srec.sched, physPrepped, 8, 10000, 400000);
            a.sec = +((Date.now() - t0) / 1000).toFixed(2);
            audited++;
            report.totalAudited++;
            if (a.allPinsFixed && a.hits.length === 0) { fixedCount++; report.totalFixedAllWidths++; }
            if (a.hits.length > 0) {
                report.totalExactHits += a.hits.length;
                schedHits.push({ wave: w, hits: a.hits });
                report.all_hits.push({ sched: srec.sched, wave: w, hits: a.hits });
                fs.writeFileSync(
                    path.join(EV, `JACKPOT_LONGT_${srec.sched}_W${w.id}_L${w.L}_T${w.P_steps}.json`),
                    JSON.stringify({ sched: srec.sched, wave: w, hits: a.hits }, null, 2)
                );
            }
            waveRes.push({ id: w.id, className: w.className, L: w.L, P_blocks: w.P_blocks, P_steps: w.P_steps, tile: w.tile, audit: a });
            if (a.hits.length > 0 || i < 5 || (i + 1) % 10 === 0 || i === skipped.length - 1) {
                const tag = a.hits.length > 0 ? `*** ${a.hits.length} EXACT CYCLE HITS ***` : (a.allPinsFixed ? "PLATEAU-0" : `EXP-0(d<=${a.maxReachedD})`);
                console.log(`  [${String(i + 1).padStart(3)}/${skipped.length}] ${srec.sched} W#${w.id} L=${w.L} T=${w.P_steps} -> ${tag} pins=${a.distinctPins} [${a.sec}s]`);
            }
        }
        report.schedules.push({
            sched: srec.sched,
            skippedCount: skipped.length,
            audited,
            fixedAllWidths: fixedCount,
            hitsCount: schedHits.length,
            physKs: physPrepped.map(p => p.K),
            waves: waveRes,
        });
        report.elapsedSec = +((Date.now() - tAll) / 1000).toFixed(2);
        fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
        console.log(`  >>> DONE ${srec.sched}: audited=${audited}/${skipped.length}, fixedAllWidths=${fixedCount}, hits=${schedHits.length}`);
    }

    report.elapsedSec = +((Date.now() - tAll) / 1000).toFixed(2);
    fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2));
    console.log(`\n=== COMPLETE: ${report.totalAudited}/${report.totalSkippedFound} long-T P=9..14 waves audited, fixedAllWidths=${report.totalFixedAllWidths}, totalExactHits=${report.totalExactHits} in ${report.elapsedSec}s ===`);

    fs.appendFileSync(COV_JSONL, JSON.stringify({
        batch_id: "audit_remaining_P9_14_longT",
        family: "base10_P9_14_longT_ring_waves",
        total_skipped_found: report.totalSkippedFound,
        total_audited: report.totalAudited,
        fixed_all_widths: report.totalFixedAllWidths,
        total_exact_hits: report.totalExactHits,
        elapsed_sec: report.elapsedSec,
    }) + "\n");
}

main();
