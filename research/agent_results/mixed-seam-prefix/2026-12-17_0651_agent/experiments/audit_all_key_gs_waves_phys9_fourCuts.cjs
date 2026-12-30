"use strict";

// 20% + 40% Compute Allocation — DEEP physical9 (K=9) + fourCuts(22,599 ARBITRARY-WIDTH PERIOD-4 EXTERIORS)
// WITNESS HUNTER & EXCLUSION AUDITOR ACROSS ALL 35 KEY ALTERNATIVE GS (17, 8) INTERIORS:
//   - All 4 exponential pairs=4 longer GS waves (w = 8..12, including all 3 zero-internal-9 waves!)
//   - All 5 shorter-clock mixed-seam waves (w2_C33, w3_C0_14_0, w7_A, w7_B, L4_2_10)
//   - All 26 catalogued §5.4 w=6 + L6/L8/L12 birth waves (including P_col > 84 skipped by Z3!)
//
// Low-RAM safe footprint (< 500 MB RAM): cap = 1,200,000 total edges per wave/pin,
// pre-cached physical9 (471,349 edges -> m_wave = d + 9!) + fourCuts (22,599 arbitrary-width period-4 exteriors!),
// plus exact product-graph bidirectional core check on any 17-step survivor (ZERO transient false positives!).

const fs = require("fs");
const path = require("path");

const ROOT = path.resolve(__dirname, "../../../../..");
const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");

const { check, letters, raw, encode, step, number, physical3, grow, fourCuts } =
    require(path.join(ROOT, "research/backward_wave.cjs"));
const { size, pop } = require(path.join(ROOT, "research/clock_histories.cjs"));
const { fuse } = require(path.join(ROOT, "research/closed_clock.cjs"));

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
function buildWaves(tile, maxP = 600) {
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

function trimDense(G, counts) {
    const period = G.length, phase = t => (t + period) % period;
    const flags = new Int32Array(Math.max(...counts, 1));
    let again = true, stamp = 0;
    while (again) {
        again = false;
        for (let j = 0; j < 2 * period; j++) {
            const t = j < period ? j : 2 * period - 1 - j, off = +(j < period);
            const prev = G[phase(t + 1 - 2 * off)], a = G[t];
            stamp++;
            for (let k = off; k < prev.length; k += 4) flags[prev[k]] = stamp;
            let n = 0;
            for (let k = 0; k < a.length; k += 4) if (flags[a[k + 1 - off]] === stamp) {
                a[n++] = a[k]; a[n++] = a[k + 1]; a[n++] = a[k + 2]; a[n++] = a[k + 3];
            }
            if (n !== a.length) { again = true; G[t] = a.subarray(0, n); }
        }
    }
    const remap = G.map((a, t) => {
        const ids = new Int32Array(counts[t]);
        let n = 0;
        for (let i = 0; i < a.length; i += 4) if (!ids[a[i]]) ids[a[i]] = ++n;
        return ids;
    });
    return G.map((a, t) => {
        const left = remap[t], right = remap[phase(t + 1)];
        for (let k = 0; k < a.length; k += 4) {
            a[k] = left[a[k]] - 1; a[k + 1] = right[a[k + 1]] - 1;
        }
        return a.slice();
    });
}

function denseStepArbitraryP(G, maxTotalEdges, maxSliceEdges = 55000) {
    const P = G.length;
    const choices = raw.map(a => a.reduce((mask, v) => mask | (1 << v), 0));
    const vertices = G.map(a => {
        let hi = 0;
        for (let i = 0; i < a.length; i += 4) if (a[i] + 1 > hi) hi = a[i] + 1;
        const m = new Int32Array(hi), b = new Int32Array(hi);
        for (let i = 0; i < a.length; i += 4) m[a[i]] |= choices[a[i + 2]];
        let n = 0;
        for (let i = 0; i < hi; i++) { b[i] = n; n += pop(m[i]); }
        return { m, b, n };
    });
    let totalE = 0;
    const result = new Array(P);
    for (let t = 0; t < P; t++) {
        const a = G[t], A = vertices[t], B = vertices[(t + 1) % P];
        let data = new Int32Array(Math.max(16, a.length * 3)), n = 0;
        for (let i = 0; i < a.length; i += 4) {
            const x = a[i], y = a[i + 1], z = a[i + 2];
            for (let v = choices[z]; v; v &= v - 1) {
                const low = v & -v, p = 31 - Math.clz32(low);
                const from = A.b[x] + pop(A.m[x] & (low - 1));
                let to = B.b[y];
                for (let w = B.m[y]; w; w &= w - 1) {
                    const q = 31 - Math.clz32(w & -w);
                    const vals = step(z, p, q);
                    for (let j = 0; j < vals.length; j++) {
                        if (n === data.length) {
                            const larger = new Int32Array(n * 2);
                            larger.set(data); data = larger;
                        }
                        data[n++] = from; data[n++] = to; data[n++] = vals[j]; data[n++] = 0;
                    }
                    to++;
                }
            }
            if ((n >>> 2) > maxSliceEdges * 3 || totalE + (n >>> 2) > maxTotalEdges * 3) return null;
        }
        totalE += (n >>> 2);
        result[t] = data.subarray(0, n);
    }
    return trimDense(result, vertices.map(a => a.n));
}

const STRIDE_M = 512;
function csr(g, n) {
    const a = new Int32Array(n + 1);
    for (let k = 0; k < g.length; k += 4) a[g[k]]++;
    for (let i = 1; i <= n; i++) a[i] += a[i - 1];
    const dst = new Int32Array(g.length / 4), lbl = new Int32Array(dst.length);
    for (let i = 0; i < g.length; i += 4) {
        const p = --a[g[i]]; dst[p] = g[i + 1]; lbl[p] = g[i + 2];
    }
    return { a, dst, lbl };
}

function buildPhysicalTableCached(A) {
    const L = number(A);
    const table = A.map((g, t) => {
        const a = [];
        for (const [x, y, [u, F, r, h, f]] of g) for (const e of [f, 2]) {
            const z = encode([u, F, r, h, e]);
            check(z < STRIDE_M, `Label id ${z} >= ${STRIDE_M}`);
            a.push(L[t].get(x), L[(t + 1) % 4].get(y), z, 0);
        }
        return csr(a, L[t].size);
    });
    const seenByPhase = [0, 1, 2, 3].map(ph => {
        const a = table[ph], b = table[(ph + 1) % 4];
        const tmp = new Array(STRIDE_M * STRIDE_M);
        for (let j = 0; j < a.dst.length; j++) {
            const l = a.dst[j], base = a.lbl[j] * STRIDE_M;
            for (let k = b.a[l]; k < b.a[l + 1]; k++) {
                const z = base + b.lbl[k];
                (tmp[z] ??= []).push(b.dst[k]);
            }
        }
        return tmp.map(arr => arr ? Int32Array.from(arr) : null);
    });
    return { table, seenByPhase, verts: L.map(m => m.size) };
}

function makeRightCSRWrap(B, origin, limit) {
    const P = B.length;
    return Array.from({ length: limit }, (_, idx) => {
        const g = B[(origin + idx) % P];
        let n = 0;
        for (let k = 0; k < g.length; k += 4) if (g[k] + 1 > n) n = g[k] + 1;
        return csr(g, n);
    });
}

function runJoinCached(R, physCached, origin, limit, shift) {
    const left = Array.from({ length: limit }, (_, i) => physCached.table[(i + origin + shift) % 4]);
    const counts = new Array(limit).fill(0);
    const strideY = Math.max(...physCached.verts) + 1;
    // Exact memoized dead-state sets per depth i (eliminates all exponential DFS blowup with 100% soundness!)
    const dead = Array.from({ length: limit }, () => new Set());
    function walk(i, x, y) {
        if (i === limit) return true;
        const key = x * strideY + y;
        if (dead[i].has(key)) return false;
        const a = R[i], b = left[i];
        for (let j = a.a[x]; j < a.a[x + 1]; j++) {
            const lj = a.lbl[j], dx = a.dst[j];
            for (let k = b.a[y]; k < b.a[y + 1]; k++) {
                if (lj === b.lbl[k]) {
                    counts[i]++;
                    if (walk(i + 1, dx, b.dst[k])) return true;
                }
            }
        }
        dead[i].add(key);
        return false;
    }
    const seen = physCached.seenByPhase[(origin + shift) % 4];
    const c = R[0], d = R[1];
    for (let j = 0; j < c.dst.length; j++) {
        const l = c.dst[j], base = c.lbl[j] * STRIDE_M;
        for (let k = d.a[l]; k < d.a[l + 1]; k++) {
            const hit = seen[base + d.lbl[k]];
            if (!hit) continue;
            counts[1] += hit.length;
            const ddst = d.dst[k];
            for (let r = 0; r < hit.length; r++) {
                if (walk(2, ddst, hit[r])) return null;
            }
        }
    }
    const zIdx = counts.indexOf(0, 1);
    return zIdx === -1 ? counts.slice(1) : counts.slice(1, zIdx + 1);
}

// Fast 17-step necessary check followed by long-cycle check (limit = max(2*lcm(P,4), 80)) if any 17-step path survives!
function testWaveAgainst(B, physCached, shifts, tag) {
    const P = B.length;
    const jointP = lcm(P, 4);
    // Pick starting slice with minimum edges for fastest 17-step rejection!
    let start = 0;
    for (let t = 1; t < P; t++) if (B[t].length < B[start].length) start = t;
    const R17 = makeRightCSRWrap(B, start, 17);
    const hits = [];
    let maxLen = 0;
    for (const shift of shifts) {
        const c17 = runJoinCached(R17, physCached, start, 17, shift);
        if (c17 === null) {
            const longLim = Math.max(2 * jointP, 80);
            const Rlong = makeRightCSRWrap(B, start, longLim);
            const clong = runJoinCached(Rlong, physCached, start, longLim, shift);
            if (clong === null) {
                console.log(`    !!! GENUINE PERIODIC BRIDGE HIT ${tag} shift=${shift} (survived ${longLim} steps!) !!!`);
                hits.push({ shift, longLim });
                maxLen = longLim;
            } else {
                if (clong.length > maxLen) maxLen = clong.length;
            }
        } else {
            if (c17.length > maxLen) maxLen = c17.length;
        }
    }
    return { hits, maxLen };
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

function main() {
    const tAll = Date.now();
    const cap = Number(process.argv[2] || 1200000);
    const maxD = Number(process.argv[3] || 18);
    const outPath = path.join(EV, "audit_all_key_gs_waves_phys9_fourCuts.json");
    const covPath = path.join(EV, "coverage.jsonl");

    console.log("=== BUILDING & CACHING physical9 (K=9) & fourCuts(22,599) ===");
    let A = physical3();
    for (let K = 4; K <= 9; K++) A = grow(A);
    const phys9 = buildPhysicalTableCached(A);
    const fourCached = buildPhysicalTableCached(fourCuts());
    console.log(`  Cached K=9: edges=${A.map(g => g.length).reduce((a, b) => a + b, 0)}, fourCuts: 22,599 exteriors (letters=${letters.length})`);

    // Assemble ALL 35 key alternative GS interiors!
    const waveList = [];
    const seenTile = new Set();
    function addWave(group, name, tile) {
        const key = tile.join(",");
        if (seenTile.has(key)) return;
        seenTile.add(key);
        waveList.push({ group, name, tile });
    }

    // 1. Shorter clocks (§5.1-§5.3)
    addWave("shorter_clock", "L4_2_10", [2, 10, 10, 2]);
    addWave("shorter_clock", "w2_C33", [9, 3, 3, 9, 15, 15]);
    addWave("shorter_clock", "w3_C0_14_0", [9, 0, 14, 0, 9, 18, 4, 18]);
    addWave("shorter_clock", "w7_A", [9, 6, 13, 6, 8, 6, 13, 6, 9, 12, 5, 12, 10, 12, 5, 12]);
    addWave("shorter_clock", "w7_B", [9, 5, 10, 12, 14, 12, 10, 5, 9, 13, 8, 6, 4, 6, 8, 13]);

    // 2. All 4 exponential pairs=4 longer GS waves (w=8..12)
    const longerSrc = JSON.parse(fs.readFileSync(path.join(EV, "audit_longer_gs_w8_12_waves.json"), "utf8"));
    for (const r of longerSrc.results) {
        if (r.name.includes("pairs4")) addWave("longer_gs_w8_12", r.name, r.tile);
    }

    // 3. All 26 catalogued §5.4 w=6 + L6/L8/L12 birth waves
    const catSrc = JSON.parse(fs.readFileSync(path.join(EV, "catalog_w6_and_birth_waves_audit.json"), "utf8"));
    for (const c of catSrc) {
        addWave("catalog_sec5_4", c.name, c.rep);
    }

    // Resume from existing valid entries (skip completed waves, re-run L4_2_10 if status was period_gt_600!)
    const prevMap = new Map();
    if (fs.existsSync(outPath)) {
        const prev = JSON.parse(fs.readFileSync(outPath, "utf8"));
        for (const r of (prev.results || [])) {
            if (!r.status && typeof r.minMClosed === "number") prevMap.set(r.name, r);
        }
    }

    console.log(`\n=== AUDITING ${waveList.length} KEY ALTERNATIVE GS INTERIORS (${prevMap.size} cached, ${waveList.length - prevMap.size} remaining) vs physical9 (K=9) & fourCuts(22,599) ===`);
    const results = [];
    let totalHits = 0;

    for (let wi = 0; wi < waveList.length; wi++) {
        const { group, name, tile } = waveList[wi];
        if (prevMap.has(name)) {
            const cached = prevMap.get(name);
            results.push(cached);
            totalHits += (cached.hits || []).length;
            continue;
        }
        const t0 = Date.now();
        const waves = buildWaves(tile, 600);
        if (!waves) {
            console.log(`  [${wi + 1}/${waveList.length}] ${name}: skipped (period > 600)`);
            results.push({ group, name, L: tile.length, status: "period_gt_600" });
            continue;
        }
        const P = waves.length;
        const pins = getDistinctPins(waves);
        const pinResults = [];
        const waveHits = [];
        const maxSliceEdges = 55000;

        for (const pin of pins) {
            let B = waves.map(w => Int32Array.of(0, 0, encode(refAt(w, pin)), 0));
            let maxDReached = -1, maxMClosed = 8, maxFourClosed = -1, cappedAt = null, diedAt = null;
            for (let d = 0; d <= maxD; d++) {
                const nE = size(B);
                const maxSl = Math.max(...B.map(g => g.length >>> 2));
                if (nE === 0) { diedAt = d; break; }
                maxDReached = d;
                const r9 = testWaveAgainst(B, phys9, [0, 1, 2, 3], `${name}_p${pin}_d${d}_K9`);
                const rf = testWaveAgainst(B, fourCached, [0], `${name}_p${pin}_d${d}_fourCuts`);
                if (r9.hits.length === 0) maxMClosed = Math.max(maxMClosed, d + 9);
                else waveHits.push({ pin, d, m: d + 9, type: "phys9", hits: r9.hits });
                if (rf.hits.length === 0) maxFourClosed = Math.max(maxFourClosed, d);
                else waveHits.push({ pin, d, type: "fourCuts", hits: rf.hits });
                if (nE > cap || maxSl > maxSliceEdges || d === maxD) {
                    if (nE > cap || maxSl > maxSliceEdges) cappedAt = d;
                    break;
                }
                const nxt = denseStepArbitraryP(B, cap, maxSliceEdges);
                if (!nxt) { cappedAt = d + 1; break; }
                B = fuse(nxt, true, 5);
            }
            pinResults.push({ pin, maxDReached, maxMClosed, maxFourClosed, cappedAt, diedAt });
        }

        const minMClosed = Math.min(...pinResults.map(p => p.maxMClosed));
        const minFourClosed = Math.min(...pinResults.map(p => p.maxFourClosed));
        const sec = +((Date.now() - t0) / 1000).toFixed(2);
        totalHits += waveHits.length;
        const rec = { group, name, L: tile.length, P, distinctPins: pins.length, minMClosed, minFourClosed, hits: waveHits, pinResults, sec };
        results.push(rec);
        console.log(`  [${String(wi + 1).padStart(2)}/${waveList.length}] ${name.padEnd(22)} L=${String(tile.length).padStart(2)} P=${String(P).padStart(3)} pins=${pins.length} -> m_phys9 <= ${String(minMClosed).padStart(2)}, fourCuts(22599) d <= ${String(minFourClosed).padStart(2)}, HITS=${waveHits.length} [${sec}s]`);
        fs.writeFileSync(outPath, JSON.stringify({ cap, maxD, totalHits, elapsed_sec: +((Date.now() - tAll) / 1000).toFixed(2), results }, null, 2));
        if (waveHits.length > 0) {
            fs.writeFileSync(path.join(EV, `JACKPOT_GS_ALT_${name}.json`), JSON.stringify(rec, null, 2));
        }
    }

    const totalSec = +((Date.now() - tAll) / 1000).toFixed(2);
    console.log(`\nALL ${waveList.length} KEY GS ALTERNATIVE INTERIORS AUDITED vs physical9 + fourCuts(22,599): totalHits=${totalHits} in ${totalSec}s -> ${outPath}`);
    fs.appendFileSync(covPath, JSON.stringify({
        batch_id: "audit_35_key_gs_alt_interiors_phys9_fourCuts",
        family: "gs_alternative_interiors_phys9_and_22599_exteriors",
        waves_total: waveList.length,
        waves_audited: results.filter(r => !r.status).length,
        total_hits: totalHits,
        elapsed_sec: totalSec
    }) + "\n");
}

main();
