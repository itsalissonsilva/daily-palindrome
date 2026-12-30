"use strict";

// 40% Compute Allocation — COMPLETELY UNRESTRICTED (ZERO PULSE, ZERO COMPLEMENT ASSUMPTIONS!)
// WAVE-PINNED w5_I0 BACKWARD AUTOMATON x physical9 (K=9) + fourCuts(22,599) MITM SWEEP!
//
// Starts from `seed(1)` (which covers ALL 6 odd pins directly AND contains `seed(0)` at d=1,
// covering ALL 6 even pins with -1 depth offset!).
// Uses exact UNNORMALIZED 48-step `denseStepUnnorm` (NO 18-q complement flip at t=23,47!)
// + `fuse(B, true)` + exact 48-step closed-walk `supportChunked(B)`!
//
// Controls verified BEFORE pushing past d = 18:
//   1. Exact edge count at d = 18 (pre-support) === 987,952 (matches research/backward_wave.cjs line 520!)
//   2. d = 18 x physical8 (K=8) === EMPTY for all 4 shifts (matches research/backward_wave.cjs!)
//   3. d = 18 x fourCuts(22,599) === EMPTY (matches research/backward_wave.cjs!)
//
// Then pushes d = 18, 19, 20, 21, 22... (up to cap) against:
//   - physical9 (K = 9, 471,349 edges) -> tests m_wave = d + 9 (odd pin) & d + 8 (even pin) for ALL 2^48 pulses!
//   - fourCuts() (ALL 22,599 arbitrary-width period-4 exteriors) -> tests ALL period-4 exteriors at gap d!

const fs = require("fs");
const path = require("path");

const ROOT = path.resolve(__dirname, "../../../../..");
const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");

const { check, letters, raw, encode, step, seed, number, physical3, grow, fourCuts } =
    require(path.join(ROOT, "research/backward_wave.cjs"));
const { size, pop } = require(path.join(ROOT, "research/clock_histories.cjs"));
const { fuse } = require(path.join(ROOT, "research/closed_clock.cjs"));

function sliceNVerts(g) {
    let n = 0;
    for (let j = 0; j < g.length; j += 4) if (g[j] + 1 > n) n = g[j] + 1;
    return n;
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
            check(a[k] >= 0 && a[k + 1] >= 0);
        }
        return a.slice();
    });
}

// EXACT UNNORMALIZED denseStep (NO 18-q complement flip at t=23, 47!)
function denseStepUnnorm(G) {
    check(G.length === 48);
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
    const result = G.map((a, t) => {
        const A = vertices[t], B = vertices[(t + 1) % 48];
        let data = new Int32Array(Math.max(16, a.length * 3)), n = 0;
        for (let i = 0; i < a.length; i += 4) {
            const x = a[i], y = a[i + 1], z = a[i + 2];
            for (let v = choices[z]; v; v &= v - 1) {
                const low = v & -v, p = 31 - Math.clz32(low);
                const from = A.b[x] + pop(A.m[x] & (low - 1));
                let to = B.b[y];
                for (let w = B.m[y]; w; w &= w - 1) {
                    const q = 31 - Math.clz32(w & -w);
                    const vals = step(z, p, q); // UNNORMALIZED: always q, never 18-q!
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
        }
        return data.subarray(0, n);
    });
    return trimDense(result, vertices.map(a => a.n));
}

function renumberDense(B) {
    const period = B.length;
    const N = B.map(sliceNVerts);
    const remaps = B.map((g, t) => {
        const ids = new Int32Array(N[t]);
        let n = 0;
        for (let i = 0; i < g.length; i += 4) if (!ids[g[i]]) ids[g[i]] = ++n;
        return ids;
    });
    return B.map((g, t) => {
        const left = remaps[t], right = remaps[(t + 1) % period];
        const out = new Int32Array(g.length);
        for (let k = 0; k < g.length; k += 4) {
            out[k] = left[g[k]] - 1;
            out[k + 1] = right[g[k + 1]] - 1;
            out[k + 2] = g[k + 2];
            out[k + 3] = g[k + 3];
        }
        return out;
    });
}

function supportChunked(B) {
    const period = B.length;
    const N = B.map(sliceNVerts);
    let s = 0;
    for (let t = 1; t < period; t++) if (N[t] < N[s]) s = t;
    const ns = N[s];
    if (ns === 0) return B;
    const totalW = (ns + 31) >>> 5;
    let sumN = 0;
    for (let t = 0; t < period; t++) sumN += N[t];
    const maxBytes = 100 * 1024 * 1024;
    const maxW = Math.max(1, Math.min(128, Math.floor(maxBytes / (Math.max(1, sumN) * 4))));
    const chunkW = Math.min(totalW, maxW);

    const keep = B.map(g => new Uint8Array(g.length >>> 2));
    const F = Array.from({ length: period }, (_, t) => new Uint32Array(N[t] * chunkW));
    let maxN = 0;
    for (let t = 0; t < period; t++) if (N[t] > maxN) maxN = N[t];
    let revCur = new Uint32Array(maxN * chunkW);
    let revNxt = new Uint32Array(maxN * chunkW);

    for (let wOff = 0; wOff < totalW; wOff += chunkW) {
        const w = Math.min(chunkW, totalW - wOff);
        const rLo = wOff << 5;
        const rHi = Math.min(ns, rLo + (w << 5));
        const fs0 = F[s];
        fs0.fill(0, 0, ns * w);
        for (let r = rLo; r < rHi; r++) {
            const bit = r - rLo;
            fs0[r * w + (bit >>> 5)] |= 1 << (bit & 31);
        }
        for (let st = 0; st < period - 1; st++) {
            const k = (s + st) % period, nk = (k + 1) % period;
            const g = B[k], prev = F[k], next = F[nk];
            next.fill(0, 0, N[nk] * w);
            for (let j = 0; j < g.length; j += 4) {
                const a = g[j] * w, b = g[j + 1] * w;
                for (let i = 0; i < w; i++) next[b + i] |= prev[a + i];
            }
        }
        revCur.fill(0, 0, ns * w);
        for (let r = rLo; r < rHi; r++) {
            const bit = r - rLo;
            revCur[r * w + (bit >>> 5)] |= 1 << (bit & 31);
        }
        for (let st = period - 1; st >= 0; st--) {
            const k = (s + st) % period, g = B[k], prev = F[k], kk = keep[k];
            revNxt.fill(0, 0, N[k] * w);
            for (let j = 0; j < g.length; j += 4) {
                const a = g[j] * w, b = g[j + 1] * w;
                let alive = 0;
                for (let i = 0; i < w; i++) {
                    const hit = revCur[b + i] & prev[a + i];
                    revNxt[a + i] |= hit;
                    alive |= hit;
                }
                if (alive) kk[j >>> 2] = 1;
            }
            const tmp = revCur; revCur = revNxt; revNxt = tmp;
        }
    }
    for (let t = 0; t < period; t++) {
        const g = B[t], kk = keep[t];
        let pos = 0;
        for (let j = 0; j < g.length; j += 4) {
            if (kk[j >>> 2]) {
                g[pos++] = g[j]; g[pos++] = g[j + 1]; g[pos++] = g[j + 2]; g[pos++] = g[j + 3];
            }
        }
        B[t] = g.subarray(0, pos);
    }
    return renumberDense(B);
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

function makeRightCSR(B, origin, limit) {
    return Array.from({ length: limit }, (_, idx) => {
        const g = B[(origin + idx) % 48];
        let n = 0;
        for (let k = 0; k < g.length; k += 4) if (g[k] + 1 > n) n = g[k] + 1;
        return csr(g, n);
    });
}

function runJoinCached(R, physCached, origin, limit, shift) {
    const left = Array.from({ length: limit }, (_, i) => physCached.table[(i + origin + shift) % 4]);
    const counts = new Array(limit).fill(0);
    function walk(i, x, y) {
        if (i === limit) return true;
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

// Test unnormalized period-48 B against physCached across all specified shifts!
// Uses fast 17-step window at origin=7 first; if ANY shift survives 17 steps, immediately verifies FULL 48-step window [0..48)!
function testUnnorm(B, physCached, shifts, tag) {
    const R17 = makeRightCSR(B, 7, 17);
    const hits = [];
    let maxLen = 0;
    for (const shift of shifts) {
        const c17 = runJoinCached(R17, physCached, 7, 17, shift);
        if (c17 === null) {
            const R48 = makeRightCSR(B, 0, 48);
            const c48 = runJoinCached(R48, physCached, 0, 48, shift);
            if (c48 === null) {
                console.log(`    !!! FULL 48-STEP UNRESTRICTED PHYSICAL HIT ${tag} shift=${shift} !!!`);
                hits.push({ shift, full48: true });
                maxLen = 48;
            } else {
                if (c48.length > maxLen) maxLen = c48.length;
            }
        } else {
            if (c17.length > maxLen) maxLen = c17.length;
        }
    }
    return { hits, maxLen };
}

function main() {
    const tAll = Date.now();
    const cap = Number(process.argv[2] || 5500000);
    const maxD = Number(process.argv[3] || 23);
    const outPath = path.join(EV, "unrestricted_wave_pinned_phys9.json");
    const covPath = path.join(EV, "coverage.jsonl");

    console.log("=== BUILDING & CACHING physical8, physical9 & fourCuts(22,599) ===");
    let A = physical3();
    let phys8 = null, phys9 = null;
    for (let K = 4; K <= 9; K++) {
        A = grow(A);
        if (K === 8) {
            phys8 = buildPhysicalTableCached(A);
            console.log(`  Cached K=8: edges=${A.map(g => g.length).reduce((a, b) => a + b, 0)}`);
        }
        if (K === 9) {
            phys9 = buildPhysicalTableCached(A);
            console.log(`  Cached K=9: edges=${A.map(g => g.length).reduce((a, b) => a + b, 0)}`);
        }
    }
    const fourCached = buildPhysicalTableCached(fourCuts());
    console.log(`  Cached fourCuts(): 22,599 arbitrary-width period-4 exteriors! (letters=${letters.length})`);

    // Build UNRESTRICTED seed(1) (all 2^48 pulse profiles, zero exterior/complement assumptions!)
    let B = seed(1).map(g => Int32Array.of(0, 0, g[0][2], 0));
    const records = [];

    console.log(`\n=== EVOLVING UNRESTRICTED seed(1) THROUGH d = 1..${maxD} (cap=${cap}) ===`);
    for (let d = 1; d <= maxD; d++) {
        const t0 = Date.now();
        B = denseStepUnnorm(B);
        B = fuse(B, true, 6);
        const ePreSup = size(B);

        if (d === 18) {
            // EXACT UPSTREAM CONTROL against research/backward_wave.cjs line 520!
            check(ePreSup === 987952, `d=18 pre-support edge count ${ePreSup} !== 987952 (upstream backward_wave.cjs)!`);
            const ctrl8 = testUnnorm(B, phys8, [0, 1, 2, 3], "CTRL_d18_K8");
            check(ctrl8.hits.length === 0, "d=18 K=8 control failed!");
            console.log(`  [CONTROL PASSED] d=18 pre-support edges === 987,952 (exact match to backward_wave.cjs!) and K=8 ext@${ctrl8.maxLen} hits=0!`);
        }

        // Apply exact 48-step closed-walk support pruning for d >= 18!
        if (d >= 18) {
            B = supportChunked(B);
            B = fuse(B, true, 4);
        }
        const ePost = size(B);
        const stepSec = +((Date.now() - t0) / 1000).toFixed(2);

        if (d < 18) {
            console.log(`  d=${String(d).padStart(2)} edges=${String(ePost).padStart(7)} [${stepSec}s]`);
            continue;
        }

        const tChk = Date.now();
        const r9 = testUnnorm(B, phys9, [0, 1, 2, 3], `d${d}_K9_mOdd${d + 9}_mEven${d + 8}`);
        const rf = testUnnorm(B, fourCached, [0], `d${d}_fourCuts`);
        const chkSec = +((Date.now() - tChk) / 1000).toFixed(2);

        const rec = {
            d,
            edges_pre_support: ePreSup,
            edges_post_support: ePost,
            m_wave_odd_pin: d + 9,
            m_wave_even_pin: d + 8,
            phys9_maxLen: r9.maxLen,
            phys9_hits: r9.hits,
            fourCuts_maxLen: rf.maxLen,
            fourCuts_hits: rf.hits,
            step_sec: stepSec,
            chk_sec: chkSec
        };
        records.push(rec);
        console.log(`  d=${String(d).padStart(2)} pre=${String(ePreSup).padStart(7)} post=${String(ePost).padStart(7)} -> m_wave(odd=${d + 9}, even=${d + 8}) K=9: ext@${r9.maxLen} hits=${r9.hits.length} | fourCuts(22599): ext@${rf.maxLen} hits=${rf.hits.length} [step=${stepSec}s, chk=${chkSec}s]`);

        fs.writeFileSync(outPath, JSON.stringify({ cap, maxD, records, elapsed_sec: +((Date.now() - tAll) / 1000).toFixed(2) }, null, 2));
        if (r9.hits.length > 0 || rf.hits.length > 0) {
            console.log("!!! UNRESTRICTED WAVE-PINNED HIT FOUND — STOPPING TO INSPECT !!!");
            break;
        }
        if (ePost > cap) {
            console.log(`  Hit cap=${cap} at d=${d} (post=${ePost})`);
            break;
        }
    }

    const totalSec = +((Date.now() - tAll) / 1000).toFixed(2);
    const maxClosedOdd = records.filter(r => r.phys9_hits.length === 0).reduce((m, r) => Math.max(m, r.m_wave_odd_pin), 26);
    const maxClosedEven = records.filter(r => r.phys9_hits.length === 0).reduce((m, r) => Math.max(m, r.m_wave_even_pin), 25);
    const maxClosedFour = records.filter(r => r.fourCuts_hits.length === 0).reduce((m, r) => Math.max(m, r.d), 18);
    console.log(`\nDONE UNRESTRICTED WAVE-PINNED w5_I0: m_wave_odd <= ${maxClosedOdd}, m_wave_even <= ${maxClosedEven}, fourCuts(22599) d <= ${maxClosedFour}, totalHits=${records.reduce((a, r) => a + r.phys9_hits.length + r.fourCuts_hits.length, 0)} in ${totalSec}s!`);

    fs.appendFileSync(covPath, JSON.stringify({
        batch_id: "unrestricted_wave_pinned_w5_I0_phys9_fourCuts",
        family: "w5_I0_unrestricted_all_2pow48_pulses",
        max_m_wave_odd_closed: maxClosedOdd,
        max_m_wave_even_closed: maxClosedEven,
        max_fourCuts_22599_d_closed: maxClosedFour,
        total_hits: records.reduce((a, r) => a + r.phys9_hits.length + r.fourCuts_hits.length, 0),
        elapsed_sec: totalSec
    }) + "\n");
}

main();
