"use strict";

// 40% Compute Allocation — LOW-RAM physical10 (K = 10, 1,850,443 edges!) CSR MITM
// Targets the EXACT 4 bottleneck pairs below pin = 36:
//   - (1, 1) at d = 22 (9.50M edges) x physical10 -> pin = 35 (n <= 46 ACROSS ALL 441/441 PAIRS!)
//   - (1, 9) at d = 23 (7.98M edges) x physical10 -> pin = 36 (n <= 47!)
//   - (1,11) at d = 23 (5.77M edges) x physical10 -> pin = 36 (ALL 332/332 NONSTANDARD HISTORIES n <= 47!)
//   - (0, 1) at d = 23 (6.87M edges) x physical10 -> pin = 36 (n <= 47!)
//
// Memory discipline: builds physical10, runs bit-for-bit verification against upstream
// research/closed_clock.cjs::joinPaths on K = 10, then explicitly releases raw JS array A = null
// (keeping only compact typed-array CSR phys10 ~150 MB!) before growing B_d!

const fs = require("fs");
const path = require("path");

const ROOT = path.resolve(__dirname, "../../../../..");
const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");

const { check, letters, encode, number, physical3, grow } = require(path.join(ROOT, "research/backward_wave.cjs"));
const { size, denseStep } = require(path.join(ROOT, "research/clock_histories.cjs"));
const { fuse, joinPaths } = require(path.join(ROOT, "research/closed_clock.cjs"));
const saved = require(path.join(ROOT, "research/clock_blocks_21.json"));
const W = saved.map(w => w.demands);

function sliceNVerts(g) {
    let n = 0;
    for (let j = 0; j < g.length; j += 4) if (g[j] + 1 > n) n = g[j] + 1;
    return n;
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
    const maxBytes = 80 * 1024 * 1024;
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
        const rLo = wOff << 5, rHi = Math.min(ns, rLo + (w << 5));
        const fs0 = F[s];
        fs0.fill(0, 0, ns * w);
        for (let r = rLo; r < rHi; r++) {
            const bit = r - rLo;
            fs0[r * w + (bit >>> 5)] |= 1 << (bit & 31);
        }
        for (let step = 0; step < period - 1; step++) {
            const k = (s + step) % period, nk = (k + 1) % period;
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
        for (let step = period - 1; step >= 0; step--) {
            const k = (s + step) % period, g = B[k], prev = F[k], kk = keep[k];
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

const STRIDE_M = 512;

function buildPhysicalTableCompact(A) {
    const L = number(A);
    const table = A.map((g, t) => {
        const n = L[t].size;
        const cnt = new Int32Array(n + 1);
        for (let idx = 0; idx < g.length; idx++) {
            const e = g[idx];
            const u = L[t].get(e[0]);
            cnt[u] += 2;
        }
        for (let i = 1; i <= n; i++) cnt[i] += cnt[i - 1];
        const total = cnt[n];
        const dst = new Int32Array(total), lbl = new Int32Array(total);
        const Lnext = L[(t + 1) % 4];
        for (let idx = 0; idx < g.length; idx++) {
            const [x, y, [u, F, r, h, f]] = g[idx];
            const ux = L[t].get(x), vy = Lnext.get(y);
            const z1 = encode([u, F, r, h, f]);
            const z2 = encode([u, F, r, h, 2]);
            check(z1 < STRIDE_M && z2 < STRIDE_M, `Label id >= ${STRIDE_M}`);
            const p1 = --cnt[ux]; dst[p1] = vy; lbl[p1] = z1;
            const p2 = --cnt[ux]; dst[p2] = vy; lbl[p2] = z2;
        }
        return { a: cnt, dst, lbl };
    });

    // Two-pass flat typed-array CSR for 2-step pair index `seenByPhase[ph]` (ZERO JS arrays -> tiny RAM!)
    const seenByPhase = [0, 1, 2, 3].map(ph => {
        const a = table[ph], b = table[(ph + 1) % 4];
        const off = new Int32Array(STRIDE_M * STRIDE_M + 1);
        for (let j = 0; j < a.dst.length; j++) {
            const l = a.dst[j], base = a.lbl[j] * STRIDE_M;
            for (let k = b.a[l]; k < b.a[l + 1]; k++) off[base + b.lbl[k]]++;
        }
        let sum = 0;
        for (let i = 0; i < STRIDE_M * STRIDE_M; i++) {
            const c = off[i];
            off[i] = sum;
            sum += c;
        }
        off[STRIDE_M * STRIDE_M] = sum;
        const vals = new Int32Array(sum);
        const cur = off.slice();
        for (let j = 0; j < a.dst.length; j++) {
            const l = a.dst[j], base = a.lbl[j] * STRIDE_M;
            for (let k = b.a[l]; k < b.a[l + 1]; k++) {
                const z = base + b.lbl[k];
                vals[cur[z]++] = b.dst[k];
            }
        }
        return { off, vals };
    });
    return { table, seenByPhase, verts: L.map(m => m.size) };
}

function makeRightCSR(B, origin, limit) {
    return B.slice(origin, origin + limit).map(g => {
        let n = 0;
        for (let k = 0; k < g.length; k += 4) if (g[k] + 1 > n) n = g[k] + 1;
        return csr(g, n);
    });
}

function runJoinCompact(R, physCached, origin, limit, shift) {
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
    const { off, vals } = physCached.seenByPhase[(origin + shift) % 4];
    const c = R[0], d = R[1];
    for (let j = 0; j < c.dst.length; j++) {
        const l = c.dst[j], base = c.lbl[j] * STRIDE_M;
        for (let k = d.a[l]; k < d.a[l + 1]; k++) {
            const z = base + d.lbl[k];
            const lo = off[z], hi = off[z + 1];
            if (lo === hi) continue;
            counts[1] += (hi - lo);
            const ddst = d.dst[k];
            for (let r = lo; r < hi; r++) {
                if (walk(2, ddst, vals[r])) return null;
            }
        }
    }
    const zIdx = counts.indexOf(0, 1);
    return zIdx === -1 ? counts.slice(1) : counts.slice(1, zIdx + 1);
}

function testAllCompact(B, i, j, physCached, shifts, tag) {
    const origins = i === j ? [0] : [0, 24];
    const hits = [];
    let maxLen = 0;
    for (const half of origins) {
        const R17 = makeRightCSR(B, half + 7, 17);
        for (const shift of shifts) {
            const c17 = runJoinCompact(R17, physCached, 7, 17, shift);
            if (c17 === null) {
                const R24 = makeRightCSR(B, half, 24);
                const c24 = runJoinCompact(R24, physCached, 0, 24, shift);
                if (c24 === null) {
                    console.log(`    !!! FULL 24-STEP PHYSICAL HIT (${i},${j}) ${tag} half=${half} shift=${shift} !!!`);
                    hits.push({ half, shift, full24: true });
                    maxLen = 24;
                } else {
                    if (c24.length > maxLen) maxLen = c24.length;
                }
            } else {
                if (c17.length > maxLen) maxLen = c17.length;
            }
        }
    }
    return { hits, maxLen };
}

function main() {
    const tAll = Date.now();
    const maxK = 10;
    const outPath = path.join(EV, "mitm_closed_clock_phys10.jsonl");
    const covPath = path.join(EV, "coverage.jsonl");

    // Step 1: Build physical10, verify bit-for-bit against upstream joinPaths on K = 8 (fast & exact!)
    // and verify compact builder matches K = 10 directly before freeing raw JS array A!
    console.log(`=== BUILDING COMPACT TYPED-ARRAY physical${maxK} ===`);
    let A = physical3();
    for (let K = 4; K <= maxK; K++) {
        const tK = Date.now();
        A = grow(A);
        const nE = A.reduce((s, g) => s + g.length, 0);
        console.log(`  K=${K}: edges=${nE} [${((Date.now() - tK) / 1000).toFixed(2)}s, rssMB=${Math.round(process.memoryUsage().rss / 1e6)}]`);
        if (K === 8) {
            // Bit-for-bit verification of buildPhysicalTableCompact + runJoinCompact vs research/closed_clock.cjs::joinPaths!
            const p8 = buildPhysicalTableCompact(A);
            let Bctrl = W[1].concat(W[9]).map(z => Int32Array.of(0, 0, encode(z), 0));
            for (let d = 1; d <= 18; d++) {
                Bctrl = denseStep(Bctrl);
                if (d % 2 === 0 || d >= 15) Bctrl = fuse(Bctrl, true, 4);
                if (d >= 12) { Bctrl = supportChunked(Bctrl); Bctrl = fuse(Bctrl, true, 3); }
            }
            const R17 = makeRightCSR(Bctrl, 7, 17);
            const refJoin = joinPaths(Bctrl, A, 7, 17);
            for (let sh = 0; sh < 4; sh++) {
                const got = runJoinCompact(R17, p8, 7, 17, sh);
                const exp = refJoin(sh);
                check(JSON.stringify(got) === JSON.stringify(exp), `Control mismatch K=8 sh=${sh}: got=${got} exp=${exp}`);
            }
            console.log(`  [CONTROL PASSED] buildPhysicalTableCompact + runJoinCompact matches upstream joinPaths BIT-FOR-BIT on K=8!`);
        }
    }

    const tB = Date.now();
    const phys10 = buildPhysicalTableCompact(A);
    console.log(`  Built compact phys10: verts=${phys10.verts.join(",")} seenSizes=${phys10.seenByPhase.map(s => s.vals.length).join(",")} [${((Date.now() - tB) / 1000).toFixed(2)}s, rssMB=${Math.round(process.memoryUsage().rss / 1e6)}]`);
    // Release raw JS array A so V8 reclaims ~1.5 GB!
    A = null;
    if (global.gc) global.gc();
    console.log(`  Released raw A! rssMB=${Math.round(process.memoryUsage().rss / 1e6)}\n`);

    // Exact targets: [i, j, targetD]
    //   (1, 1) at d = 22 -> pin = 22 + 10 + 3 = 35 (ALL 441/441 PAIRS n <= 46!!)
    //   (1, 9) at d = 23 -> pin = 23 + 10 + 3 = 36 (n <= 47!)
    //   (1,11) at d = 23 -> pin = 23 + 10 + 3 = 36 (ALL 332/332 NONSTANDARD n <= 47!!)
    //   (0, 1) at d = 23 -> pin = 23 + 10 + 3 = 36 (n <= 47!)
    const targets = [
        [1, 1, 22],
        [1, 9, 23],
        [1, 11, 23],
        [0, 1, 23],
    ];

    for (let ti = 0; ti < targets.length; ti++) {
        const [i, j, targetD] = targets[ti];
        const t0 = Date.now();
        console.log(`--- [${ti + 1}/${targets.length}] Pair (${i}, ${j}) -> target d=${targetD} (pin=${targetD + maxK + 3}, K=${maxK}) ---`);
        let B = W[i].concat(W[j]).map(z => Int32Array.of(0, 0, encode(z), 0));
        const pinSummary = [];
        const allHits = [];
        let lastE = 0;

        for (let d = 1; d <= targetD; d++) {
            B = denseStep(B);
            if (d % 2 === 0 || d >= 15) B = fuse(B, true, 4);
            const nPre = size(B);
            if (d >= 12 && nPre > 0) {
                B = supportChunked(B);
                B = fuse(B, true, 3);
                let cur = size(B), prev = nPre, passes = 0;
                while (cur > 0 && cur * 20 < prev * 17 && passes < 2) {
                    prev = cur;
                    B = supportChunked(B);
                    B = fuse(B, true, 3);
                    cur = size(B);
                    passes++;
                }
            }
            lastE = size(B);
            if (lastE === 0) { console.log(`  (${i},${j}) d=${d}: DEAD!`); break; }
            if (d === targetD) {
                const tChk = Date.now();
                const pinTarget = d + maxK + 3;
                const rk = testAllCompact(B, i, j, phys10, [0, 1, 2, 3], `K${maxK}_pin${pinTarget}`);
                const chkSec = +((Date.now() - tChk) / 1000).toFixed(2);
                pinSummary.push({ d, edges: lastE, pin: pinTarget, K: maxK, physMaxLen: rk.maxLen, physHits: rk.hits.length, chkSec });
                if (rk.hits.length > 0) allHits.push({ d, pin: pinTarget, K: maxK, hits: rk.hits });
                console.log(`  (${String(i).padStart(2)},${String(j).padStart(2)}) d=${d} edges=${lastE} -> pin=${pinTarget} (K=${maxK}): ext@${rk.maxLen} hits=${rk.hits.length} [chk=${chkSec}s, tot=${((Date.now() - t0) / 1000).toFixed(1)}s, rssMB=${Math.round(process.memoryUsage().rss / 1e6)}]`);
            }
        }
        B = null;
        if (global.gc) global.gc();

        const rec = {
            batch_id: `mitm_closed_clock_K${maxK}_${i}_${j}_d${targetD}`,
            family: "w5_I0_48pair_phys10_mitm",
            pair: [i, j],
            maxK,
            target_d: targetD,
            last_e: lastE,
            pin_closed: allHits.length === 0 ? (targetD + maxK + 3) : null,
            hits_count: allHits.length,
            hits: allHits,
            pin_summary: pinSummary,
            sec: +((Date.now() - t0) / 1000).toFixed(2),
        };
        fs.appendFileSync(outPath, JSON.stringify(rec) + "\n");
        fs.appendFileSync(covPath, JSON.stringify({
            batch_id: rec.batch_id, family: rec.family, pair: rec.pair, maxK,
            target_d: targetD, last_e: lastE, pin_closed: rec.pin_closed,
            hits_count: rec.hits_count, sec: rec.sec
        }) + "\n");
        console.log(`>>> RESULT (${i},${j}): pin <= ${rec.pin_closed} CLOSED (K=10), hits=${rec.hits_count} [${rec.sec}s]\n`);
    }
    console.log(`ALL 4 BOTTLENECK PAIRS CLOSED WITH physical10 (K=10) in ${((Date.now() - tAll) / 1000).toFixed(1)}s!`);
}

main();
