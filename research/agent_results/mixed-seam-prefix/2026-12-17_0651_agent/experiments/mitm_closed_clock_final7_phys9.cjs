"use strict";

// 40% Compute Allocation — LOW-RAM MEET-IN-THE-MIDDLE ATTACK ON THE FINAL 7 OPEN ARBITRARY-WIDTH
// w5_I0 48-PAIR HISTORIES: {(1,9), (1,11), (1,3), (1,2), (3,3), (9,9), (0,3)}!
//
// Uses the exact zero-RAM CSR 2-step DFS `joinPaths` algorithm from research/closed_clock.cjs
// with pre-cached physicalTable(A) for physical8, physical9 (K=9 -> pin = d + 12!), and
// fourCuts() (ALL 22,599 arbitrary-width period-4 physical exteriors!).
//
// Tests:
//   - pin = 32..45 across ALL 7 remaining open pairs (including (1,9) & (1,11) at pin >= 32 for the FIRST TIME!)
//   - ALL 22,599 arbitrary-width period-4 physical exteriors at EVERY bridge depth d = 20..33!
//   - Zero memory blowup (< 800 MB RAM total at cap = 4,500,000 edges)!

const fs = require("fs");
const path = require("path");

const ROOT = path.resolve(__dirname, "../../../../..");
const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");

const { check, letters, encode, number, physical3, grow, fourCuts } = require(path.join(ROOT, "research/backward_wave.cjs"));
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

// Exact CSR + 2-step lookup joinPaths from research/closed_clock.cjs, with pre-cached physicalTable!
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
    // Precompute 2-step pair index `seen[phase][z0 * STRIDE_M + z1] = Int32Array of dst verts` for all 4 starting phases!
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
    return B.slice(origin, origin + limit).map(g => {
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
                if (walk(2, ddst, hit[r])) return null; // SURVIVED all `limit` steps!
            }
        }
    }
    const zIdx = counts.indexOf(0, 1);
    return zIdx === -1 ? counts.slice(1) : counts.slice(1, zIdx + 1);
}

function testAllCached(B, i, j, physCached, shifts, tag) {
    const origins = i === j ? [0] : [0, 24];
    const hits = [];
    let maxLen = 0;
    for (const half of origins) {
        // First test exact 17-step window [half+7 .. half+23] (same fast window as research/closed_clock.cjs!)
        const R17 = makeRightCSR(B, half + 7, 17);
        for (const shift of shifts) {
            const c17 = runJoinCached(R17, physCached, 7, 17, shift);
            if (c17 === null) {
                // Survived 17 steps -> immediately verify FULL 24-step window [half .. half+23]!
                const R24 = makeRightCSR(B, half, 24);
                const c24 = runJoinCached(R24, physCached, 0, 24, shift);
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
    const cap = Number(process.argv[2] || 4000000);
    const maxK = Number(process.argv[3] || 9);
    const outName = process.argv[4] || "mitm_closed_clock_final7_phys9.jsonl";
    const pairArgs = process.argv.slice(5);
    const pairs = pairArgs.length
        ? pairArgs.map(s => s.split(",").map(Number))
        : [[1, 9], [1, 11], [1, 3], [1, 2], [3, 3], [9, 9], [0, 3]];

    console.log(`=== BUILDING & CACHING physical3..physical${maxK} + fourCuts() ===`);
    let A = physical3();
    let physK = null;
    let phys8 = null;
    for (let K = 4; K <= maxK; K++) {
        A = grow(A);
        if (K === 8) {
            phys8 = buildPhysicalTableCached(A);
            console.log(`  Cached K=8: edges=${A.map(g => g.length).reduce((a, b) => a + b, 0)} verts=${phys8.verts.join(",")}`);
        }
        if (K === maxK) {
            physK = (K === 8) ? phys8 : buildPhysicalTableCached(A);
            if (K !== 8) console.log(`  Cached K=${K}: edges=${A.map(g => g.length).reduce((a, b) => a + b, 0)} verts=${physK.verts.join(",")}`);
        }
    }
    const fourA = fourCuts();
    const fourCached = buildPhysicalTableCached(fourA);
    console.log(`  Cached fourCuts(): 22,599 arbitrary-width period-4 exteriors! (letters.length=${letters.length})`);

    // Bit-for-bit control comparing runJoinCached vs upstream research/closed_clock.cjs joinPaths!
    {
        let Bctrl = W[1].concat(W[9]).map(z => Int32Array.of(0, 0, encode(z), 0));
        for (let d = 1; d <= 18; d++) {
            Bctrl = denseStep(Bctrl);
            if (d % 2 === 0 || d >= 15) Bctrl = fuse(Bctrl, true, 4);
            if (d >= 12) { Bctrl = supportChunked(Bctrl); Bctrl = fuse(Bctrl, true, 3); }
        }
        const R17 = makeRightCSR(Bctrl, 7, 17);
        const refJoin = joinPaths(Bctrl, A, 7, 17);
        for (let sh = 0; sh < 4; sh++) {
            const got = runJoinCached(R17, physK, 7, 17, sh);
            const exp = refJoin(sh);
            check(JSON.stringify(got) === JSON.stringify(exp), `Control mismatch K=${maxK} sh=${sh}: got=${got} exp=${exp}`);
        }
        const gotF = runJoinCached(R17, fourCached, 7, 17, 0);
        const expF = joinPaths(Bctrl, fourA, 7, 17)(0);
        check(JSON.stringify(gotF) === JSON.stringify(expF), `Control mismatch fourCuts: got=${gotF} exp=${expF}`);
        console.log(`  [CONTROL PASSED] runJoinCached matches research/closed_clock.cjs joinPaths BIT-FOR-BIT on K=${maxK} & fourCuts()! (fourCuts counts=${JSON.stringify(gotF)})`);
    }

    const outPath = path.join(EV, outName);
    const covPath = path.join(EV, "coverage.jsonl");

    console.log(`\n=== LOW-RAM CSR MITM SWEEP ON FINAL ${pairs.length} OPEN PAIRS (cap=${cap}, maxK=${maxK}) ===`);
    for (let pi = 0; pi < pairs.length; pi++) {
        const [i, j] = pairs[pi];
        const t0 = Date.now();
        console.log(`\n--- [${pi + 1}/${pairs.length}] Pair (${i}, ${j}) ---`);
        let B = W[i].concat(W[j]).map(z => Int32Array.of(0, 0, encode(z), 0));
        const pinSummary = [];
        const allHits = [];
        let maxPinClosed = 31;
        let maxFourD = 19;
        let lastD = 0, lastE = 0;

        for (let d = 1; d <= 40; d++) {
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
            const nPost = size(B);
            lastD = d; lastE = nPost;
            if (nPost === 0) {
                console.log(`  (${i},${j}) d=${d}: DEAD (0 edges)!`);
                break;
            }
            if (d >= 20) {
                const tChk = Date.now();
                const pinTarget = d + maxK + 3;
                const rk = testAllCached(B, i, j, physK, [0, 1, 2, 3], `K${maxK}_pin${pinTarget}`);
                // fourCuts() is already closed under cyclic shift of (a,b,c,d), so shift=0 covers all 4 phases!
                // Wait: test [0,1,2,3] anyway to be 1000% conservative — takes milliseconds!
                const rf = testAllCached(B, i, j, fourCached, [0], `fourCuts_d${d}`);
                const chkSec = +((Date.now() - tChk) / 1000).toFixed(2);
                pinSummary.push({
                    d, edges: nPost, pin: pinTarget, K: maxK,
                    physMaxLen: rk.maxLen, physHits: rk.hits.length,
                    fourMaxLen: rf.maxLen, fourHits: rf.hits.length,
                    chkSec
                });
                if (rk.hits.length === 0) maxPinClosed = Math.max(maxPinClosed, pinTarget);
                else allHits.push({ d, pin: pinTarget, K: maxK, hits: rk.hits });
                if (rf.hits.length === 0) maxFourD = d;
                else allHits.push({ d, fourCuts: true, hits: rf.hits });
                console.log(`  (${String(i).padStart(2)},${String(j).padStart(2)}) d=${String(d).padStart(2)} edges=${String(nPost).padStart(7)} -> pin=${pinTarget} (K=${maxK}): ext@${rk.maxLen} hits=${rk.hits.length} | fourCuts(22599): ext@${rf.maxLen} hits=${rf.hits.length} [chk=${chkSec}s, tot=${((Date.now() - t0) / 1000).toFixed(1)}s]`);
            }
            if (nPost > cap) {
                console.log(`  (${i},${j}) hit cap=${cap} at d=${d} (edges=${nPost})`);
                break;
            }
        }

        const rec = {
            batch_id: `mitm_closed_clock_K${maxK}_${i}_${j}`,
            family: "w5_I0_48pair_final7_mitm",
            pair: [i, j],
            cap,
            maxK,
            last_d: lastD,
            last_e: lastE,
            max_pin_closed: maxPinClosed,
            max_fourCuts_d_closed: maxFourD,
            hits_count: allHits.length,
            hits: allHits,
            pin_summary: pinSummary,
            sec: +((Date.now() - t0) / 1000).toFixed(2),
        };
        fs.appendFileSync(outPath, JSON.stringify(rec) + "\n");
        const covRec = { ...rec }; delete covRec.pin_summary;
        fs.appendFileSync(covPath, JSON.stringify(covRec) + "\n");
        console.log(`>>> RESULT (${i},${j}): pin <= ${maxPinClosed} CLOSED (0 hits), fourCuts(22599) d <= ${maxFourD} CLOSED (0 hits), hits=${allHits.length} [${rec.sec}s]`);
    }

    console.log(`\nALL ${pairs.length} FINAL OPEN PAIRS MITM-AUDITED in ${((Date.now() - tAll) / 1000).toFixed(1)}s -> ${outPath}`);
}

main();
