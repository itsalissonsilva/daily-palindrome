// Blazing-fast multi-worker exact MITM engine for primary w5_I0 (Node.js worker_threads + BigUint64Array).
//   - Reads checkpoints/leftcore11.bin (2,410,282 u64) and checkpoints/rightdp10_p{0..7}.bin
//   - Zero 32-bit truncation (all codes <= 19^11 = 1.16e14 < 2^53 exact IEEE-754 integer, stored as u64)
//   - 1. Reproduces n=17, t=0 control (28,419,666 exact, maxF=12, exact best prefix)
//   - 2. Sweeps ALL t=1..7 at n=16 (15.63M total, prioritizing phase 6!)
//   - 3. Sweeps ALL 542,453,278 candidates of n=18, t=0 in 16 deterministic key-range batches,
//        reconciled 100% against tables_manifest.json (6,816 nonempty + 43 empty = 6,859 keys!)
//   - 4. Sweeps ALL t=1..7 at n=17 (302M total!)
//   - Checks exact return T^{24b}(A) == A + I_t^{2b} (b = 1, 2, 3) AND CARRY_ABSORPTION.md §6
//     exact physical full-row growth-code equality on every survivor reaching F = 24, 48, 72!
//   - Logs every batch to evidence/coverage.jsonl and saves evidence/mitm_primary_parallel_results.json.
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');

const C = [
  [11, 14, 12, 14, 11],
  [18, 5, 10, 5, 18],
  [15, 5, 18, 5, 15],
  [13, 8, 4, 8, 13],
];
C.push(...C.map(a => a.map(x => 18 - x)));
const IT = C.map((c, t) => [9, ...c, 9, ...C[(t + 4) % 8]]);
const REQ = [[0,6,1],[0,0,0],[0,6,1],[0,1,0],[1,3,0],[1,9,1],[1,3,0],[1,8,1]];
const MID_HI = [0, 1, 1, 0, 1, 0, 0, 1];
const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

function decodeN(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}

function capStep(cur, len, ph, f, b, q, bv, z, nxt) {
  const req = REQ[ph];
  const h = req[0], target = req[1], bit = req[2];
  const last = cur[len - 1];
  if (cur[0] !== 17 || last === 9 || (last > 9 ? 1 : 0) !== h) return false;

  let cf = 0;
  for (let j = 0; j < len; j++) { const x = cur[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  let cb = 0;
  for (let j = len - 1; j >= 0; j--) { const x = cur[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  q[0] = 8;
  let uPrev = cur[0] + f[0] - 10 * b[0];
  for (let j = 1; j < len; j++) {
    const vj = cur[j] + b[j] - 10 * f[j];
    q[j] = uPrev + vj;
    uPrev = cur[j] + f[j] - 10 * b[j];
  }
  q[len] = last < 9 ? last + 10 : last - 10;

  const qlen = len + 1;
  cf = 0;
  for (let j = 0; j < qlen; j++) { const x = q[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  cb = h;
  for (let j = qlen - 1; j >= 0; j--) { const x = q[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (b[1] !== 1) return false;
  bv[0] = 17;
  for (let j = 1; j < qlen; j++) {
    bv[j] = 2 * q[j] + f[j - 1] + (j + 1 < qlen ? b[j + 1] : h) - 10 * (f[j] + b[j]);
  }

  cf = 0;
  for (let j = 0; j < qlen; j++) { const x = bv[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  cb = MID_HI[ph];
  for (let j = qlen - 1; j >= 0; j--) { const x = bv[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (bv[qlen - 1] + f[qlen - 1] - 10 * b[qlen - 1] !== target) return false;
  z[0] = 8;
  uPrev = bv[0] + f[0] - 10 * b[0];
  for (let j = 1; j < qlen; j++) {
    const vj = bv[j] + b[j] - 10 * f[j];
    z[j] = uPrev + vj;
    uPrev = bv[j] + f[j] - 10 * b[j];
  }

  cf = 0;
  for (let j = 0; j < qlen; j++) { const x = z[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  if (f[qlen - 1] !== bit) return false;
  cb = 1 - bit;
  for (let j = qlen - 1; j >= 0; j--) { const x = z[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (b[1] !== 1) return false;
  nxt[0] = 17;
  for (let j = 1; j < qlen; j++) {
    nxt[j] = 2 * z[j] + f[j - 1] + (j + 1 < qlen ? b[j + 1] : 1 - bit) - 10 * (f[j] + b[j]);
  }
  return true;
}

function fullRowCodesEqual(xPref, len, dPref, t0) {
  const fullLen = 2 * len + 7;
  const rx = new Int32Array(fullLen);
  const rd = new Int32Array(fullLen);
  for (let i = 0; i < len; i++) { rx[i] = xPref[i]; rd[i] = dPref[i]; }
  rx[len] = 9; rd[len] = 9;
  for (let i = 0; i < 5; i++) { rx[len + 1 + i] = C[t0][i]; rd[len + 1 + i] = C[t0][i]; }
  rx[len + 6] = 9; rd[len + 6] = 9;
  for (let i = 0; i < len; i++) { rx[len + 7 + i] = xPref[len - 1 - i]; rd[len + 7 + i] = dPref[len - 1 - i]; }
  const fx = new Int32Array(fullLen), bx = new Int32Array(fullLen);
  const fd = new Int32Array(fullLen), bd = new Int32Array(fullLen);
  let c1 = 0, c2 = 0;
  for (let j = 0; j < fullLen; j++) {
    if (rx[j] !== 9) c1 = rx[j] > 9 ? 1 : 0; fx[j] = c1;
    if (rd[j] !== 9) c2 = rd[j] > 9 ? 1 : 0; fd[j] = c2;
  }
  c1 = 0; c2 = 0;
  for (let j = fullLen - 1; j >= 0; j--) {
    if (rx[j] !== 9) c1 = rx[j] > 9 ? 1 : 0; bx[j] = c1;
    if (rd[j] !== 9) c2 = rd[j] > 9 ? 1 : 0; bd[j] = c2;
  }
  for (let j = 0; j < fullLen; j++) {
    if ((rx[j] + fx[j] - 10 * bx[j]) !== (rd[j] + fd[j] - 10 * bd[j])) return false;
  }
  return true;
}

if (!isMainThread) {
  const { lSortedBuf, lOffBuf, rSortedBuf, rOffBuf, keyList, lLen, rLen, n, t0, maxCap } = workerData;
  const lSorted = new Float64Array(lSortedBuf);
  const lOff = new Int32Array(lOffBuf);
  const rSorted = new Float64Array(rSortedBuf);
  const rOff = new Int32Array(rOffBuf);
  const ov = lLen + rLen - n;
  const rRemLen = rLen - ov;
  const rShiftPow = POW19[rRemLen];
  const tile = IT[t0];
  const hReq = REQ[t0][0];

  const maxLen = n + maxCap + 2;
  const a0 = new Int32Array(n);
  const cur = new Int32Array(maxLen);
  const nxt = new Int32Array(maxLen);
  const f = new Int32Array(maxLen);
  const b = new Int32Array(maxLen);
  const q = new Int32Array(maxLen);
  const bv = new Int32Array(maxLen);
  const z = new Int32Array(maxLen);
  const rTailTmp = new Int32Array(rRemLen);
  const dPref = new Int32Array(maxLen);

  let pairs = 0, maxF = 0, bestPref = null;
  let s12 = 0, s16 = 0, s20 = 0, s24 = 0;
  const hits = [];
  const capped = [];

  for (let ki = 0; ki < keyList.length; ki++) {
    const k = keyList[ki];
    const ls = lOff[k], le = lOff[k + 1];
    const rs = rOff[k], re = rOff[k + 1];
    const rc = re - rs;
    const rTails = new Int32Array(rc * rRemLen);
    for (let ri = 0; ri < rc; ri++) {
      decodeN(rSorted[rs + ri] % rShiftPow, rRemLen, rTailTmp);
      rTails.set(rTailTmp, ri * rRemLen);
    }
    for (let li = ls; li < le; li++) {
      decodeN(lSorted[li], lLen, a0);
      for (let ri = 0; ri < rc; ri++) {
        const off = ri * rRemLen;
        for (let j = 0; j < rRemLen; j++) a0[lLen + j] = rTails[off + j];
        pairs++;

        for (let j = 0; j < n; j++) cur[j] = a0[j];
        let curLen = n, ok = 0;
        for (let step = 0; step < maxCap; step++) {
          if (!capStep(cur, curLen, (t0 + step) & 7, f, b, q, bv, z, nxt)) break;
          curLen++;
          for (let j = 0; j < curLen; j++) cur[j] = nxt[j];
          ok++;
          if (ok % 24 === 0) {
            let exactEq = true;
            for (let j = 0; j < n; j++) if (cur[j] !== a0[j]) { exactEq = false; break; }
            if (exactEq) {
              for (let j = 0; j < ok; j++) if (cur[n + j] !== tile[j % 12]) { exactEq = false; break; }
            }
            if (exactEq) {
              hits.push({ kind: 'EXACT_RETURN', frames: ok, prefix: Array.from(a0) });
            } else {
              const xLast = cur[curLen - 1];
              if (xLast !== 9 && (xLast > 9 ? 1 : 0) === hReq) {
                for (let j = 0; j < n; j++) dPref[j] = a0[j];
                for (let j = 0; j < ok; j++) dPref[n + j] = tile[j % 12];
                if (fullRowCodesEqual(cur, curLen, dPref, t0)) {
                  hits.push({ kind: 'CODE_EQ_SEC6', frames: ok, prefix: Array.from(a0) });
                }
              }
            }
          }
        }
        if (ok >= 12) s12++;
        if (ok >= 16) s16++;
        if (ok >= 20) s20++;
        if (ok >= 24) s24++;
        if (ok >= maxCap) capped.push(Array.from(a0));
        if (ok > maxF) { maxF = ok; bestPref = Array.from(a0); }
      }
    }
  }
  parentPort.postMessage({ pairs, maxF, bestPref, s12, s16, s20, s24, hits, capped });
  return;
}

// === MAIN THREAD ===
const RUN = path.resolve(__dirname, '..');
const CKPT = path.join(RUN, 'checkpoints');
const EV = path.join(RUN, 'evidence');
const COV = path.join(EV, 'coverage.jsonl');
const N_WORKERS = Number(process.argv[2] || 4);

function readBinToF64(filePath) {
  const buf = fs.readFileSync(filePath);
  const u64 = new BigUint64Array(buf.buffer, buf.byteOffset, buf.byteLength / 8);
  const out = new Float64Array(u64.length);
  for (let i = 0; i < u64.length; i++) out[i] = Number(u64[i]);
  return out;
}

function buildSharedIndex(arr, keyPow, isLeft, rShiftPow, nKeys) {
  const counts = new Int32Array(nKeys);
  for (let i = 0; i < arr.length; i++) {
    const v = arr[i];
    const k = isLeft ? (v % keyPow) : Math.floor(v / rShiftPow);
    counts[k]++;
  }
  const offBuf = new SharedArrayBuffer((nKeys + 1) * 4);
  const off = new Int32Array(offBuf);
  for (let k = 0; k < nKeys; k++) off[k + 1] = off[k] + counts[k];
  const sortedBuf = new SharedArrayBuffer(arr.length * 8);
  const sorted = new Float64Array(sortedBuf);
  const cur = new Int32Array(off.subarray(0, nKeys));
  for (let i = 0; i < arr.length; i++) {
    const v = arr[i];
    const k = isLeft ? (v % keyPow) : Math.floor(v / rShiftPow);
    sorted[cur[k]++] = v;
  }
  return { offBuf, off, sortedBuf };
}

async function runSweep(lIdx, rIdx, lLen, rLen, n, t0, keyLo, keyHi, maxCap = 72) {
  const tStart = Date.now();
  const active = [];
  let exactTotal = 0, emptyKeys = 0, nonemptyKeys = 0;
  for (let k = keyLo; k < keyHi; k++) {
    const lc = lIdx.off[k + 1] - lIdx.off[k];
    const rc = rIdx.off[k + 1] - rIdx.off[k];
    const prod = lc * rc;
    if (prod === 0) emptyKeys++;
    else { nonemptyKeys++; exactTotal += prod; active.push([k, prod]); }
  }
  // Greedy bin-packing across N_WORKERS by descending key product!
  active.sort((a, b) => b[1] - a[1]);
  const buckets = Array.from({ length: N_WORKERS }, () => []);
  const loads = new Array(N_WORKERS).fill(0);
  for (const [k, prod] of active) {
    let bestW = 0;
    for (let w = 1; w < N_WORKERS; w++) if (loads[w] < loads[bestW]) bestW = w;
    buckets[bestW].push(k);
    loads[bestW] += prod;
  }

  const proms = buckets.filter(b => b.length > 0).map(keyList => new Promise((resolve, reject) => {
    const wk = new Worker(__filename, {
      workerData: {
        lSortedBuf: lIdx.sortedBuf, lOffBuf: lIdx.offBuf,
        rSortedBuf: rIdx.sortedBuf, rOffBuf: rIdx.offBuf,
        keyList, lLen, rLen, n, t0, maxCap,
      },
    });
    wk.on('message', resolve);
    wk.on('error', reject);
  }));
  const parts = await Promise.all(proms);
  let pairs = 0, maxF = 0, bestPref = [], s12 = 0, s16 = 0, s20 = 0, s24 = 0;
  const hits = [], capped = [];
  for (const p of parts) {
    pairs += p.pairs; s12 += p.s12; s16 += p.s16; s20 += p.s20; s24 += p.s24;
    hits.push(...p.hits); capped.push(...p.capped);
    if (p.maxF > maxF) { maxF = p.maxF; bestPref = p.bestPref; }
  }
  if (pairs !== exactTotal) throw new Error(`Pair count mismatch: ${pairs} vs ${exactTotal}`);
  return {
    pairs_checked: pairs, empty_keys: emptyKeys, nonempty_keys: nonemptyKeys,
    max_frames: maxF, best_prefix: bestPref,
    surv_ge12: s12, surv_ge16: s16, surv_ge20: s20, surv_ge24: s24,
    hits, capped, elapsed_sec: Number(((Date.now() - tStart) / 1000).toFixed(2)),
  };
}

function recordHit(evDir, label, hit, n, ph) {
  const f = path.join(evDir, `HIT_${label}_F${hit.frames}_${hit.kind}.json`);
  fs.writeFileSync(f, JSON.stringify({ prefix: hit.prefix, frames: hit.frames, b: hit.frames / 24, phase: ph, n, kind: hit.kind }, null, 2));
  console.log(`  *** HIT ${label}: kind=${hit.kind} F=${hit.frames} prefix=${JSON.stringify(hit.prefix)} -> ${f} ***`);
}

async function main() {
  console.log(`Loading binary tables from ${CKPT} (${N_WORKERS} workers)...`);
  const left11 = readBinToF64(path.join(CKPT, 'leftcore11.bin'));
  if (left11.length !== 2410282) throw new Error('bad leftcore11');
  const rights = [];
  for (let p = 0; p < 8; p++) rights.push(readBinToF64(path.join(CKPT, `rightdp10_p${p}.bin`)));
  const allRecords = [];

  // Pre-build shared LeftCore indices for ov=5 (n=16), ov=4 (n=17), ov=3 (n=18)
  const lIdxOv5 = buildSharedIndex(left11, POW19[5], true, 1, POW19[5]);
  const lIdxOv4 = buildSharedIndex(left11, POW19[4], true, 1, POW19[4]);
  const lIdxOv3 = buildSharedIndex(left11, POW19[3], true, 1, POW19[3]);

  // 1. EXACT CONTROL: n=17, t=0
  console.log('\n=== 1. CONTROL VERIFICATION: primary w5_I0 n=17, t=0 ===');
  const r0Ov4 = buildSharedIndex(rights[0], POW19[4], false, POW19[6], POW19[4]);
  const ctrl = await runSweep(lIdxOv4, r0Ov4, 11, 10, 17, 0, 0, POW19[4]);
  console.log(`  CTRL n=17 t=0: pairs=${ctrl.pairs_checked} (exact=28419666), maxF=${ctrl.max_frames}, best=${JSON.stringify(ctrl.best_prefix)}, hits=${ctrl.hits.length}, [${ctrl.elapsed_sec}s]`);
  if (ctrl.pairs_checked !== 28419666 || ctrl.max_frames !== 12) throw new Error('Control failed!');

  // 2. ALL 7 NON-ZERO PHASES AT n=16 (phase 6 first!)
  console.log('\n=== 2. PRIMARY w5_I0 ALL NON-ZERO PHASES t=1..7 AT n=16 (ov=5, phase 6 first) ===');
  for (const ph of [6, 1, 2, 3, 4, 5, 7]) {
    const rIdx = buildSharedIndex(rights[ph], POW19[5], false, POW19[5], POW19[5]);
    const st = await runSweep(lIdxOv5, rIdx, 11, 10, 16, ph, 0, POW19[5]);
    console.log(`  w5_I0 n=16 t=${ph}: pairs=${String(st.pairs_checked).padStart(10)}, maxF=${String(st.max_frames).padStart(2)}, s12=${st.surv_ge12}, s16=${st.surv_ge16}, s20=${st.surv_ge20}, s24=${st.surv_ge24}, hits=${st.hits.length} [${st.elapsed_sec}s] best=${JSON.stringify(st.best_prefix)}`);
    const rec = { batch_id: `mitm_w5_n16_t${ph}`, family: 'w5_I0', phase: ph, n: 16, overlap: 5, key_range: [0, POW19[5]], ...st, hits: st.hits.length, capped_ge72: st.capped.length };
    delete rec.capped;
    fs.appendFileSync(COV, JSON.stringify(rec) + '\n');
    allRecords.push(rec);
    for (const h of st.hits) recordHit(EV, `w5_n16_t${ph}`, h, 16, ph);
  }

  // 3. PRIMARY w5_I0 n=18, t=0 (ALL 542,453,278 candidates across 16 deterministic batches!)
  console.log('\n=== 3. PRIMARY w5_I0 n=18, t=0 FULL EXHAUSTIVE SWEEP (542,453,278 candidates, 16 batches) ===');
  const r0Ov3 = buildSharedIndex(rights[0], POW19[3], false, POW19[7], POW19[3]);
  const nKeys18 = POW19[3]; // 6859
  const nBatches = 16;
  let totPairs18 = 0, totEmpty18 = 0, totNonempty18 = 0, maxF18 = 0, best18 = [], totS24_18 = 0, totHits18 = 0;
  const t18 = Date.now();
  for (let bi = 0; bi < nBatches; bi++) {
    const klo = Math.floor((bi * nKeys18) / nBatches);
    const khi = Math.floor(((bi + 1) * nKeys18) / nBatches);
    const st = await runSweep(lIdxOv3, r0Ov3, 11, 10, 18, 0, klo, khi);
    totPairs18 += st.pairs_checked; totEmpty18 += st.empty_keys; totNonempty18 += st.nonempty_keys;
    totS24_18 += st.surv_ge24; totHits18 += st.hits.length;
    if (st.max_frames > maxF18) { maxF18 = st.max_frames; best18 = st.best_prefix; }
    console.log(`  n=18 t=0 batch ${String(bi + 1).padStart(2)}/${nBatches}: keys=[${String(klo).padStart(4)},${String(khi).padStart(4)}), pairs=${String(st.pairs_checked).padStart(10)}, empty=${String(st.empty_keys).padStart(2)}, maxF=${String(st.max_frames).padStart(2)}, s12=${String(st.surv_ge12).padStart(6)}, s16=${String(st.surv_ge16).padStart(3)}, s20=${st.surv_ge20}, s24=${st.surv_ge24}, hits=${st.hits.length} [${st.elapsed_sec}s]`);
    const rec = { batch_id: `mitm_w5_n18_t0_b${String(bi).padStart(2, '0')}`, family: 'w5_I0', phase: 0, n: 18, overlap: 3, key_range: [klo, khi], ...st, hits: st.hits.length, capped_ge72: st.capped.length };
    delete rec.capped;
    fs.appendFileSync(COV, JSON.stringify(rec) + '\n');
    allRecords.push(rec);
    for (const h of st.hits) recordHit(EV, `w5_n18_t0_b${bi}`, h, 18, 0);
    if (st.capped.length > 0) fs.writeFileSync(path.join(EV, `CAPPED_w5_n18_t0_b${bi}.json`), JSON.stringify(st.capped));
  }
  if (totPairs18 !== 542453278 || totEmpty18 !== 43 || totNonempty18 !== 6816) {
    throw new Error(`n=18 t=0 reconciliation failed: pairs=${totPairs18}, empty=${totEmpty18}, nonempty=${totNonempty18}`);
  }
  console.log(`  => n=18 t=0 COMPLETE & RECONCILED: pairs=542,453,278 (6,816 nonempty + 43 empty = 6,859 keys), maxF=${maxF18}, surv_ge24=${totS24_18}, hits=${totHits18}, best=${JSON.stringify(best18)} [${((Date.now() - t18) / 1000).toFixed(2)}s]`);

  // 4. ALL 7 NON-ZERO PHASES AT n=17 (302M total, phase 6 first!)
  console.log('\n=== 4. PRIMARY w5_I0 ALL NON-ZERO PHASES t=1..7 AT n=17 (ov=4, 302M total) ===');
  for (const ph of [6, 1, 2, 3, 4, 5, 7]) {
    const rIdx = buildSharedIndex(rights[ph], POW19[4], false, POW19[6], POW19[4]);
    const st = await runSweep(lIdxOv4, rIdx, 11, 10, 17, ph, 0, POW19[4]);
    console.log(`  w5_I0 n=17 t=${ph}: pairs=${String(st.pairs_checked).padStart(10)}, maxF=${String(st.max_frames).padStart(2)}, s12=${st.surv_ge12}, s16=${st.surv_ge16}, s20=${st.surv_ge20}, s24=${st.surv_ge24}, hits=${st.hits.length} [${st.elapsed_sec}s] best=${JSON.stringify(st.best_prefix)}`);
    const rec = { batch_id: `mitm_w5_n17_t${ph}`, family: 'w5_I0', phase: ph, n: 17, overlap: 4, key_range: [0, POW19[4]], ...st, hits: st.hits.length, capped_ge72: st.capped.length };
    delete rec.capped;
    fs.appendFileSync(COV, JSON.stringify(rec) + '\n');
    allRecords.push(rec);
    for (const h of st.hits) recordHit(EV, `w5_n17_t${ph}`, h, 17, ph);
  }

  fs.writeFileSync(path.join(EV, 'mitm_primary_parallel_results.json'), JSON.stringify(allRecords, null, 2));
  console.log('\nSaved evidence/mitm_primary_parallel_results.json!');
}

main().catch(err => { console.error(err); process.exit(1); });
