// Exact multi-worker MITM sweep for primary w5_I0 at n = 18, remaining phases t = 3, 7, 4, 6, 2, 1, 5!
//   - n = 18, t = 0 is ALREADY 100% COMPLETE & RECONCILED (542,453,278 pairs, maxF=16, 0 hits)!
//   - Ordering by ascending exact pair count: t = 3, 7 (~404M each), then t = 4 (~542M), then t = 6, 2 (~790M), then t = 1, 5!
//   - Splits each phase into 8 deterministic key-range buckets (0..6859) with immediate checkpointing to coverage.jsonl & JSON.
//   - Usage: node mitm_n18_remaining_phases.cjs [workers=2] [phases=3,7,4,6]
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

const RUN = path.resolve(__dirname, '..');
const CKPT = path.join(RUN, 'checkpoints');
const EV = path.join(RUN, 'evidence');
const COV = path.join(EV, 'coverage.jsonl');
const N_WORKERS = Number(process.argv[2] || 2);
const PHASES = (process.argv[3] || '3,7,4,6').split(',').map(Number);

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

async function main() {
  console.log(`Loading binary tables for n=18 phases=${PHASES.join(',')} (${N_WORKERS} workers)...`);
  const left11 = readBinToF64(path.join(CKPT, 'leftcore11.bin'));
  if (left11.length !== 2410282) throw new Error('bad leftcore11');
  const nKeys = POW19[3];
  const lIdxOv3 = buildSharedIndex(left11, nKeys, true, 1, nKeys);
  const outPath = path.join(EV, 'mitm_w5_n18_remaining_phases.json');
  const allRecords = fs.existsSync(outPath) ? JSON.parse(fs.readFileSync(outPath, 'utf8')) : [];
  const N_BUCKETS = 8;

  for (const ph of PHASES) {
    const rArr = readBinToF64(path.join(CKPT, `rightdp10_p${ph}.bin`));
    const rIdx = buildSharedIndex(rArr, nKeys, false, POW19[7], nKeys);
    let phasePairs = 0, phaseMaxF = 0, phaseHits = 0;
    console.log(`\n=== PRIMARY w5_I0 n=18 t=${ph} (8 key buckets, 0..${nKeys}) ===`);
    for (let bi = 0; bi < N_BUCKETS; bi++) {
      const lo = Math.floor((bi * nKeys) / N_BUCKETS);
      const hi = Math.floor(((bi + 1) * nKeys) / N_BUCKETS);
      const st = await runSweep(lIdxOv3, rIdx, 11, 10, 18, ph, lo, hi);
      phasePairs += st.pairs_checked;
      if (st.max_frames > phaseMaxF) phaseMaxF = st.max_frames;
      phaseHits += st.hits.length;
      console.log(`  n=18 t=${ph} b${bi} [${lo}..${hi}): pairs=${String(st.pairs_checked).padStart(9)}, maxF=${String(st.max_frames).padStart(2)}, s16=${st.surv_ge16}, s24=${st.surv_ge24}, hits=${st.hits.length} [${st.elapsed_sec}s]`);
      const rec = { batch_id: `mitm_w5_n18_t${ph}_b${bi}`, family: 'w5_I0', phase: ph, n: 18, overlap: 3, key_range: [lo, hi], ...st, hits: st.hits.length, capped_ge72: st.capped.length };
      delete rec.capped;
      fs.appendFileSync(COV, JSON.stringify(rec) + '\n');
      allRecords.push(rec);
      for (const h of st.hits) {
        const f = path.join(EV, `HIT_w5_n18_t${ph}_F${h.frames}_${h.kind}.json`);
        fs.writeFileSync(f, JSON.stringify({ prefix: h.prefix, frames: h.frames, b: h.frames / 24, phase: ph, n: 18, kind: h.kind }, null, 2));
        console.log(`  *** HIT n=18 t=${ph}: kind=${h.kind} F=${h.frames} -> ${f} ***`);
      }
      fs.writeFileSync(outPath, JSON.stringify(allRecords, null, 2));
    }
    console.log(`  >>> DONE n=18 t=${ph}: total_pairs=${phasePairs}, maxF=${phaseMaxF}, hits=${phaseHits}`);
  }
  console.log('\nALL REQUESTED n=18 PHASES COMPLETE! Saved evidence/mitm_w5_n18_remaining_phases.json!');
}
main().catch(err => { console.error(err); process.exit(1); });
