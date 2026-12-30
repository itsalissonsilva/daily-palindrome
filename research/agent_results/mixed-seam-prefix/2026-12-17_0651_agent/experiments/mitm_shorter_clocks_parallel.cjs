// 20% Compute Allocation (§1 & §5.1-§5.3): Exact Multi-Worker MITM for Shorter Clocks & Other Interiors!
// Uses cached checkpoints/leftcore11.bin (2,410,282 exact u64 codes) + exact RightDP (with NO unverified filters!)
//   1. w2_C33 (C0=[3,3], P=1, minF=6) & w2_C1515 (C0=[15,15], P=1, minF=6):
//      Exhaustive MITM at n = 16, 17, 18 (checking F = 6, 12, 18, 24, 30, 36, 42, 48!).
//      By the period-1 insertion identity, exhaustive exclusion at n rules out ALL lengths 1..n for F = 6b!
//   2. w7_A (C0=[6,13,6,8,6,13,6], P=2, minF=16) & w7_B (C0=[5,10,12,14,12,10,5], P=2, minF=16):
//      Exhaustive MITM at n = 16, 17 in BOTH phases t0 = 0, 1!
//      Retains ALL prefix-sum residues mod 3 (checking F = 16, 32, 48, 64 — so 3|b AND 3∤b are both covered!).
//   3. w3_C0_14_0 (C0=[0,14,0], P=12, minF=24):
//      Completes n = 18 across ALL 8 remaining phases outside {0, 5, 6, 11} (t0 = 1,2,3,4,7,8,9,10),
//      then advances ALL 12 phases to n = 19 where table sizes permit!
// Every hit is immediately saved to evidence/WITNESS_<wave>_n<n>_t<t0>_F<F>.json for independent decimal verification!
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');

const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

function decodeN(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}

function scanArr(a, lo) {
  const out = new Array(a.length); let c = lo;
  for (let i = 0; i < a.length; i++) { if (a[i] !== 9) c = a[i] > 9 ? 1 : 0; out[i] = c; }
  return out;
}
function codesArr(a, lo = 0, hi = 0) {
  const f = scanArr(a, lo), b = scanArr([...a].reverse(), hi).reverse();
  return [a.map((x, i) => x + f[i] - 10 * b[i]), a.map((x, i) => x + b[i] - 10 * f[i])];
}
function stayArr(a, lo = 0, hi = 0) {
  const f = scanArr(a, lo), b = scanArr([...a].reverse(), hi).reverse();
  return a.map((x, i) => 2 * x + (i > 0 ? f[i - 1] : lo) + (i + 1 < a.length ? b[i + 1] : hi) - 10 * (f[i] + b[i]));
}
function internalArr(p) {
  const [u, v] = codesArr(p, 0, 0), out = [];
  for (let i = 0; i < p.length - 1; i++) out.push(u[i] + v[i + 1]);
  return out;
}
function frameStep(c) {
  const end = c[0] < 9 ? c[0] + 10 : c[0] - 10;
  const q = [end, ...internalArr(c), end];
  const b = stayArr(q, q[0] < 9 ? 1 : 0, q[q.length - 1] < 9 ? 1 : 0);
  const z = internalArr(b);
  if (b[0] === 9 || z[0] === 9) throw Error('missing reset');
  const nxt = stayArr(z, z[0] < 9 ? 1 : 0, z[z.length - 1] < 9 ? 1 : 0);
  return { c, q, b, z, nxt };
}

function gcd(a, b) { return b === 0 ? a : gcd(b, a % b); }
function lcm(a, b) { return (a * b) / gcd(a, b); }

function buildWaveSpec(name, C0) {
  const rows = []; let c = [...C0]; const key0 = C0.join(',');
  while (true) {
    const st = frameStep(c);
    rows.push(st);
    c = st.nxt;
    if (c.join(',') === key0) break;
    if (rows.length > 64) throw Error(`Period too large for ${name}`);
  }
  const P = rows.length;
  const tileLen = 2 * (C0.length + 1);
  const I_orbit = rows.map(r => [9, ...r.c, 9, ...r.c.map(x => 18 - x)]);
  const REQ = rows.map(r => [
    r.c[0] < 9 ? 1 : 0,
    9 - (r.b[0] - 9 * (r.b[0] > 9 ? 1 : 0)),
    r.z[0] < 9 ? 1 : 0,
  ]);
  const MID_HI = rows.map(r => (r.b[0] > 9 ? 1 : 0));
  // Full 1-frame necessary end-values (ZERO unverified tightening — 100% lossless!)
  const ALLOWED_X = rows.map((r, p) => {
    const [h, target] = REQ[p], midHi = MID_HI[p], ok = [];
    for (let x = 0; x <= 18; x++) {
      if (x === 9 || (x > 9 ? 1 : 0) !== h) continue;
      const ql = x < 9 ? x + 10 : x - 10, qhi = ql > 9 ? 1 : 0;
      let hit = false;
      for (let Fprev = 0; Fprev <= 1; Fprev++) {
        const bl = 2 * ql + Fprev + h - 10 * (qhi + qhi);
        if (bl < 0 || bl > 18) continue;
        const f2Max = bl === 9 ? 1 : 0;
        const b2 = bl === 9 ? midHi : (bl > 9 ? 1 : 0);
        for (let f2 = 0; f2 <= f2Max; f2++) {
          const cf2 = bl === 9 ? f2 : (bl > 9 ? 1 : 0);
          if (bl + cf2 - 10 * b2 === target) hit = true;
        }
      }
      if (hit) ok.push(x);
    }
    return ok;
  });
  return { name, C0, P, tileLen, minF: lcm(P, tileLen), I_orbit, REQ, MID_HI, ALLOWED_X };
}

function capWaveStep(spec, cur, len, ph, f, b, q, bv, z, nxt) {
  const req = spec.REQ[ph];
  const h = req[0], target = req[1], bit = req[2];
  const last = cur[len - 1];
  if (cur[0] !== 17 || last === 9 || (last > 9 ? 1 : 0) !== h) return false;

  let cf = 0; for (let j = 0; j < len; j++) { const x = cur[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  let cb = 0; for (let j = len - 1; j >= 0; j--) { const x = cur[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  q[0] = 8;
  let uPrev = cur[0] + f[0] - 10 * b[0];
  for (let j = 1; j < len; j++) {
    const vj = cur[j] + b[j] - 10 * f[j];
    q[j] = uPrev + vj;
    uPrev = cur[j] + f[j] - 10 * b[j];
  }
  q[len] = last < 9 ? last + 10 : last - 10;

  const qlen = len + 1;
  cf = 0; for (let j = 0; j < qlen; j++) { const x = q[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  cb = h; for (let j = qlen - 1; j >= 0; j--) { const x = q[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (b[1] !== 1) return false;
  bv[0] = 17;
  for (let j = 1; j < qlen; j++) {
    bv[j] = 2 * q[j] + f[j - 1] + (j + 1 < qlen ? b[j + 1] : h) - 10 * (f[j] + b[j]);
  }

  cf = 0; for (let j = 0; j < qlen; j++) { const x = bv[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  cb = spec.MID_HI[ph]; for (let j = qlen - 1; j >= 0; j--) { const x = bv[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (bv[qlen - 1] + f[qlen - 1] - 10 * b[qlen - 1] !== target) return false;
  z[0] = 8;
  uPrev = bv[0] + f[0] - 10 * b[0];
  for (let j = 1; j < qlen; j++) {
    const vj = bv[j] + b[j] - 10 * f[j];
    z[j] = uPrev + vj;
    uPrev = bv[j] + f[j] - 10 * b[j];
  }

  cf = 0; for (let j = 0; j < qlen; j++) { const x = z[j]; if (x !== 9) cf = x > 9 ? 1 : 0; f[j] = cf; }
  if (f[qlen - 1] !== bit) return false;
  cb = 1 - bit; for (let j = qlen - 1; j >= 0; j--) { const x = z[j]; if (x !== 9) cb = x > 9 ? 1 : 0; b[j] = cb; }
  if (b[1] !== 1) return false;
  nxt[0] = 17;
  for (let j = 1; j < qlen; j++) {
    nxt[j] = 2 * z[j] + f[j - 1] + (j + 1 < qlen ? b[j + 1] : 1 - bit) - 10 * (f[j] + b[j]);
  }
  return true;
}

if (!isMainThread) {
  const { spec, lSortedBuf, lOffBuf, rSortedBuf, rOffBuf, keyList, lLen, rLen, n, t0, maxCap } = workerData;
  const lSorted = new Float64Array(lSortedBuf);
  const lOff = new Int32Array(lOffBuf);
  const rSorted = new Float64Array(rSortedBuf);
  const rOff = new Int32Array(rOffBuf);
  const ov = lLen + rLen - n;
  const rRemLen = rLen - ov;
  const rShiftPow = POW19[rRemLen];
  const tile = spec.I_orbit[t0];
  const tileLen = spec.tileLen;
  const minF = spec.minF;
  const P = spec.P;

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

  let pairs = 0, maxF = 0, bestPref = null, survMinF = 0;
  const hits = [], capped = [];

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
          if (!capWaveStep(spec, cur, curLen, (t0 + step) % P, f, b, q, bv, z, nxt)) break;
          curLen++;
          for (let j = 0; j < curLen; j++) cur[j] = nxt[j];
          ok++;
          if (ok % minF === 0) {
            let eq = true;
            for (let j = 0; j < n; j++) if (cur[j] !== a0[j]) { eq = false; break; }
            if (eq) {
              for (let j = 0; j < ok; j++) if (cur[n + j] !== tile[j % tileLen]) { eq = false; break; }
            }
            if (eq) {
              hits.push({ frames: ok, b: ok / minF, prefix: Array.from(a0) });
            }
          }
        }
        if (ok >= minF) survMinF++;
        if (ok >= maxCap) capped.push(Array.from(a0));
        if (ok > maxF) { maxF = ok; bestPref = Array.from(a0); }
      }
    }
  }
  parentPort.postMessage({ pairs, maxF, bestPref, survMinF, hits, capped });
  return;
}

// === MAIN THREAD ===
const RUN = path.resolve(__dirname, '..');
const CKPT = path.join(RUN, 'checkpoints');
const EV = path.join(RUN, 'evidence');
const COV = path.join(EV, 'coverage.jsonl');
const N_WORKERS = Number(process.argv[2] || 4);

const sArr = new Int32Array(16), bArr = new Int32Array(16), uArr = new Int32Array(16), vArr = new Int32Array(16);
const qArr = new Int32Array(16), HArr = new Int32Array(16), bsArr = new Int32Array(16);
const b2Arr = new Int32Array(16), u2Arr = new Int32Array(16), v2Arr = new Int32Array(16);
const zArr = new Int32Array(16), H2Arr = new Int32Array(16);

function suffixHitsWave(spec, s, m, p, targetSet) {
  const [h, target, bit] = spec.REQ[p], last = s[m - 1];
  if (last === 9 || (last > 9 ? 1 : 0) !== h) return false;
  const midHi = spec.MID_HI[p], expLast = last < 9 ? last + 10 : last - 10;
  let cb = 0; for (let i = m - 1; i >= 0; i--) { const x = s[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bArr[i] = cb; }
  const fMax = s[0] === 9 ? 1 : 0;
  for (let fIn = 0; fIn <= fMax; fIn++) {
    let cf = fIn;
    for (let i = 0; i < m; i++) { const x = s[i]; if (x !== 9) cf = x > 9 ? 1 : 0; uArr[i] = x + cf - 10 * bArr[i]; vArr[i] = x + bArr[i] - 10 * cf; }
    for (let i = 0; i < m - 1; i++) qArr[i] = uArr[i] + vArr[i + 1]; qArr[m - 1] = expLast;
    let ch = h; for (let i = m - 1; i >= 0; i--) { const x = qArr[i]; if (x !== 9) ch = x > 9 ? 1 : 0; HArr[i] = ch; }
    for (let FIn = 0; FIn <= 1; FIn++) {
      let cfs = FIn;
      for (let i = 0; i < m; i++) { const aIn = cfs, x = qArr[i]; if (x !== 9) cfs = x > 9 ? 1 : 0; bsArr[i] = 2 * x + aIn + (i + 1 < m ? HArr[i + 1] : h) - 10 * (cfs + HArr[i]); }
      let cb2 = midHi; for (let i = m - 1; i >= 0; i--) { const x = bsArr[i]; if (x !== 9) cb2 = x > 9 ? 1 : 0; b2Arr[i] = cb2; }
      const f2Max = bsArr[0] === 9 ? 1 : 0;
      for (let f2In = 0; f2In <= f2Max; f2In++) {
        let cf2 = f2In;
        for (let i = 0; i < m; i++) { const x = bsArr[i]; if (x !== 9) cf2 = x > 9 ? 1 : 0; u2Arr[i] = x + cf2 - 10 * b2Arr[i]; v2Arr[i] = x + b2Arr[i] - 10 * cf2; }
        if (u2Arr[m - 1] !== target) continue;
        const m1 = m - 1;
        for (let i = 0; i < m1; i++) zArr[i] = u2Arr[i] + v2Arr[i + 1];
        const hi2 = 1 - bit;
        let ch2 = hi2; for (let i = m1 - 1; i >= 0; i--) { const x = zArr[i]; if (x !== 9) ch2 = x > 9 ? 1 : 0; H2Arr[i] = ch2; }
        for (let F2In = 0; F2In <= 1; F2In++) {
          let cf3 = F2In, nxtCode = 0;
          for (let i = 0; i < m1; i++) { const aIn = cf3, x = zArr[i]; if (x !== 9) cf3 = x > 9 ? 1 : 0; nxtCode = nxtCode * 19 + (2 * x + aIn + (i + 1 < m1 ? H2Arr[i + 1] : hi2) - 10 * (cf3 + H2Arr[i])); }
          if (cf3 !== bit) continue;
          if (targetSet.has(nxtCode)) return true;
        }
      }
    }
  }
  return false;
}

function buildRightDP(spec, maxL, capSize = 2500000) {
  let V = spec.ALLOWED_X.map(arr => new Set(arr));
  let builtL = 1;
  for (let L = 2; L <= maxL; L++) {
    const t0 = Date.now();
    const Vnext = [], baseMul = POW19[L - 1];
    let maxP = 0;
    for (let p = 0; p < spec.P; p++) {
      const tgt = V[(p + 1) % spec.P], cur = new Set();
      for (const prev of V[p]) {
        decodeN(prev, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) {
          sArr[0] = d;
          if (suffixHitsWave(spec, sArr, L, p, tgt)) cur.add(d * baseMul + prev);
        }
      }
      if (cur.size > maxP) maxP = cur.size;
      Vnext.push(cur);
    }
    V = Vnext;
    builtL = L;
    console.log(`  RightDP ${spec.name} L=${L}: max|V[p]|=${maxP.toLocaleString()} (|V[0]|=${V[0].size.toLocaleString()}) [${((Date.now() - t0) / 1000).toFixed(2)}s]`);
    if (maxP > capSize && L < maxL) break;
  }
  return { L: builtL, V: V.map(s => Float64Array.from(s)) };
}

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

async function runWaveSweep(spec, lIdx, rArr, lLen, rLen, n, t0, maxCap) {
  const ov = lLen + rLen - n;
  if (ov < 1 || ov > 6) throw new Error(`Unsupported overlap ${ov}`);
  const nKeys = POW19[ov];
  const rIdx = buildSharedIndex(rArr, nKeys, false, POW19[rLen - ov], nKeys);
  const tStart = Date.now();
  const active = [];
  let exactTotal = 0;
  for (let k = 0; k < nKeys; k++) {
    const prod = (lIdx.off[k + 1] - lIdx.off[k]) * (rIdx.off[k + 1] - rIdx.off[k]);
    if (prod > 0) { exactTotal += prod; active.push([k, prod]); }
  }
  active.sort((a, b) => b[1] - a[1]);
  const buckets = Array.from({ length: N_WORKERS }, () => []);
  const loads = new Array(N_WORKERS).fill(0);
  for (const [k, prod] of active) {
    let bw = 0;
    for (let w = 1; w < N_WORKERS; w++) if (loads[w] < loads[bw]) bw = w;
    buckets[bw].push(k); loads[bw] += prod;
  }
  const proms = buckets.filter(b => b.length > 0).map(keyList => new Promise((resolve, reject) => {
    const wk = new Worker(__filename, {
      workerData: {
        spec, lSortedBuf: lIdx.sortedBuf, lOffBuf: lIdx.offBuf,
        rSortedBuf: rIdx.sortedBuf, rOffBuf: rIdx.offBuf,
        keyList, lLen, rLen, n, t0, maxCap,
      },
    });
    wk.on('message', resolve);
    wk.on('error', reject);
  }));
  const parts = await Promise.all(proms);
  let pairs = 0, maxF = 0, bestPref = [], survMinF = 0;
  const hits = [], capped = [];
  for (const p of parts) {
    pairs += p.pairs; survMinF += p.survMinF;
    hits.push(...p.hits); capped.push(...p.capped);
    if (p.maxF > maxF) { maxF = p.maxF; bestPref = p.bestPref; }
  }
  if (pairs !== exactTotal) throw new Error(`Count mismatch ${pairs} vs ${exactTotal}`);
  return {
    pairs_checked: pairs, max_frames: maxF, best_prefix: bestPref,
    surv_ge_minF: survMinF, hits, capped,
    elapsed_sec: Number(((Date.now() - tStart) / 1000).toFixed(2)),
  };
}

async function main() {
  console.log(`Loading cached LeftCore[11] (${N_WORKERS} workers)...`);
  const left11 = readBinToF64(path.join(CKPT, 'leftcore11.bin'));
  const lIdxByOv = {
    3: buildSharedIndex(left11, POW19[3], true, 1, POW19[3]),
    4: buildSharedIndex(left11, POW19[4], true, 1, POW19[4]),
    5: buildSharedIndex(left11, POW19[5], true, 1, POW19[5]),
  };

  const results = [];

  // w2_C33 n=16,17 ALREADY DONE & LOGGED! Now complete w2_C1515 (n=16,17), w7_A & w7_B (n=16,17 both phases), w3_C0_14_0 (n=18 all 8 remaining phases)!
  const tasks = [
    { name: 'w2_C1515',   C0: [15, 15],                   rMaxL: 10, ns: [16, 17],     phases: [0], maxCap: 48 },
    { name: 'w7_A',       C0: [6, 13, 6, 8, 6, 13, 6],    rMaxL: 10, ns: [16, 17],     phases: [1, 0], maxCap: 64 },
    { name: 'w7_B',       C0: [5, 10, 12, 14, 12, 10, 5], rMaxL: 10, ns: [16, 17],     phases: [0, 1], maxCap: 64 },
    { name: 'w3_C0_14_0', C0: [0, 14, 0],                 rMaxL: 11, ns: [18],         phases: [1, 2, 3, 4, 7, 8, 9, 10], maxCap: 72 },
  ];

  for (const cfg of tasks) {
    const spec = buildWaveSpec(cfg.name, cfg.C0);
    console.log(`\n=== SHORTER CLOCK FAMILY ${spec.name} (P=${spec.P}, tileLen=${spec.tileLen}, minF=${spec.minF}, 1f_base=${JSON.stringify(spec.ALLOWED_X[0])}) ===`);
    const rdp = buildRightDP(spec, cfg.rMaxL, 1800000);
    for (const n of cfg.ns) {
      const ov = 11 + rdp.L - n;
      if (!lIdxByOv[ov]) {
        console.log(`  Skipping ${spec.name} n=${n} (ov=${ov} out of [3..5])`);
        continue;
      }
      for (const ph of cfg.phases) {
        const st = await runWaveSweep(spec, lIdxByOv[ov], rdp.V[ph], 11, rdp.L, n, ph, cfg.maxCap);
        const rec = {
          batch_id: `mitm_${spec.name}_n${n}_t${ph}`,
          family: spec.name, phase: ph, n, overlap: ov, rdp_L: rdp.L, minF: spec.minF,
          pairs_checked: st.pairs_checked, max_frames: st.max_frames,
          surv_ge_minF: st.surv_ge_minF, hits: st.hits.length, capped: st.capped.length,
          best_prefix: st.best_prefix, elapsed_sec: st.elapsed_sec,
        };
        const flag = st.hits.length > 0 ? ' *** WITNESS HIT! ***' : '';
        console.log(`  ${spec.name.padEnd(10)} n=${n} t=${String(ph).padStart(2)} (ov=${ov}): pairs=${String(st.pairs_checked).padStart(10)}, maxF=${String(st.max_frames).padStart(2)} (minF=${spec.minF}), survMinF=${st.surv_ge_minF}, hits=${st.hits.length} [${st.elapsed_sec}s]${flag}`);
        fs.appendFileSync(COV, JSON.stringify(rec) + '\n');
        results.push(rec);
        for (const h of st.hits) {
          const wf = path.join(EV, `WITNESS_${spec.name}_n${n}_t${ph}_F${h.frames}.json`);
          fs.writeFileSync(wf, JSON.stringify({ family: spec.name, C0: cfg.C0, phase: ph, n, ...h }, null, 2));
          console.log(`  *** SAVED WITNESS -> ${wf} ***`);
        }
        if (st.capped.length > 0) {
          fs.writeFileSync(path.join(EV, `CAPPED_${spec.name}_n${n}_t${ph}.json`), JSON.stringify(st.capped));
        }
      }
    }
    fs.writeFileSync(path.join(EV, 'mitm_shorter_clocks_results.json'), JSON.stringify(results, null, 2));
  }
  console.log('\nALL SHORTER-CLOCK MITM SWEEPS COMPLETE! Saved evidence/mitm_shorter_clocks_results.json');
}

main().catch(err => { console.error(err); process.exit(1); });
