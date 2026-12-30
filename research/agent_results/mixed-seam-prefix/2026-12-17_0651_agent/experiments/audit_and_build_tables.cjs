// Build & save verified binary tables (BigUint64Array, exact up to L=15, zero 32-bit truncation!):
//   - checkpoints/leftcore11.bin   (2,410,282 uint64 codes + SHA-256)
//   - checkpoints/rightdp10_p{0..7}.bin (all 8 phases at L=10! Including p=0: 1,516,356!)
// Reproduce the exact n=17, t=0 control (28,419,666 joined candidates, best reaches frame 12),
// and compute the EXACT independent pair-count sums sum_k |L_k|*|R_k| for:
//   - primary t=0, n=18 (overlap=3, 19^3=6859 keys)
//   - primary t=1..7, n=16 (overlap=5) and n=17 (overlap=4)
// Run: node --max-old-space-size=4096 audit_and_build_tables.cjs
'use strict';
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const RUN = path.resolve(__dirname, '..');
const CKPT = path.join(RUN, 'checkpoints');
const EV = path.join(RUN, 'evidence');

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
const ALLOWED_X_MASK = [
  (1 << 3) | (1 << 7), (1 << 0), (1 << 3) | (1 << 7), (1 << 5),
  (1 << 15) | (1 << 11), (1 << 18), (1 << 15) | (1 << 11), (1 << 13),
];

// Exact BigInt powers of 19 up to 15 (19^15 = 1.518e19 < 2^64 = 1.844e19!)
// Plus Number powers up to 12 (19^12 = 2.213e15 < 2^53 = 9.007e15, exact IEEE-754 integer!).
const POW19_N = [1];
const POW19_B = [1n];
for (let i = 1; i <= 15; i++) {
  if (i <= 12) POW19_N.push(POW19_N[i - 1] * 19);
  POW19_B.push(POW19_B[i - 1] * 19n);
}

function decodeN(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}
function compCodeN(k, len) { return (POW19_N[len] - 1) - k; }

function binarySearch(arr, target) {
  let lo = 0, hi = arr.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1;
    const v = arr[mid];
    if (v === target) return mid;
    if (v < target) lo = mid + 1;
    else hi = mid - 1;
  }
  return -1;
}

function saveU64Table(filePath, floatArr) {
  const u64 = new BigUint64Array(floatArr.length);
  for (let i = 0; i < floatArr.length; i++) u64[i] = BigInt(floatArr[i]);
  const buf = Buffer.from(u64.buffer);
  fs.writeFileSync(filePath, buf);
  const sha = crypto.createHash('sha256').update(buf).digest('hex');
  return sha;
}

function buildLeftCore(maxL) {
  let core = Float64Array.from([17]);
  const pBuf = new Int32Array(13), fBuf = new Int32Array(13), bBuf = new Int32Array(13);
  const qBuf = new Int32Array(13), FBuf = new Int32Array(13), HBuf = new Int32Array(13);
  const knownSizes = { 2: 6, 3: 4, 4: 39, 5: 239, 6: 1381, 7: 4769, 8: 22960, 9: 110145, 10: 524127, 11: 2410282 };

  for (let L = 2; L <= maxL; L++) {
    const t0 = Date.now();
    const nNodes = core.length * 19;
    const cands = new Float64Array(nNodes);
    let idx = 0;
    for (let i = 0; i < core.length; i++) {
      const base = core[i] * 19;
      for (let d = 0; d < 19; d++) cands[idx++] = base + d;
    }

    const adjHead = new Int32Array(nNodes + 1);
    let edgeCap = nNodes * 3;
    let adjBuf = new Int32Array(edgeCap);
    let edgePos = 0;
    const succTmp = new Int32Array(4);

    for (let i = 0; i < nNodes; i++) {
      adjHead[i] = edgePos;
      decodeN(cands[i], L, pBuf);
      let cf = 0; for (let j = 0; j < L; j++) { const x = pBuf[j]; if (x !== 9) cf = x > 9 ? 1 : 0; fBuf[j] = cf; }
      const bMax = pBuf[L - 1] === 9 ? 1 : 0;
      let sc = 0;
      for (let bIn = 0; bIn <= bMax; bIn++) {
        let cb = bIn; for (let j = L - 1; j >= 0; j--) { const x = pBuf[j]; if (x !== 9) cb = x > 9 ? 1 : 0; bBuf[j] = cb; }
        qBuf[0] = 8; let uPrev = pBuf[0] + fBuf[0] - 10 * bBuf[0];
        for (let j = 1; j < L; j++) { const vj = pBuf[j] + bBuf[j] - 10 * fBuf[j]; qBuf[j] = uPrev + vj; uPrev = pBuf[j] + fBuf[j] - 10 * bBuf[j]; }
        let cF = 0; for (let j = 0; j < L; j++) { const x = qBuf[j]; if (x !== 9) cF = x > 9 ? 1 : 0; FBuf[j] = cF; }
        for (let hIn = 0; hIn <= 1; hIn++) {
          let cH = hIn; for (let j = L - 1; j >= 0; j--) { const x = qBuf[j]; if (x !== 9) cH = x > 9 ? 1 : 0; HBuf[j] = cH; }
          if (HBuf[1] !== 1) continue;
          let nxtCode = 17;
          for (let j = 1; j < L; j++) nxtCode = nxtCode * 19 + (2 * qBuf[j] + FBuf[j - 1] + (j + 1 < L ? HBuf[j + 1] : hIn) - 10 * (FBuf[j] + HBuf[j]));
          const to = binarySearch(cands, nxtCode);
          if (to >= 0) {
            let dup = false; for (let k = 0; k < sc; k++) if (succTmp[k] === to) { dup = true; break; }
            if (!dup) succTmp[sc++] = to;
          }
        }
      }
      if (edgePos + sc > edgeCap) {
        const nb = new Int32Array(Math.floor(edgeCap * 1.5));
        nb.set(adjBuf); adjBuf = nb; edgeCap = nb.length;
      }
      for (let k = 0; k < sc; k++) adjBuf[edgePos++] = succTmp[k];
    }
    adjHead[nNodes] = edgePos;

    // Iterative Tarjan SCC
    const index = new Int32Array(nNodes).fill(-1);
    const low = new Int32Array(nNodes);
    const onStack = new Uint8Array(nNodes);
    const stack = new Int32Array(nNodes);
    const callV = new Int32Array(nNodes);
    const callE = new Int32Array(nNodes);
    const inCore = new Uint8Array(nNodes);
    let sp = 0, curIdx = 0;

    for (let start = 0; start < nNodes; start++) {
      if (index[start] !== -1) continue;
      let cp = 1; callV[0] = start; callE[0] = adjHead[start];
      index[start] = low[start] = curIdx++; stack[sp++] = start; onStack[start] = 1;
      while (cp > 0) {
        const v = callV[cp - 1], e = callE[cp - 1];
        if (e < adjHead[v + 1]) {
          callE[cp - 1] = e + 1; const w = adjBuf[e];
          if (index[w] === -1) { index[w] = low[w] = curIdx++; stack[sp++] = w; onStack[w] = 1; callV[cp] = w; callE[cp++] = adjHead[w]; }
          else if (onStack[w] && index[w] < low[v]) low[v] = index[w];
        } else {
          cp--;
          if (cp > 0) { const par = callV[cp - 1]; if (low[v] < low[par]) low[par] = low[v]; }
          if (low[v] === index[v]) {
            const cs = sp; let cl = 0;
            while (true) { const w = stack[--sp]; onStack[w] = 0; cl++; if (w === v) break; }
            let nt = cl > 1;
            if (!nt) for (let ei = adjHead[v]; ei < adjHead[v + 1]; ei++) if (adjBuf[ei] === v) { nt = true; break; }
            if (nt) for (let k = sp; k < cs; k++) inCore[stack[k]] = 1;
          }
        }
      }
    }

    let coreCount = 0;
    for (let i = 0; i < nNodes; i++) if (inCore[i]) coreCount++;
    const nextCore = new Float64Array(coreCount);
    let pos = 0;
    for (let i = 0; i < nNodes; i++) if (inCore[i]) nextCore[pos++] = cands[i];
    core = nextCore;
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    console.log(`LeftCore L=${String(L).padStart(2)}: cands=${nNodes.toLocaleString().padStart(10)} -> core=${core.length.toLocaleString().padStart(9)} [${dt}s]`);
    if (knownSizes[L] && core.length !== knownSizes[L]) {
      throw Error(`LeftCore mismatch at L=${L}: ${core.length} vs ${knownSizes[L]}`);
    }
  }
  return core;
}

const sArr = new Int32Array(16), bArr = new Int32Array(16), uArr = new Int32Array(16), vArr = new Int32Array(16);
const qArr = new Int32Array(16), HArr = new Int32Array(16), bsArr = new Int32Array(16);
const b2Arr = new Int32Array(16), u2Arr = new Int32Array(16), v2Arr = new Int32Array(16);
const zArr = new Int32Array(16), H2Arr = new Int32Array(16);

function suffixHits(s, m, p, targetSet) {
  const [h, target, bit] = REQ[p], last = s[m - 1];
  if (last === 9 || (last > 9 ? 1 : 0) !== h) return false;
  const midHi = MID_HI[p], expLast = last < 9 ? last + 10 : last - 10;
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

function buildRightDP10_all8() {
  let V = [new Set([3, 7]), new Set([0]), new Set([3, 7]), new Set([5])];
  for (let L = 2; L <= 9; L++) {
    const t0 = Date.now();
    const V4 = new Set(); for (const k of V[0]) V4.add(compCodeN(k, L - 1));
    const Vfull = [V[0], V[1], V[2], V[3], V4];
    const Vnext = []; const baseMul = POW19_N[L - 1];
    for (let p = 0; p < 4; p++) {
      const tgt = Vfull[p + 1], cur = new Set();
      for (const prev of V[p]) {
        decodeN(prev, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) { sArr[0] = d; if (suffixHits(sArr, L, p, tgt)) cur.add(d * baseMul + prev); }
      }
      Vnext.push(cur);
    }
    V = Vnext;
    if (L >= 8) console.log(`RightDP L=${L}: |V[0..3]|=${JSON.stringify(V.map(s => s.size))} [${((Date.now()-t0)/1000).toFixed(2)}s]`);
  }
  // Build L = 10 for ALL 4 base phases p = 0, 1, 2, 3, then complement for p = 4, 5, 6, 7!
  const t0 = Date.now();
  const V4 = new Set(); for (const k of V[0]) V4.add(compCodeN(k, 9));
  const Vfull = [V[0], V[1], V[2], V[3], V4];
  const baseMul = POW19_N[9];
  const r10 = [];
  for (let p = 0; p < 4; p++) {
    const tp = Date.now();
    const tgt = Vfull[p + 1];
    const arr = [];
    for (const prev of V[p]) {
      decodeN(prev, 9, sArr.subarray(1, 10));
      for (let d = 0; d < 19; d++) {
        sArr[0] = d;
        if (suffixHits(sArr, 10, p, tgt)) arr.push(d * baseMul + prev);
      }
    }
    arr.sort((a, b) => a - b);
    const fa = Float64Array.from(arr);
    // Verify wave suffix IT[p][-10:] is in fa!
    let wCode = 0;
    for (let i = 0; i < 10; i++) wCode = wCode * 19 + IT[p][(24 - 10 + i) % 12];
    if (binarySearch(fa, wCode) < 0) throw Error(`Wave suffix missing at L=10 p=${p}!`);
    r10.push(fa);
    console.log(`RightDP L=10 p=${p}: |V[10][${p}]|=${fa.length.toLocaleString()} [${((Date.now()-tp)/1000).toFixed(2)}s]`);
  }
  for (let p = 0; p < 4; p++) {
    const src = r10[p];
    const comp = new Float64Array(src.length);
    for (let i = 0; i < src.length; i++) comp[src.length - 1 - i] = compCodeN(src[i], 10);
    r10.push(comp);
  }
  if (r10[0].length !== 1516356) throw Error(`RightDP[10][0] mismatch: ${r10[0].length}`);
  console.log(`Built all 8 RightDP[10] tables in ${((Date.now()-t0)/1000).toFixed(2)}s!`);
  return r10;
}

// Compute exact join product sum_k |L_k| * |R_k| using exact BigInt!
function exactJoinCount(leftArr, L1, rightArr, L2, n) {
  const ov = L1 + L2 - n;
  const modL = POW19_N[ov];
  const divR = POW19_N[L2 - ov];
  const lCounts = new Int32Array(modL);
  const rCounts = new Int32Array(modL);
  for (let i = 0; i < leftArr.length; i++) lCounts[leftArr[i] % modL]++;
  for (let i = 0; i < rightArr.length; i++) rCounts[Math.floor(rightArr[i] / divR)]++;
  let total = 0n, nonEmptyKeys = 0, maxProd = 0n;
  for (let k = 0; k < modL; k++) {
    const lc = BigInt(lCounts[k]), rc = BigInt(rCounts[k]);
    const prod = lc * rc;
    if (prod > 0n) {
      nonEmptyKeys++;
      total += prod;
      if (prod > maxProd) maxProd = prod;
    }
  }
  return { ov, nKeys: modL, nonEmptyKeys, emptyKeys: modL - nonEmptyKeys, total: total.toString(), maxKeyProd: maxProd.toString() };
}

// Exact n=17 t=0 control replay
const cA = new Int32Array(256), cQ = new Int32Array(256), cB = new Int32Array(256);
const cZ = new Int32Array(256), cN = new Int32Array(256), cF = new Int32Array(256);
const cBk = new Int32Array(256), cU = new Int32Array(256), cV = new Int32Array(256);

function evalCapWithCodeCheck(a, n, t0, maxFrames = 72) {
  for (let i = 0; i < n; i++) cA[i] = a[i];
  let cur = cA, nxt = cN, N = n;
  const tile = IT[t0];
  for (let step = 0; step < maxFrames; step++) {
    const tm = (t0 + step) & 7;
    const [h, target, bit] = REQ[tm], midHi = MID_HI[tm];
    if (cur[0] !== 17) return step;
    const last = cur[N - 1];
    if ((ALLOWED_X_MASK[tm] & (1 << last)) === 0) return step;

    let cf = 0; for (let i = 0; i < N; i++) { const x = cur[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    let cb = 0; for (let i = N - 1; i >= 0; i--) { const x = cur[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N; i++) { const x = cur[i]; cU[i] = x + cF[i] - 10 * cBk[i]; cV[i] = x + cBk[i] - 10 * cF[i]; }
    cQ[0] = 8; for (let i = 0; i < N - 1; i++) cQ[i + 1] = cU[i] + cV[i + 1]; cQ[N] = last < 9 ? last + 10 : last - 10;

    const N1 = N + 1;
    cf = 0; for (let i = 0; i < N1; i++) { const x = cQ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    cb = h; for (let i = N1 - 1; i >= 0; i--) { const x = cQ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) cB[i] = 2 * cQ[i] + (i > 0 ? cF[i - 1] : 0) + (i + 1 < N1 ? cBk[i + 1] : h) - 10 * (cF[i] + cBk[i]);
    if (cB[0] !== 17) return step + 1;

    cf = 0; for (let i = 0; i < N1; i++) { const x = cB[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    cb = midHi; for (let i = N1 - 1; i >= 0; i--) { const x = cB[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) { const x = cB[i]; cU[i] = x + cF[i] - 10 * cBk[i]; cV[i] = x + cBk[i] - 10 * cF[i]; }
    if (cU[N] !== target) return step + 1;
    cZ[0] = 8; for (let i = 0; i < N; i++) cZ[i + 1] = cU[i] + cV[i + 1];

    cf = 0; for (let i = 0; i < N1; i++) { const x = cZ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    if (cF[N] !== bit) return step + 1;
    const hi2 = 1 - bit;
    cb = hi2; for (let i = N1 - 1; i >= 0; i--) { const x = cZ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) nxt[i] = 2 * cZ[i] + (i > 0 ? cF[i - 1] : 0) + (i + 1 < N1 ? cBk[i + 1] : hi2) - 10 * (cF[i] + cBk[i]);
    if (nxt[0] !== 17) return step + 1;

    const tmp = cur; cur = nxt; nxt = tmp;
    N++;
    const fDone = step + 1;
    if (fDone % 24 === 0) {
      let ok = true;
      for (let j = 0; j < N; j++) {
        const want = j < n ? a[j] : tile[(j - n) % 12];
        if (cur[j] !== want) { ok = false; break; }
      }
      if (ok) return 10000 + fDone;
    }
  }
  return maxFrames;
}

function main() {
  const left11 = buildLeftCore(11);
  const shaL11 = saveU64Table(path.join(CKPT, 'leftcore11.bin'), left11);
  console.log(`Saved checkpoints/leftcore11.bin (n=${left11.length}, sha256=${shaL11.slice(0, 16)}...)`);

  const r10 = buildRightDP10_all8();
  const shaR10 = {};
  for (let p = 0; p < 8; p++) {
    shaR10[p] = saveU64Table(path.join(CKPT, `rightdp10_p${p}.bin`), r10[p]);
  }
  console.log(`Saved checkpoints/rightdp10_p0..7.bin (p0 sha256=${shaR10[0].slice(0, 16)}...)`);

  // Independent exact join counts!
  const jc17 = exactJoinCount(left11, 11, r10[0], 10, 17);
  const jc18 = exactJoinCount(left11, 11, r10[0], 10, 18);
  const jc19 = exactJoinCount(left11, 11, r10[0], 10, 19);
  console.log('\nEXACT INDEPENDENT JOIN COUNTS (LeftCore[11] x RightDP[10][0]):');
  console.log('  n=17 (ov=4):', JSON.stringify(jc17));
  console.log('  n=18 (ov=3):', JSON.stringify(jc18));
  console.log('  n=19 (ov=2):', JSON.stringify(jc19));

  const jc_p16 = {};
  const jc_p17 = {};
  for (let p = 1; p < 8; p++) {
    jc_p16[p] = exactJoinCount(left11, 11, r10[p], 10, 16);
    jc_p17[p] = exactJoinCount(left11, 11, r10[p], 10, 17);
    console.log(`  phase t=${p} n=16 (ov=5): total=${Number(jc_p16[p].total).toLocaleString()} | n=17 (ov=4): total=${Number(jc_p17[p].total).toLocaleString()}`);
  }

  // Reproduce EXACT n=17, t=0 control!
  const t0 = Date.now();
  const ov = 4, tailLen = 6, divR = POW19_N[tailLen], modL = POW19_N[ov];
  const buckets = new Map();
  for (let i = 0; i < r10[0].length; i++) {
    const code = r10[0][i], key = Math.floor(code / divR);
    let b = buckets.get(key); if (!b) { b = []; buckets.set(key, b); }
    b.push(code % divR);
  }
  const cand = new Int32Array(17), tailBuf = new Int32Array(tailLen);
  let tested = 0, maxF = -1, bestA = null;
  const survived = new Array(73).fill(0);
  for (let i = 0; i < left11.length; i++) {
    const lc = left11[i], b = buckets.get(lc % modL);
    if (!b) continue;
    decodeN(lc, 11, cand);
    for (let bi = 0; bi < b.length; bi++) {
      decodeN(b[bi], tailLen, tailBuf);
      for (let j = 0; j < tailLen; j++) cand[11 + j] = tailBuf[j];
      tested++;
      const res = evalCapWithCodeCheck(cand, 17, 0, 72);
      if (res >= 10000) throw Error('Unexpected hit at n=17!');
      if (res - 1 > maxF) { maxF = res - 1; bestA = Array.from(cand); }
      for (let f = 0; f < res && f <= 72; f++) survived[f]++;
    }
  }
  const dt = ((Date.now() - t0) / 1000).toFixed(2);
  if (String(tested) !== jc17.total || tested !== 28419666 || maxF !== 12) {
    throw Error(`Control n=17 mismatch! tested=${tested} (exp 28419666), maxF=${maxF} (exp 12)`);
  }
  console.log(`\nCONTROL n=17 t=0 VERIFIED 100%: tested=${tested.toLocaleString()} maxF=${maxF} best=${JSON.stringify(bestA)} [${dt}s]`);

  const meta = {
    leftcore11: { size: left11.length, sha256: shaL11, orientation: 'units-first, A_0=17' },
    rightdp10: { sizes: r10.map(a => a.length), sha256: shaR10, orientation: 'units-first, right-anchored' },
    join_counts_t0: { n17: jc17, n18: jc18, n19: jc19 },
    join_counts_t1_7_n16: jc_p16,
    join_counts_t1_7_n17: jc_p17,
    control_n17_t0: {
      tested, max_frame_port_x: maxF, best_prefix: bestA,
      survived_nonzero: survived.slice(0, maxF + 2), elapsed_sec: Number(dt),
    },
  };
  fs.writeFileSync(path.join(CKPT, 'tables_manifest.json'), JSON.stringify(meta, null, 2));
  fs.appendFileSync(
    path.join(EV, 'coverage.jsonl'),
    JSON.stringify({
      batch_id: 'ctrl_w5_t0_n17',
      family: 'w5_I0', phase: 0, n: 17, clock: '24b (all b>=1, cap=72)',
      filter: 'LeftCore[11] x RightDP[10][0] (ov=4)',
      left_sha256: shaL11, right_sha256: shaR10[0],
      expected_count: tested, tested_count: tested,
      max_frame_port_x: maxF, best_prefix: bestA,
      exact_returns: 0, code_equalities: 0, capped_survivors: 0,
      status: 'verified_exclusion_control', elapsed_sec: Number(dt),
    }) + '\n'
  );
  console.log('Saved checkpoints/tables_manifest.json and logged control to evidence/coverage.jsonl!');
}

main();
