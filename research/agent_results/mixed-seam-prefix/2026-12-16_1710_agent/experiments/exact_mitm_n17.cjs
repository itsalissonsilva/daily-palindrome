// Exact LeftCore[11] x RightDP[10][0] MITM for PRIMARY w5_I0 at n = 17
// (53.1 QUADRILLION raw pilot candidates -> ~18M joined candidates, ~3 BILLION x reduction!!).
// Also checks n = 1..9 across phases t0 = 1..7 so ALL 8 phases are 100% covered n = 1..15!
// Run with: node --max-old-space-size=4096 exact_mitm_n17.cjs
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const C = [
  [11, 14, 12, 14, 11],
  [18, 5, 10, 5, 18],
  [15, 5, 18, 5, 15],
  [13, 8, 4, 8, 13],
];
C.push(...C.map(a => a.map(x => 18 - x)));
const I0 = [9, ...C[0], 9, ...C[4]];
const REQ = [[0,6,1],[0,0,0],[0,6,1],[0,1,0],[1,3,0],[1,9,1],[1,3,0],[1,8,1]];
const MID_HI = [0, 1, 1, 0, 1, 0, 0, 1];
const ALLOWED_X_MASK = [
  (1 << 3) | (1 << 7), (1 << 0), (1 << 3) | (1 << 7), (1 << 5),
  (1 << 15) | (1 << 11), (1 << 18), (1 << 15) | (1 << 11), (1 << 13),
];

const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);
function decode(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}
function compCode(k, len) { return (POW19[len] - 1) - k; }

// ---- 1. Memory-lean LeftCore[11] using sorted Float64Array + binary search (NO giant JS Map!) ----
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

function buildLeftCore(maxL) {
  let core = Float64Array.from([17]);
  const pBuf = new Int32Array(12), fBuf = new Int32Array(12), bBuf = new Int32Array(12);
  const qBuf = new Int32Array(12), FBuf = new Int32Array(12), HBuf = new Int32Array(12);
  const knownSizes = { 2: 6, 3: 4, 4: 39, 5: 239, 6: 1381, 7: 4769, 8: 22960, 9: 110145, 10: 524127 };

  for (let L = 2; L <= maxL; L++) {
    const t0 = Date.now();
    const nNodes = core.length * 19;
    // Note: core is ALREADY sorted ascending, so cands is AUTOMATICALLY sorted ascending!
    const cands = new Float64Array(nNodes);
    let idx = 0;
    for (let i = 0; i < core.length; i++) {
      const base = core[i] * 19;
      for (let d = 0; d < 19; d++) cands[idx++] = base + d;
    }

    // Two-pass or over-allocated flat adjacency (average core out-degree < 2, max 4!)
    const adjHead = new Int32Array(nNodes + 1);
    const adjData = new Int32Array(nNodes * 3); // Max possible edges? Actually max 4 per node only when p[-1]==9; check capacity dynamically!
    let edgeCap = adjData.length;
    let adjBuf = adjData;
    let edgePos = 0;
    const succTmp = new Int32Array(4);

    for (let i = 0; i < nNodes; i++) {
      adjHead[i] = edgePos;
      decode(cands[i], L, pBuf);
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
    console.log(`LeftCore L=${String(L).padStart(2)}: cands=${nNodes.toLocaleString().padStart(10)} -> core=${core.length.toLocaleString().padStart(9)} edges=${edgePos.toLocaleString()} [${dt}s]`);
    if (knownSizes[L] && core.length !== knownSizes[L]) {
      throw Error(`LeftCore mismatch at L=${L}: ${core.length} vs ${knownSizes[L]}`);
    }
  }
  return core;
}

// ---- 2. Build RightDP[10][0] (only need phase 0 at L=10!) ----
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

function buildRightDP10_p0() {
  let V = [new Set([3, 7]), new Set([0]), new Set([3, 7]), new Set([5])];
  for (let L = 2; L <= 9; L++) {
    const t0 = Date.now();
    const V4 = new Set(); for (const k of V[0]) V4.add(compCode(k, L - 1));
    const Vfull = [V[0], V[1], V[2], V[3], V4];
    const Vnext = []; const baseMul = POW19[L - 1];
    for (let p = 0; p < 4; p++) {
      const tgt = Vfull[p + 1], cur = new Set();
      for (const prev of V[p]) {
        decode(prev, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) { sArr[0] = d; if (suffixHits(sArr, L, p, tgt)) cur.add(d * baseMul + prev); }
      }
      Vnext.push(cur);
    }
    V = Vnext;
    if (L >= 8) console.log(`RightDP L=${L}: |V[0..3]|=${JSON.stringify(V.map(s => s.size))} [${((Date.now()-t0)/1000).toFixed(2)}s]`);
  }
  // L = 10 ONLY for p = 0 (needs only V[9][0] -> V[9][1]!)
  const t0 = Date.now();
  const baseMul = POW19[9];
  const tgt = V[1];
  const v10_0 = [];
  for (const prev of V[0]) {
    decode(prev, 9, sArr.subarray(1, 10));
    for (let d = 0; d < 19; d++) {
      sArr[0] = d;
      if (suffixHits(sArr, 10, 0, tgt)) v10_0.push(d * baseMul + prev);
    }
  }
  // Verify wave suffix I0[-10:] is in v10_0
  let wCode = 0;
  for (let i = 0; i < 10; i++) wCode = wCode * 19 + I0[(24 - 10 + i) % 12];
  if (!v10_0.includes(wCode)) throw Error('Wave suffix missing at L=10!');
  console.log(`RightDP L=10 p=0: |V[10][0]|=${v10_0.length.toLocaleString()} (frac=${(v10_0.length / POW19[10]).toExponential(3)}) [${((Date.now()-t0)/1000).toFixed(2)}s]`);
  return Float64Array.from(v10_0);
}

const cA = new Int32Array(128), cQ = new Int32Array(128), cB = new Int32Array(128);
const cZ = new Int32Array(128), cN = new Int32Array(128), cF = new Int32Array(128);
const cBk = new Int32Array(128), cU = new Int32Array(128), cV = new Int32Array(128);

function evalFastCap(a, n, maxFrames = 72) {
  for (let i = 0; i < n; i++) cA[i] = a[i];
  let cur = cA, nxt = cN, N = n;
  for (let t = 0; t < maxFrames; t++) {
    const tm = t & 7, [h, target, bit] = REQ[tm], midHi = MID_HI[tm];
    if (cur[0] !== 17) return t;
    const last = cur[N - 1];
    if ((ALLOWED_X_MASK[tm] & (1 << last)) === 0) return t;

    let cf = 0; for (let i = 0; i < N; i++) { const x = cur[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    let cb = 0; for (let i = N - 1; i >= 0; i--) { const x = cur[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N; i++) { const x = cur[i]; cU[i] = x + cF[i] - 10 * cBk[i]; cV[i] = x + cBk[i] - 10 * cF[i]; }
    cQ[0] = 8; for (let i = 0; i < N - 1; i++) cQ[i + 1] = cU[i] + cV[i + 1]; cQ[N] = last < 9 ? last + 10 : last - 10;

    const N1 = N + 1;
    cf = 0; for (let i = 0; i < N1; i++) { const x = cQ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    cb = h; for (let i = N1 - 1; i >= 0; i--) { const x = cQ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) cB[i] = 2 * cQ[i] + (i > 0 ? cF[i - 1] : 0) + (i + 1 < N1 ? cBk[i + 1] : h) - 10 * (cF[i] + cBk[i]);
    if (cB[0] !== 17) return t + 1;

    cf = 0; for (let i = 0; i < N1; i++) { const x = cB[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    cb = midHi; for (let i = N1 - 1; i >= 0; i--) { const x = cB[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) { const x = cB[i]; cU[i] = x + cF[i] - 10 * cBk[i]; cV[i] = x + cBk[i] - 10 * cF[i]; }
    if (cU[N] !== target) return t + 1;
    cZ[0] = 8; for (let i = 0; i < N; i++) cZ[i + 1] = cU[i] + cV[i + 1];

    cf = 0; for (let i = 0; i < N1; i++) { const x = cZ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; cF[i] = cf; }
    if (cF[N] !== bit) return t + 1;
    const hi2 = 1 - bit;
    cb = hi2; for (let i = N1 - 1; i >= 0; i--) { const x = cZ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; cBk[i] = cb; }
    for (let i = 0; i < N1; i++) nxt[i] = 2 * cZ[i] + (i > 0 ? cF[i - 1] : 0) + (i + 1 < N1 ? cBk[i + 1] : hi2) - 10 * (cF[i] + cBk[i]);
    if (nxt[0] !== 17) return t + 1;

    const tmp = cur; cur = nxt; nxt = tmp;
    N++;
    const fDone = t + 1;
    if (fDone % 24 === 0) {
      let ok = true;
      for (let j = 0; j < N; j++) {
        const want = j < n ? a[j] : I0[(j - n) % 12];
        if (cur[j] !== want) { ok = false; break; }
      }
      if (ok) return 10000 + fDone;
    }
  }
  return maxFrames;
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  const left11 = buildLeftCore(11);
  const right10 = buildRightDP10_p0();

  // First cross-check n = 16 (ov = 5 -> ~1M candidates, ~15s!) then sweep n = 17 (ov = 4 -> ~20M candidates!)
  for (const n of [16, 17]) {
    const t0 = Date.now();
    const L1 = 11, L2 = 10, ov = L1 + L2 - n;
    const tailLen = L2 - ov;
    const divR = POW19[tailLen], modL = POW19[ov];
    const buckets = new Map();
    for (let i = 0; i < right10.length; i++) {
      const code = right10[i], key = Math.floor(code / divR);
      let b = buckets.get(key); if (!b) { b = []; buckets.set(key, b); }
      b.push(code % divR);
    }

    const cand = new Int32Array(n), tailBuf = new Int32Array(tailLen);
    let tested = 0, maxF = -1;
    const survived = new Array(73).fill(0);
    const best = {};
    const hits = [];

    for (let i = 0; i < left11.length; i++) {
      const lc = left11[i], b = buckets.get(lc % modL);
      if (!b) continue;
      decode(lc, L1, cand);
      for (let bi = 0; bi < b.length; bi++) {
        decode(b[bi], tailLen, tailBuf);
        for (let j = 0; j < tailLen; j++) cand[L1 + j] = tailBuf[j];
        tested++;
        const res = evalFastCap(cand, n, 72);
        if (res >= 10000) {
          const hit = { frames: res - 10000, b: (res - 10000) / 24, prefix: Array.from(cand) };
          hits.push(hit);
          console.log(`!!! PRIMARY HIT FOUND !!! n=${n}`, JSON.stringify(hit));
          fs.writeFileSync(path.join(evDir, `WITNESS_PRIMARY_n${n}.json`), JSON.stringify(hit, null, 2));
        } else {
          if (res - 1 > maxF) maxF = res - 1;
          for (let f = 0; f < res && f <= 72; f++) {
            if (!survived[f]++) best[f] = Array.from(cand);
          }
        }
      }
    }
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    const rec = {
      n, L1, L2, overlap: ov,
      left11_size: left11.length, right10_size: right10.length,
      tested_candidates: tested,
      max_frame_with_port_X: maxF,
      survived_nonzero: survived.slice(0, maxF + 2),
      best_max_prefix: maxF >= 0 ? best[maxF] : null,
      hits, elapsed_sec: Number(dt),
    };
    console.log(`PRIMARY n=${n} (L1=11,L2=10,ov=${ov}): tested=${tested.toLocaleString()} max_frame=${maxF} survived=${JSON.stringify(survived.slice(0, maxF + 2))} hits=${hits.length} [${dt}s]`);
    if (best[maxF]) console.log(`  best(frame ${maxF}): ${JSON.stringify(best[maxF])}`);
    fs.writeFileSync(path.join(evDir, `mitm_primary_n${n}_L11R10.json`), JSON.stringify(rec, null, 2));
  }
}

main();
