// Exact LeftCore[10] x RightDP[9][t0] MITM search across ALL 8 STARTING PHASES
// t0 = 0, 1, 2, 3, 4, 5, 6, 7 of the primary w5_I0 wave (n = 10..15, b = 1, 2, 3)!
// Note: a witness of length n at phase t0 corresponds to a phase-0 witness of length
// n + ((8 - t0) % 8) (up to n = 22 at phase 0!).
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
const IT = C.map((c, t) => [9, ...c, 9, ...C[(t + 4) % 8]]);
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

// Build LeftCore[10] (already cross-checked against Python through L=9 and exact_mitm_n16 at L=10)
function buildLeftCore(maxL) {
  let core = [17];
  const pBuf = new Int32Array(12), fBuf = new Int32Array(12), bBuf = new Int32Array(12);
  const qBuf = new Int32Array(12), FBuf = new Int32Array(12), HBuf = new Int32Array(12);
  for (let L = 2; L <= maxL; L++) {
    const nNodes = core.length * 19;
    const cands = new Float64Array(nNodes);
    const idxMap = new Map();
    let idx = 0;
    for (let i = 0; i < core.length; i++) {
      const base = core[i] * 19;
      for (let d = 0; d < 19; d++) { const code = base + d; cands[idx] = code; idxMap.set(code, idx++); }
    }
    const adjHead = new Int32Array(nNodes + 1), adjData = new Int32Array(nNodes * 4);
    let edgePos = 0; const succTmp = new Int32Array(4);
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
          const to = idxMap.get(nxtCode);
          if (to !== undefined) {
            let dup = false; for (let k = 0; k < sc; k++) if (succTmp[k] === to) { dup = true; break; }
            if (!dup) succTmp[sc++] = to;
          }
        }
      }
      for (let k = 0; k < sc; k++) adjData[edgePos++] = succTmp[k];
    }
    adjHead[nNodes] = edgePos;
    const index = new Int32Array(nNodes).fill(-1), low = new Int32Array(nNodes);
    const onStack = new Uint8Array(nNodes), stack = new Int32Array(nNodes);
    const callV = new Int32Array(nNodes), callE = new Int32Array(nNodes), inCore = new Uint8Array(nNodes);
    let sp = 0, curIdx = 0;
    for (let start = 0; start < nNodes; start++) {
      if (index[start] !== -1) continue;
      let cp = 1; callV[0] = start; callE[0] = adjHead[start];
      index[start] = low[start] = curIdx++; stack[sp++] = start; onStack[start] = 1;
      while (cp > 0) {
        const v = callV[cp - 1], e = callE[cp - 1];
        if (e < adjHead[v + 1]) {
          callE[cp - 1] = e + 1; const w = adjData[e];
          if (index[w] === -1) { index[w] = low[w] = curIdx++; stack[sp++] = w; onStack[w] = 1; callV[cp] = w; callE[cp++] = adjHead[w]; }
          else if (onStack[w] && index[w] < low[v]) low[v] = index[w];
        } else {
          cp--;
          if (cp > 0) { const par = callV[cp - 1]; if (low[v] < low[par]) low[par] = low[v]; }
          if (low[v] === index[v]) {
            const cs = sp; let cl = 0;
            while (true) { const w = stack[--sp]; onStack[w] = 0; cl++; if (w === v) break; }
            let nt = cl > 1;
            if (!nt) for (let ei = adjHead[v]; ei < adjHead[v + 1]; ei++) if (adjData[ei] === v) { nt = true; break; }
            if (nt) for (let k = sp; k < cs; k++) inCore[stack[k]] = 1;
          }
        }
      }
    }
    const nextCore = [];
    for (let i = 0; i < nNodes; i++) if (inCore[i]) nextCore.push(cands[i]);
    core = nextCore;
  }
  console.log(`Built LeftCore[${maxL}]: ${core.length.toLocaleString()}`);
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

function buildRightDP9All() {
  let V = [new Set([3, 7]), new Set([0]), new Set([3, 7]), new Set([5])];
  for (let L = 2; L <= 9; L++) {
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
  }
  const res = V.map(s => Array.from(s));
  for (let p = 0; p < 4; p++) res.push(res[p].map(k => compCode(k, 9)));
  console.log(`Built RightDP[9] all 8 phases: sizes=${JSON.stringify(res.map(a => a.length))}`);
  return res;
}

const cA = new Int32Array(128), cQ = new Int32Array(128), cB = new Int32Array(128);
const cZ = new Int32Array(128), cN = new Int32Array(128), cF = new Int32Array(128);
const cBk = new Int32Array(128), cU = new Int32Array(128), cV = new Int32Array(128);

function evalPhaseCap(a, n, t0, maxFrames = 72) {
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
  const evDir = path.resolve(__dirname, '../evidence');
  const left10 = buildLeftCore(10);
  const right9All = buildRightDP9All();
  const summary = [];

  for (let t0 = 1; t0 < 8; t0++) {
    const right9 = right9All[t0];
    for (let n = 10; n <= 15; n++) {
      const startMs = Date.now();
      const L1 = 10, L2 = 9, ov = L1 + L2 - n;
      const tailLen = L2 - ov;
      const divR = POW19[tailLen], modL = POW19[ov];
      const buckets = new Map();
      for (let i = 0; i < right9.length; i++) {
        const code = right9[i], key = Math.floor(code / divR);
        let b = buckets.get(key); if (!b) { b = []; buckets.set(key, b); }
        b.push(code % divR);
      }
      const cand = new Int32Array(n), tailBuf = new Int32Array(tailLen);
      let tested = 0, maxF = -1, bestA = null;
      for (let i = 0; i < left10.length; i++) {
        const lc = left10[i], b = buckets.get(lc % modL);
        if (!b) continue;
        decode(lc, L1, cand);
        for (let bi = 0; bi < b.length; bi++) {
          decode(b[bi], tailLen, tailBuf);
          for (let j = 0; j < tailLen; j++) cand[L1 + j] = tailBuf[j];
          tested++;
          const res = evalPhaseCap(cand, n, t0, 72);
          if (res >= 10000) {
            const hit = { t0, n, frames: res - 10000, prefix: Array.from(cand), C_start: C[t0], tile: IT[t0] };
            console.log('!!! PHASE HIT FOUND !!!', JSON.stringify(hit));
            fs.writeFileSync(path.join(evDir, `WITNESS_PRIMARY_t${t0}_n${n}.json`), JSON.stringify(hit, null, 2));
            process.exit(0);
          }
          if (res - 1 > maxF) { maxF = res - 1; bestA = Array.from(cand); }
        }
      }
      const dt = ((Date.now() - startMs) / 1000).toFixed(2);
      console.log(`PHASE t0=${t0} n=${String(n).padStart(2)} (ov=${ov}): tested=${tested.toLocaleString().padStart(10)} max_frame=${String(maxF).padStart(2)} [${dt}s]`);
      summary.push({ t0, n, ov, tested, max_frame_with_port_X: maxF, bestA, sec: Number(dt) });
    }
  }
  fs.writeFileSync(path.join(evDir, 'mitm_primary_all8phases_n10_15.json'), JSON.stringify(summary, null, 2));
}

main();
