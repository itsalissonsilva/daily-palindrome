// Priority 3A / Section 1 Follow-up (AGENT_GAP_REVIEW.md):
// Exact LeftCore[11] x RightDP[10] MITM for w7_A (t0=0, 1) and w7_B (t0=0, 1) at n = 15, 16!
// Explicitly tracks BOTH:
//   - Mod-3 residue filter required by AGENT_GAP_REVIEW.md §1 for F = 16b (3 not| b):
//     (16^F - 1) * S == 0 (mod 9) where S = 2*sum(A) + 18 + sum(C_{t0}),
//     forcing sum(A) == 1 (mod 3) for w7_A (both phases) and sum(A) == 2 (mod 3) for w7_B!
//   - Unrestricted returns for F = 48 (b = 3, where 3 | b removes the mod-3 restriction)!
// Run with: node --max-old-space-size=4096 mitm_w7_n16_mod3.cjs
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);
function decode(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}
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
  const nxt = stayArr(z, z[0] < 9 ? 1 : 0, z[z.length - 1] < 9 ? 1 : 0);
  return { c, q, b, z, nxt };
}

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

function buildWaveSpec(name, C0) {
  const rows = []; let c = [...C0]; const key0 = C0.join(',');
  while (true) { const st = frameStep(c); rows.push(st); c = st.nxt; if (c.join(',') === key0) break; }
  const P = rows.length, tileLen = 2 * (C0.length + 1);
  const I_orbit = rows.map(r => [9, ...r.c, 9, ...r.c.map(x => 18 - x)]);
  const C_sums = rows.map(r => r.c.reduce((a, b) => a + b, 0));
  // Required sum(A) mod 3 so that S = 2*sum(A) + 18 + sum(C) == 0 (mod 3) -> sum(A) == sum(C) (mod 3)!
  // Check: 2*sum(A) + sum(C) == 0 (mod 3) <=> sum(A) == sum(C) (mod 3)!
  const reqMod3 = C_sums.map(cs => cs % 3);
  const REQ = rows.map(r => [r.c[0] < 9 ? 1 : 0, 9 - (r.b[0] - 9 * (r.b[0] > 9 ? 1 : 0)), r.z[0] < 9 ? 1 : 0]);
  const MID_HI = rows.map(r => (r.b[0] > 9 ? 1 : 0));
  const ALLOWED_X = rows.map((r, p) => {
    const [h, target] = REQ[p], midHi = MID_HI[p], ok = [];
    for (let x = 0; x <= 18; x++) {
      if (x === 9 || (x > 9 ? 1 : 0) !== h) continue;
      const ql = x < 9 ? x + 10 : x - 10, qhi = ql > 9 ? 1 : 0;
      let hit = false;
      for (let Fprev = 0; Fprev <= 1; Fprev++) {
        const bl = 2 * ql + Fprev + h - 10 * (qhi + qhi);
        if (bl < 0 || bl > 18) continue;
        const f2Max = bl === 9 ? 1 : 0, b2 = bl === 9 ? midHi : (bl > 9 ? 1 : 0);
        for (let f2 = 0; f2 <= f2Max; f2++) {
          const cf2 = bl === 9 ? f2 : (bl > 9 ? 1 : 0);
          if (bl + cf2 - 10 * b2 === target) hit = true;
        }
      }
      if (hit) ok.push(x);
    }
    return ok;
  });
  const spec = { name, C0, P, tileLen, minF: 16, I_orbit, reqMod3, REQ, MID_HI, ALLOWED_X, ALLOWED_MASK: ALLOWED_X.map(a => a.reduce((m, x) => m | (1 << x), 0)) };
  let changed = true;
  while (changed) {
    changed = false;
    const V2 = [];
    for (let p = 0; p < P; p++) {
      const tgt = new Set(spec.ALLOWED_X[(p + 1) % P]), cur = new Set();
      for (const x of spec.ALLOWED_X[p]) for (let d = 0; d < 19; d++) { sArr[0] = d; sArr[1] = x; if (suffixHitsWave(spec, sArr, 2, p, tgt)) cur.add(d * 19 + x); }
      V2.push(cur);
    }
    const nextAllowed = [];
    for (let p = 0; p < P; p++) {
      const tgt2 = V2[(p + 1) % P], keep = [];
      for (const x of spec.ALLOWED_X[p]) {
        let ok = false;
        for (let d1 = 0; d1 < 19 && !ok; d1++) for (let d0 = 0; d0 < 19 && !ok; d0++) { sArr[0] = d0; sArr[1] = d1; sArr[2] = x; if (suffixHitsWave(spec, sArr, 3, p, tgt2)) ok = true; }
        if (ok) keep.push(x);
      }
      if (keep.length !== spec.ALLOWED_X[p].length) changed = true;
      nextAllowed.push(keep);
    }
    spec.ALLOWED_X = nextAllowed;
    spec.ALLOWED_MASK = nextAllowed.map(a => a.reduce((m, x) => m | (1 << x), 0));
  }
  return spec;
}

function buildLeftCore(maxL) {
  let core = Float64Array.from([17]);
  const pBuf = new Int32Array(12), fBuf = new Int32Array(12), bBuf = new Int32Array(12);
  const qBuf = new Int32Array(12), FBuf = new Int32Array(12), HBuf = new Int32Array(12);
  for (let L = 2; L <= maxL; L++) {
    const nNodes = core.length * 19, cands = new Float64Array(nNodes);
    let idx = 0; for (let i = 0; i < core.length; i++) { const b = core[i] * 19; for (let d = 0; d < 19; d++) cands[idx++] = b + d; }
    const adjHead = new Int32Array(nNodes + 1);
    let edgeCap = nNodes * 3, adjBuf = new Int32Array(edgeCap), edgePos = 0;
    const succTmp = new Int32Array(4);
    for (let i = 0; i < nNodes; i++) {
      adjHead[i] = edgePos; decode(cands[i], L, pBuf);
      let cf = 0; for (let j = 0; j < L; j++) { const x = pBuf[j]; if (x !== 9) cf = x > 9 ? 1 : 0; fBuf[j] = cf; }
      const bMax = pBuf[L - 1] === 9 ? 1 : 0; let sc = 0;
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
          if (to >= 0) { let dup = false; for (let k = 0; k < sc; k++) if (succTmp[k] === to) { dup = true; break; } if (!dup) succTmp[sc++] = to; }
        }
      }
      if (edgePos + sc > edgeCap) { const nb = new Int32Array(Math.floor(edgeCap * 1.5)); nb.set(adjBuf); adjBuf = nb; edgeCap = nb.length; }
      for (let k = 0; k < sc; k++) adjBuf[edgePos++] = succTmp[k];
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
          callE[cp - 1] = e + 1; const w = adjBuf[e];
          if (index[w] === -1) { index[w] = low[w] = curIdx++; stack[sp++] = w; onStack[w] = 1; callV[cp] = w; callE[cp++] = adjHead[w]; }
          else if (onStack[w] && index[w] < low[v]) low[v] = index[w];
        } else {
          cp--; if (cp > 0) { const par = callV[cp - 1]; if (low[v] < low[par]) low[par] = low[v]; }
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
    let cnt = 0; for (let i = 0; i < nNodes; i++) if (inCore[i]) cnt++;
    const nextCore = new Float64Array(cnt);
    let pos = 0; for (let i = 0; i < nNodes; i++) if (inCore[i]) nextCore[pos++] = cands[i];
    core = nextCore;
  }
  return core;
}

const cA = new Int32Array(160), cQ = new Int32Array(160), cB = new Int32Array(160);
const cZ = new Int32Array(160), cN = new Int32Array(160), cF = new Int32Array(160);
const cBk = new Int32Array(160), cU = new Int32Array(160), cV = new Int32Array(160);

function evalWaveCap(spec, a, n, t0, maxFrames = 64) {
  const P = spec.P, Istart = spec.I_orbit[t0 % P], tLen = spec.tileLen;
  for (let i = 0; i < n; i++) cA[i] = a[i];
  let cur = cA, nxt = cN, N = n;
  for (let step = 0; step < maxFrames; step++) {
    const tm = (t0 + step) % P, [h, target, bit] = spec.REQ[tm], midHi = spec.MID_HI[tm];
    if (cur[0] !== 17) return step;
    const last = cur[N - 1];
    if ((spec.ALLOWED_MASK[tm] & (1 << last)) === 0) return step;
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
    const tmp = cur; cur = nxt; nxt = tmp; N++;
    const fDone = step + 1;
    if (fDone % 16 === 0) {
      let ok = true;
      for (let j = 0; j < N; j++) if (cur[j] !== (j < n ? a[j] : Istart[(j - n) % tLen])) { ok = false; break; }
      if (ok) return 10000 + fDone;
    }
  }
  return maxFrames;
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  const tL = Date.now();
  const left11 = buildLeftCore(11);
  console.log(`LeftCore[11] built: ${left11.length.toLocaleString()} [${((Date.now() - tL) / 1000).toFixed(2)}s]`);

  // Note: wave B phase 0 = complement of wave A phase 1 (same periodic interior, different physical 17!),
  // so we check BOTH w7_A (t0=0, 1) and w7_B (t0=0, 1)!
  const waves = [
    buildWaveSpec('w7_A', [6, 13, 6, 8, 6, 13, 6]),
    buildWaveSpec('w7_B', [5, 10, 12, 14, 12, 10, 5]),
  ];

  const out = {};
  for (const spec of waves) {
    console.log(`\n=== ${spec.name} (reqMod3 for 3!|b = ${JSON.stringify(spec.reqMod3)}) ===`);
    // Build RightDP up to L = 9 (remember L=9 has ~1.6M for w7_A, so L=10 would be ~10M; use L1=11, L2=9 -> ov=4 for n=16!)
    // Wait: L1=11, L2=9 -> for n=16, ov = 11 + 9 - 16 = 4, tailLen = 5! Let's check candidate count:
    //   2.41M * 1.64M / 19^4 = 30.3M candidates -> ~7 minutes per phase, OR filter mod-3 FIRST for F=16,32 (10M -> ~2 min!)
    //   Better yet: check ALL candidates (unrestricted b>=1!) for w7_A t0=1 (the hottest one!) AND mod-3 filtered for all 4!
    let V = spec.ALLOWED_X.map(a => new Set(a));
    const tR = Date.now();
    for (let L = 2; L <= 9; L++) {
      const Vnext = [], baseMul = POW19[L - 1];
      for (let p = 0; p < 2; p++) {
        const tgt = V[1 - p], cur = new Set();
        for (const prev of V[p]) {
          decode(prev, L - 1, sArr.subarray(1, L));
          for (let d = 0; d < 19; d++) { sArr[0] = d; if (suffixHitsWave(spec, sArr, L, p, tgt)) cur.add(d * baseMul + prev); }
        }
        Vnext.push(cur);
      }
      V = Vnext;
    }
    console.log(`  RightDP[9]: |V[0]|=${V[0].size.toLocaleString()}, |V[1]|=${V[1].size.toLocaleString()} [${((Date.now() - tR) / 1000).toFixed(2)}s]`);

    const wRes = [];
    for (const t0 of [0, 1]) {
      const reqM3 = spec.reqMod3[t0];
      const rightArr = Float64Array.from(V[t0]);
      // Run n = 15 (fast sanity + mod-3 breakdown!) and n = 16 (ALL b>=1 unrestricted, tracking mod-3 separately!)
      for (const n of [15, 16]) {
        const tN = Date.now();
        const L1 = 11, L2 = 9, ov = L1 + L2 - n, tailLen = L2 - ov;
        const divR = POW19[tailLen], modL = POW19[ov];
        const buckets = new Map();
        for (let i = 0; i < rightArr.length; i++) {
          const code = rightArr[i], key = Math.floor(code / divR);
          let b = buckets.get(key); if (!b) { b = []; buckets.set(key, b); }
          b.push(code % divR);
        }
        const cand = new Int32Array(n), tailBuf = new Int32Array(tailLen);
        let testedAll = 0, testedM3 = 0, maxFAll = -1, maxFM3 = -1;
        let bestAll = null, bestM3 = null, ge16All = 0, ge16M3 = 0;
        const hits = [];
        for (let i = 0; i < left11.length; i++) {
          const lc = left11[i], b = buckets.get(lc % modL);
          if (!b) continue;
          decode(lc, L1, cand);
          let sLeft = 0; for (let j = 0; j < L1; j++) sLeft += cand[j];
          for (let bi = 0; bi < b.length; bi++) {
            decode(b[bi], tailLen, tailBuf);
            let sTot = sLeft;
            for (let j = 0; j < tailLen; j++) { const v = tailBuf[j]; cand[L1 + j] = v; sTot += v; }
            const isM3 = (sTot % 3) === reqM3;
            testedAll++; if (isM3) testedM3++;
            const r = evalWaveCap(spec, cand, n, t0, 64);
            if (r >= 10000) {
              const hit = { wave: spec.name, t0, n, frames: r - 10000, sumA: sTot, isM3, prefix: Array.from(cand) };
              hits.push(hit);
              console.log(`!!! W7 WITNESS HIT !!!`, JSON.stringify(hit));
              fs.writeFileSync(path.join(evDir, `WITNESS_${spec.name}_t${t0}_n${n}.json`), JSON.stringify(hit, null, 2));
            } else {
              const mf = r - 1;
              if (mf > maxFAll) { maxFAll = mf; bestAll = Array.from(cand); }
              if (mf >= 16) ge16All++;
              if (isM3) {
                if (mf > maxFM3) { maxFM3 = mf; bestM3 = Array.from(cand); }
                if (mf >= 16) ge16M3++;
              }
            }
          }
        }
        const dt = ((Date.now() - tN) / 1000).toFixed(2);
        console.log(`  ${spec.name} t0=${t0} n=${n}: all=${testedAll.toLocaleString()} (maxF=${maxFAll}, >=16:${ge16All}) | mod3=${testedM3.toLocaleString()} (maxF=${maxFM3}, >=16:${ge16M3}) hits=${hits.length} [${dt}s]`);
        wRes.push({ t0, n, reqMod3: reqM3, tested_all: testedAll, tested_mod3: testedM3, maxF_all: maxFAll, maxF_mod3: maxFM3, ge16_all: ge16All, ge16_mod3: ge16M3, best_all: bestAll, best_mod3: bestM3, hits, sec: Number(dt) });
      }
    }
    out[spec.name] = wRes;
    fs.writeFileSync(path.join(evDir, 'mitm_w7_n16_mod3.json'), JSON.stringify(out, null, 2));
  }
  console.log('\nDONE! Saved evidence/mitm_w7_n16_mod3.json');
}

main();
