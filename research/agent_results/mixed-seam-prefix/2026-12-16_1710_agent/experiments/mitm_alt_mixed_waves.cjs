// Exact LeftCore[10] x RightDP MITM for ALL alternative reset-only complementary
// mixed-seam waves (w2_C33, w2_C1515, w7_A, w7_B, w3_C0_14_0) at n = 1..16,
// PLUS n = 1..9 across phases t0 = 1..7 of PRIMARY w5_I0!
// Includes mandatory self-test verifying exact reproduction of w5_I0 RightDP[8]!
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

// ---- Mixed-seam frame algebra (exact match to research/mixed_seam.py) ----
function scanArr(a, lo) {
  const out = new Array(a.length);
  let c = lo;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== 9) c = a[i] > 9 ? 1 : 0;
    out[i] = c;
  }
  return out;
}
function codesArr(a, lo = 0, hi = 0) {
  const f = scanArr(a, lo);
  const b = scanArr([...a].reverse(), hi).reverse();
  const u = a.map((x, i) => x + f[i] - 10 * b[i]);
  const v = a.map((x, i) => x + b[i] - 10 * f[i]);
  return [u, v];
}
function stayArr(a, lo = 0, hi = 0) {
  const f = scanArr(a, lo);
  const b = scanArr([...a].reverse(), hi).reverse();
  return a.map((x, i) => 2 * x + (i > 0 ? f[i - 1] : lo) + (i + 1 < a.length ? b[i + 1] : hi) - 10 * (f[i] + b[i]));
}
function internalArr(p) {
  const [u, v] = codesArr(p, 0, 0);
  const out = [];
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
function buildWaveSpec(name, C0) {
  const rows = [];
  let c = [...C0];
  const key0 = C0.join(',');
  while (true) {
    const st = frameStep(c);
    rows.push(st);
    c = st.nxt;
    if (c.join(',') === key0) break;
    if (rows.length > 64) throw Error(`Period too large for ${name}`);
  }
  const P = rows.length;
  const tileLen = 2 * (C0.length + 1);
  // Tile I_t = [9] + C_t + [9] + comp(C_t)
  const I_orbit = rows.map(r => [9, ...r.c, 9, ...r.c.map(x => 18 - x)]);
  const REQ = rows.map(r => [
    r.c[0] < 9 ? 1 : 0,
    9 - (r.b[0] - 9 * (r.b[0] > 9 ? 1 : 0)),
    r.z[0] < 9 ? 1 : 0,
  ]);
  const MID_HI = rows.map(r => (r.b[0] > 9 ? 1 : 0));
  const ALLOWED_X = rows.map((r, p) => {
    const [h, target] = REQ[p], midHi = MID_HI[p];
    const ok = [];
    for (let x = 0; x <= 18; x++) {
      if (x === 9 || (x > 9 ? 1 : 0) !== h) continue;
      const ql = x < 9 ? x + 10 : x - 10;
      const qhi = ql > 9 ? 1 : 0;
      let hit = false;
      for (let Fprev = 0; Fprev <= 1; Fprev++) {
        const bl = 2 * ql + Fprev + h - 10 * (qhi + qhi);
        if (bl < 0 || bl > 18) continue;
        const f2Max = bl === 9 ? 1 : 0;
        const b2 = bl === 9 ? midHi : (bl > 9 ? 1 : 0);
        for (let f2 = 0; f2 <= f2Max; f2++) {
          const cf2 = bl === 9 ? f2 : (bl > 9 ? 1 : 0);
          const uLast = bl + cf2 - 10 * b2;
          if (uLast === target) hit = true;
        }
      }
      if (hit) ok.push(x);
    }
    return ok;
  });
  const ALLOWED_MASK = ALLOWED_X.map(arr => arr.reduce((m, x) => m | (1 << x), 0));
  const gcd = (a, b) => (b === 0 ? a : gcd(b, a % b));
  const lcm = (a, b) => (a * b) / gcd(a, b);
  const minF = lcm(P, tileLen);
  const spec = { name, C0, P, tileLen, minF, I_orbit, REQ, MID_HI, ALLOWED_X, ALLOWED_MASK };
  // Sound all-time endpoint tightening (automatic generalization of EXCEPTIONAL_DYNAMICS.md §5!):
  // An endpoint x at phase p can only survive infinitely if it appears as the last entry of
  // some length-3 suffix reaching V_2[(p+1)%P] (where V_2 is length-2 suffixes reaching ALLOWED_X[(p+2)%P])!
  let changed = true;
  while (changed) {
    changed = false;
    // Build V2[p] = length-2 suffixes hitting ALLOWED_X[(p+1)%P]
    const V2 = [];
    for (let p = 0; p < P; p++) {
      const tgt = new Set(spec.ALLOWED_X[(p + 1) % P]);
      const cur = new Set();
      for (const x of spec.ALLOWED_X[p]) {
        for (let d = 0; d < 19; d++) {
          sArr[0] = d; sArr[1] = x;
          if (suffixHitsWave(spec, sArr, 2, p, tgt)) cur.add(d * 19 + x);
        }
      }
      V2.push(cur);
    }
    const nextAllowed = [];
    for (let p = 0; p < P; p++) {
      const tgt2 = V2[(p + 1) % P];
      const keep = [];
      for (const x of spec.ALLOWED_X[p]) {
        let ok = false;
        for (let d1 = 0; d1 < 19 && !ok; d1++) {
          for (let d0 = 0; d0 < 19 && !ok; d0++) {
            sArr[0] = d0; sArr[1] = d1; sArr[2] = x;
            if (suffixHitsWave(spec, sArr, 3, p, tgt2)) ok = true;
          }
        }
        if (ok) keep.push(x);
      }
      if (keep.length !== spec.ALLOWED_X[p].length) changed = true;
      nextAllowed.push(keep);
    }
    spec.ALLOWED_X = nextAllowed;
    spec.ALLOWED_MASK = nextAllowed.map(arr => arr.reduce((m, x) => m | (1 << x), 0));
  }
  return spec;
}

// ---- Build LeftCore[10] once ----
function buildLeftCore(maxL) {
  let core = Float64Array.from([17]);
  const pBuf = new Int32Array(12), fBuf = new Int32Array(12), bBuf = new Int32Array(12);
  const qBuf = new Int32Array(12), FBuf = new Int32Array(12), HBuf = new Int32Array(12);
  for (let L = 2; L <= maxL; L++) {
    const nNodes = core.length * 19;
    const cands = new Float64Array(nNodes);
    let idx = 0;
    for (let i = 0; i < core.length; i++) {
      const base = core[i] * 19;
      for (let d = 0; d < 19; d++) cands[idx++] = base + d;
    }
    const adjHead = new Int32Array(nNodes + 1);
    let edgeCap = nNodes * 3, adjBuf = new Int32Array(edgeCap), edgePos = 0;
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
    let cnt = 0; for (let i = 0; i < nNodes; i++) if (inCore[i]) cnt++;
    const nextCore = new Float64Array(cnt);
    let pos = 0; for (let i = 0; i < nNodes; i++) if (inCore[i]) nextCore[pos++] = cands[i];
    core = nextCore;
  }
  return core;
}

// ---- Generic RightDP for any reset-only mixed-seam wave ----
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

function buildRightDPWave(spec, maxL) {
  let V = spec.ALLOWED_X.map(arr => new Set(arr));
  for (let L = 2; L <= maxL; L++) {
    const Vnext = [];
    const baseMul = POW19[L - 1];
    for (let p = 0; p < spec.P; p++) {
      const tgt = V[(p + 1) % spec.P];
      const cur = new Set();
      for (const prev of V[p]) {
        decode(prev, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) {
          sArr[0] = d;
          if (suffixHitsWave(spec, sArr, L, p, tgt)) cur.add(d * baseMul + prev);
        }
      }
      Vnext.push(cur);
    }
    V = Vnext;
  }
  // Verify true wave suffix I_0[-maxL:] is in V[0]!
  const I0 = spec.I_orbit[0];
  let wc = 0;
  for (let i = 0; i < maxL; i++) wc = wc * 19 + I0[(I0.length * 10 - maxL + i) % I0.length];
  if (!V[0].has(wc)) throw Error(`Wave suffix missing for ${spec.name} at L=${maxL}!`);
  return V;
}

const cA = new Int32Array(160), cQ = new Int32Array(160), cB = new Int32Array(160);
const cZ = new Int32Array(160), cN = new Int32Array(160), cF = new Int32Array(160);
const cBk = new Int32Array(160), cU = new Int32Array(160), cV = new Int32Array(160);

function evalWaveCap(spec, a, n, t0 = 0, maxFrames = 72) {
  const P = spec.P, minF = spec.minF, Istart = spec.I_orbit[t0 % P], tLen = spec.tileLen;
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

    const tmp = cur; cur = nxt; nxt = tmp;
    N++;
    const fDone = step + 1;
    if (fDone % minF === 0) {
      let ok = true;
      for (let j = 0; j < N; j++) {
        const want = j < n ? a[j] : Istart[(j - n) % tLen];
        if (cur[j] !== want) { ok = false; break; }
      }
      if (ok) return 10000 + fDone;
    }
  }
  return maxFrames;
}

function searchSmallN(spec, maxN, t0, evDir) {
  // Exact exhaustive DFS for n = 1..maxN using LeftCore[n] or direct RightDP[n]
  const V = buildRightDPWave(spec, maxN);
  const res = [];
  const buf = new Int32Array(maxN);
  // Actually for n = 1..maxN, just check every element of V_L[t0] starting with 17!
  // Build V per length cleanly:
  let curV = spec.ALLOWED_X.map(arr => new Set(arr));
  for (let n = 1; n <= maxN; n++) {
    if (n > 1) {
      const Vnext = [], baseMul = POW19[n - 1];
      for (let p = 0; p < spec.P; p++) {
        const tgt = curV[(p + 1) % spec.P], cur = new Set();
        for (const prev of curV[p]) {
          decode(prev, n - 1, sArr.subarray(1, n));
          for (let d = 0; d < 19; d++) {
            sArr[0] = d;
            if (suffixHitsWave(spec, sArr, n, p, tgt)) cur.add(d * baseMul + prev);
          }
        }
        Vnext.push(cur);
      }
      curV = Vnext;
    }
    let tested = 0, maxF = -1;
    const hits = [];
    const leadMul = POW19[n - 1];
    for (const code of curV[t0]) {
      if (Math.floor(code / leadMul) !== 17) continue;
      decode(code, n, buf);
      tested++;
      const r = evalWaveCap(spec, buf, n, t0, Math.max(72, spec.minF * 3));
      if (r >= 10000) {
        const hit = { wave: spec.name, t0, n, frames: r - 10000, prefix: Array.from(buf.subarray(0, n)) };
        hits.push(hit);
        console.log(`!!! WITNESS HIT !!!`, JSON.stringify(hit));
        fs.writeFileSync(path.join(evDir, `WITNESS_${spec.name}_t${t0}_n${n}.json`), JSON.stringify(hit, null, 2));
      } else if (r - 1 > maxF) maxF = r - 1;
    }
    res.push({ n, tested, max_frame: maxF, hits: hits.length });
  }
  return res;
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  // Self-test on primary w5_I0!
  const w5 = buildWaveSpec('w5_I0', [11, 14, 12, 14, 11]);
  const w5_dp7 = buildRightDPWave(w5, 7);
  if (w5_dp7[0].size !== 7400) throw Error(`Self-test failed: w5 RightDP[7][0] = ${w5_dp7[0].size}, expected 7400`);
  console.log(`SELF-TEST OK: w5_I0 minF=${w5.minF}, RightDP[7][0]=${w5_dp7[0].size}`);

  // 1. Complete primary w5_I0 n=1..9 for ALL phases t0 = 1..7 (takes ~1s!)
  console.log('\n=== 1. PRIMARY w5_I0 n=1..9 across phases t0=1..7 ===');
  const w5SmallAll = {};
  {
    let curV = w5.ALLOWED_X.map(arr => new Set(arr));
    const buf = new Int32Array(10);
    for (let t0 = 1; t0 < 8; t0++) w5SmallAll[t0] = [];
    for (let n = 1; n <= 9; n++) {
      if (n > 1) {
        const Vnext = [], baseMul = POW19[n - 1];
        for (let p = 0; p < 8; p++) {
          const tgt = curV[(p + 1) % 8], cur = new Set();
          for (const prev of curV[p]) {
            decode(prev, n - 1, sArr.subarray(1, n));
            for (let d = 0; d < 19; d++) {
              sArr[0] = d;
              if (suffixHitsWave(w5, sArr, n, p, tgt)) cur.add(d * baseMul + prev);
            }
          }
          Vnext.push(cur);
        }
        curV = Vnext;
      }
      const leadMul = POW19[n - 1];
      for (let t0 = 1; t0 < 8; t0++) {
        let tested = 0, maxF = -1, hits = 0;
        for (const code of curV[t0]) {
          if (Math.floor(code / leadMul) !== 17) continue;
          decode(code, n, buf);
          tested++;
          const r = evalWaveCap(w5, buf, n, t0, 72);
          if (r >= 10000) {
            hits++;
            console.log(`!!! PRIMARY HIT t0=${t0} n=${n} !!!`, Array.from(buf.subarray(0, n)));
          } else if (r - 1 > maxF) maxF = r - 1;
        }
        w5SmallAll[t0].push({ n, tested, max_frame: maxF, hits });
      }
    }
    for (let t0 = 1; t0 < 8; t0++) {
      console.log(`  w5_I0 t0=${t0} n=1..9 max_frames=${JSON.stringify(w5SmallAll[t0].map(x => x.max_frame))}`);
    }
  }

  // 2. Build LeftCore[10] once
  const tL = Date.now();
  const left10 = buildLeftCore(10);
  console.log(`\nLeftCore[10] built: ${left10.length.toLocaleString()} [${((Date.now() - tL) / 1000).toFixed(2)}s]`);

  // 3. Exhaustive MITM on w7_A, w7_B, w2_C33, w2_C1515, w3_C0_14_0 for n = 1..15!
  // Put w7_A and w7_B FIRST (highest non-rigidity!), then w2_C33, w2_C1515, w3_C0_14_0!
  const waveDefs = [
    { name: 'w7_A',       C0: [6, 13, 6, 8, 6, 13, 6],    maxL2: 9, maxN: 15, maxF: 64 },
    { name: 'w7_B',       C0: [5, 10, 12, 14, 12, 10, 5], maxL2: 9, maxN: 15, maxF: 64 },
    { name: 'w2_C33',     C0: [3, 3],                     maxL2: 9, maxN: 15, maxF: 48 },
    { name: 'w2_C1515',   C0: [15, 15],                   maxL2: 9, maxN: 15, maxF: 48 },
    { name: 'w3_C0_14_0', C0: [0, 14, 0],                 maxL2: 8, maxN: 15, maxF: 72 },
  ];

  const allWaveResults = {};
  for (const wd of waveDefs) {
    const spec = buildWaveSpec(wd.name, wd.C0);
    console.log(`\n=== WAVE ${spec.name}: w=${wd.C0.length}, P=${spec.P}, tileLen=${spec.tileLen}, minF=${spec.minF}, allowed0=${JSON.stringify(spec.ALLOWED_X[0])} ===`);
    const tR = Date.now();
    // Build RightDP up to wd.maxL2 and check small n = 1..wd.maxL2 along the way!
    let V = spec.ALLOWED_X.map(arr => new Set(arr));
    const smallRes = [];
    const buf = new Int32Array(20);
    for (let L = 1; L <= wd.maxL2; L++) {
      if (L > 1) {
        const Vnext = [], baseMul = POW19[L - 1];
        for (let p = 0; p < spec.P; p++) {
          const tgt = V[(p + 1) % spec.P], cur = new Set();
          for (const prev of V[p]) {
            decode(prev, L - 1, sArr.subarray(1, L));
            for (let d = 0; d < 19; d++) {
              sArr[0] = d;
              if (suffixHitsWave(spec, sArr, L, p, tgt)) cur.add(d * baseMul + prev);
            }
          }
          Vnext.push(cur);
        }
        V = Vnext;
      }
      // Check small n = L for ALL starting phases t0 = 0..P-1!
      const leadMul = POW19[L - 1];
      let tested = 0, maxF = -1, hits = 0;
      for (let t0 = 0; t0 < spec.P; t0++) {
        for (const code of V[t0]) {
          if (Math.floor(code / leadMul) !== 17) continue;
          decode(code, L, buf);
          tested++;
          const r = evalWaveCap(spec, buf, L, t0, wd.maxF);
          if (r >= 10000) {
            hits++;
            const hit = { wave: spec.name, t0, n: L, frames: r - 10000, prefix: Array.from(buf.subarray(0, L)) };
            console.log(`!!! WITNESS HIT !!!`, JSON.stringify(hit));
            fs.writeFileSync(path.join(evDir, `WITNESS_${spec.name}_t${t0}_n${L}.json`), JSON.stringify(hit, null, 2));
          } else if (r - 1 > maxF) maxF = r - 1;
        }
      }
      smallRes.push({ n: L, tested, max_frame: maxF, hits, V0_size: V[0].size });
      if (L >= wd.maxL2 - 1) console.log(`  RightDP L=${L}: |V[0]|=${V[0].size.toLocaleString()} (small n=${L} maxF=${maxF}) [${((Date.now() - tR) / 1000).toFixed(2)}s]`);
      // Guard memory if |V[0]| gets huge
      if (V[0].size > 600000 && L < wd.maxL2) {
        console.log(`  Stopping RightDP early at L=${L} (|V[0]|=${V[0].size})`);
        wd.maxL2 = L;
        break;
      }
    }

    // MITM n = maxL2+1 .. maxN (for t0 = 0; and for P <= 2, ALL phases t0 = 0..P-1!)
    const L1 = 10, L2 = wd.maxL2;
    const mitmRes = [];
    const phasesToRun = spec.P <= 2 ? [...Array(spec.P).keys()] : [0];
    for (const t0 of phasesToRun) {
      const rightArr = Float64Array.from(V[t0]);
      for (let n = L2 + 1; n <= Math.min(wd.maxN, L1 + L2 - 1); n++) {
        const tN = Date.now();
        const ov = L1 + L2 - n, tailLen = L2 - ov;
        const divR = POW19[tailLen], modL = POW19[ov];
        const buckets = new Map();
        for (let i = 0; i < rightArr.length; i++) {
          const code = rightArr[i], key = Math.floor(code / divR);
          let b = buckets.get(key); if (!b) { b = []; buckets.set(key, b); }
          b.push(code % divR);
        }
        const cand = new Int32Array(n), tailBuf = new Int32Array(tailLen);
        let tested = 0, maxF = -1, bestP = null;
        const hits = [];
        for (let i = 0; i < left10.length; i++) {
          const lc = left10[i], b = buckets.get(lc % modL);
          if (!b) continue;
          decode(lc, L1, cand);
          for (let bi = 0; bi < b.length; bi++) {
            decode(b[bi], tailLen, tailBuf);
            for (let j = 0; j < tailLen; j++) cand[L1 + j] = tailBuf[j];
            tested++;
            const r = evalWaveCap(spec, cand, n, t0, wd.maxF);
            if (r >= 10000) {
              const hit = { wave: spec.name, t0, n, frames: r - 10000, prefix: Array.from(cand) };
              hits.push(hit);
              console.log(`!!! WITNESS HIT !!!`, JSON.stringify(hit));
              fs.writeFileSync(path.join(evDir, `WITNESS_${spec.name}_t${t0}_n${n}.json`), JSON.stringify(hit, null, 2));
            } else if (r - 1 > maxF) {
              maxF = r - 1;
              bestP = Array.from(cand);
            }
          }
        }
        const dt = ((Date.now() - tN) / 1000).toFixed(2);
        console.log(`  MITM ${spec.name} t0=${t0} n=${String(n).padStart(2)} (ov=${ov}): tested=${tested.toLocaleString().padStart(10)} maxF=${String(maxF).padStart(2)} hits=${hits.length} [${dt}s]`);
        mitmRes.push({ t0, n, ov, tested, max_frame: maxF, best_prefix: bestP, hits, sec: Number(dt) });
        if (Number(dt) > 120) {
          console.log(`  Stopping ${spec.name} t0=${t0} after n=${n} (${dt}s)`);
          break;
        }
      }
    }
    allWaveResults[spec.name] = { spec: { w: wd.C0.length, P: spec.P, tileLen: spec.tileLen, minF: spec.minF, C0: wd.C0 }, small: smallRes, mitm: mitmRes };
    fs.writeFileSync(path.join(evDir, 'mitm_alt_mixed_waves.json'), JSON.stringify({
      w5_small_t1_7: w5SmallAll,
      alt_waves: allWaveResults,
    }, null, 2));
  }

  console.log('\nDONE! Saved evidence/mitm_alt_mixed_waves.json');
}

main();
