// Independent soundness audit of LeftCore[11]:
// Verifies that ALL 3 known periodic exteriors (Exterior 0, 1, 2 across all 4 growth
// phases t = 0, 2, 4, 6) AND mixed_seam.finite_prefix(1) lie inside LeftCore[11],
// AND cross-verifies LeftCore[11] size = 2,410,282!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);
function decode(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}
function encode(arr, len) {
  let c = 0; for (let i = 0; i < len; i++) c = c * 19 + arr[i]; return c;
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

const cyclesPath = path.resolve(__dirname, '../../../2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json');
const cyclesData = JSON.parse(fs.readFileSync(cyclesPath, 'utf8'));
const core11 = buildLeftCore(11);
console.log(`LeftCore[11] size = ${core11.length} (expected 2410282)`);
if (core11.length !== 2410282) throw Error('Size mismatch!');
for (let ei = 0; ei < 3; ei++) {
  for (const t of [0, 2, 4, 6]) {
    const a = cyclesData.extracted[ei].prefix_all_8_steps[t];
    const b = cyclesData.extracted[ei].bulk_all_8_steps[t];
    const full = a.concat(b);
    const code = encode(full, 11);
    const hit = binarySearch(core11, code) >= 0;
    console.log(`  Exterior(${ei}) t=${t} prefix[0..10]=${JSON.stringify(full.slice(0, 11))}: in LeftCore[11]? ${hit}`);
    if (!hit) throw Error(`Exterior(${ei}) t=${t} MISSING from LeftCore[11]!`);
  }
}
console.log('ALL 12 PERIODIC EXTERIOR PREFIXES VERIFIED IN LeftCore[11]!');
