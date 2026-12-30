// Pass 2 High-Cap Arbitrary-Width Closed-Clock Frontier Pusher (cap = 4,500,000, bound = 200)!
// Targets the remaining surviving capped/bound pairs from closed_clock_frontier_31.jsonl
// (starting with the breathing (0,2) past d=90 and the flattening peaks (1,10), (3,11), (0,11), (1,8), (9,11), (1,5), (11,11)...).
// Uses chunked 32-bit support(B) (<= 160 MB RAM) + full 48-step physical3() witness verification!
'use strict';

const fs = require('node:fs');
const path = require('node:path');

const ROOT = path.resolve(__dirname, '../../../../..');
const RUN = path.resolve(__dirname, '..');
const EV = path.join(RUN, 'evidence');

const { check, letters, encode, physical3 } = require(path.join(ROOT, 'research/backward_wave.cjs'));
const { size, denseStep } = require(path.join(ROOT, 'research/clock_histories.cjs'));
const { fuse, joinPaths } = require(path.join(ROOT, 'research/closed_clock.cjs'));
const saved = require(path.join(ROOT, 'research/clock_blocks_21.json'));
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
  const maxBytes = 160 * 1024 * 1024;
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
      const k = (s + step) % period;
      const nk = (k + 1) % period;
      const g = B[k];
      const prev = F[k];
      const next = F[nk];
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
      const k = (s + step) % period;
      const g = B[k];
      const prev = F[k];
      const kk = keep[k];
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

function oppositeLetter([u, F, r, h, e]) {
  return [9 - u, 1 - F, 1 - r, 1 - h, e === 2 ? 2 : 1 - e];
}

function buildPhys48Allowed(phys3) {
  const lookup = new Map(letters.map((z, i) => [z.join(), i]));
  const fwd = Array.from({ length: 4 }, () => new Set());
  const opp = Array.from({ length: 4 }, () => new Set());
  for (let t = 0; t < 4; t++) {
    for (const [, , [u, F, r, h, f]] of phys3[t]) {
      for (const e of [f, 2]) {
        const z = [u, F, r, h, e];
        const id = lookup.get(z.join());
        if (id !== undefined) fwd[t].add(id);
        const oid = lookup.get(oppositeLetter(z).join());
        if (oid !== undefined) opp[t].add(oid);
      }
    }
  }
  return { fwd, opp };
}

function checkFull48Witness(B, physSets, origin, shift) {
  const sub = Array.from({ length: 48 }, (_, st) => {
    const sl = B[(origin + st) % 48];
    const allow = st < 24 ? physSets.fwd[(st + origin + shift) % 4] : physSets.opp[(st + origin + shift) % 4];
    const out = [];
    for (let j = 0; j < sl.length; j += 4) {
      if (allow.has(sl[j + 2])) out.push(sl[j], sl[j + 1], sl[j + 2], 0);
    }
    return Int32Array.from(out);
  });
  let changed = true;
  while (changed) {
    changed = false;
    for (let t = 0; t < 48; t++) {
      const prev = sub[(t + 47) % 48], nxt = sub[(t + 1) % 48];
      const keepL = new Set(), keepR = new Set();
      for (let j = 0; j < prev.length; j += 4) keepL.add(prev[j + 1]);
      for (let j = 0; j < nxt.length; j += 4) keepR.add(nxt[j]);
      const g = sub[t], filt = [];
      for (let j = 0; j < g.length; j += 4) {
        if (keepL.has(g[j]) && keepR.has(g[j + 1])) filt.push(g[j], g[j + 1], g[j + 2], 0);
      }
      if (filt.length !== g.length) { sub[t] = Int32Array.from(filt); changed = true; }
    }
  }
  if (size(sub) === 0) return null;
  const core = supportChunked(renumberDense(sub));
  if (size(core) === 0) return null;
  const adj = core.map(g => {
    const m = new Map();
    for (let j = 0; j < g.length; j += 4) {
      if (!m.has(g[j])) m.set(g[j], []);
      m.get(g[j]).push([g[j + 1], g[j + 2]]);
    }
    return m;
  });
  const pathLbl = new Array(48);
  function dfs(st, v, start) {
    if (st === 48) return v === start;
    const edges = adj[st].get(v);
    if (!edges) return false;
    for (const [nv, lbl] of edges) {
      pathLbl[st] = lbl;
      if (dfs(st + 1, nv, start)) return true;
    }
    return false;
  }
  for (const start of adj[0].keys()) {
    if (dfs(0, start, start)) return pathLbl.map(id => letters[id]);
  }
  return null;
}

function followHighCap(i, j, cap, bound) {
  const t0 = Date.now();
  const phys3 = physical3();
  const physSets = buildPhys48Allowed(phys3);
  let B = W[i].concat(W[j]).map(z => Int32Array.of(0, 0, encode(z), 0));
  const nums = [];
  const phys24Hits = [];

  for (let d = 1; d <= bound; d++) {
    B = denseStep(B);
    if (d % 2 === 0 || d >= 15) B = fuse(B, true, 4);
    const nPre = size(B);
    if (d >= 12 && nPre > 0) {
      B = supportChunked(B);
      B = fuse(B, true, 3);
      let cur = size(B), prev = nPre, passes = 0;
      while (cur > 0 && cur * 20 < prev * 17 && passes < 3) {
        prev = cur;
        B = supportChunked(B);
        B = fuse(B, true, 3);
        cur = size(B);
        passes++;
      }
    }
    const nPost = size(B);
    if (d >= 26 && nPost > 0) {
      const test0 = joinPaths(B, phys3, 0, 24);
      const checks = [0, 1, 2, 3].map(test0);
      if (i !== j) {
        const test24 = joinPaths(B.slice(24), phys3, 0, 24);
        checks.push(...[0, 1, 2, 3].map(test24));
      }
      for (let idx = 0; idx < checks.length; idx++) {
        if (!checks[idx]) {
          const origin = idx < 4 ? 0 : 24;
          const shift = idx % 4;
          phys24Hits.push([d, origin, shift]);
          console.log(`    *** 24-STEP PHYSICAL HIT (${i},${j}) d=${d} origin=${origin} shift=${shift}! Testing 48-step... ***`);
          const w48 = checkFull48Witness(B, physSets, origin, shift);
          if (w48) {
            nums.push(nPost);
            return {
              pair: [i, j], status: 'witness48', last_d: d, peak: Math.max(...nums),
              last_e: nPost, phys24_hits: phys24Hits, witness: { d, m: d + 6, origin, shift, labels: w48 },
              nums, sec: Number(((Date.now() - t0) / 1000).toFixed(2)),
            };
          } else {
            console.log(`      -> 48-step closed walk EMPTY at d=${d} origin=${origin} shift=${shift}`);
          }
        }
      }
    }
    nums.push(nPost);
    if (d >= 20 || nPost === 0 || nPost > cap) {
      console.log(`  (${String(i).padStart(2)},${String(j).padStart(2)}) d=${String(d).padStart(3)} pre=${String(nPre).padStart(7)} post=${String(nPost).padStart(7)} [${((Date.now() - t0) / 1000).toFixed(1)}s]`);
    }
    if (nPost === 0) {
      return {
        pair: [i, j], status: 'dead', last_d: d, peak: Math.max(...nums),
        last_e: 0, phys24_hits: phys24Hits, nums, sec: Number(((Date.now() - t0) / 1000).toFixed(2)),
      };
    }
    if (nPost > cap) {
      return {
        pair: [i, j], status: 'capped', last_d: d, peak: Math.max(...nums),
        last_e: nPost, phys24_hits: phys24Hits, nums, sec: Number(((Date.now() - t0) / 1000).toFixed(2)),
      };
    }
  }
  return {
    pair: [i, j], status: 'bound', last_d: bound, peak: Math.max(...nums),
    last_e: nums[nums.length - 1], phys24_hits: phys24Hits, nums, sec: Number(((Date.now() - t0) / 1000).toFixed(2)),
  };
}

function main() {
  const cap = Number(process.argv[2] || 4500000);
  const bound = Number(process.argv[3] || 200);
  const outName = process.argv[4] || 'closed_clock_frontier_pass2_cap4p5m.jsonl';
  const pairArgs = process.argv.slice(5);
  const pairs = pairArgs.length
    ? pairArgs.map(s => s.split(',').map(Number))
    : [[1, 10], [3, 11], [0, 11], [1, 8], [9, 11], [1, 5], [11, 11], [0, 3], [3, 3], [9, 9], [3, 9], [1, 2], [1, 3], [1, 9], [1, 11], [0, 2]];

  const outPath = path.join(EV, outName);
  const covPath = path.join(EV, 'coverage.jsonl');
  console.log(`=== HIGH-CAP CLOSED_CLOCK PASS 2: ${pairs.length} pairs (cap=${cap}, bound=${bound}) ===`);
  for (let idx = 0; idx < pairs.length; idx++) {
    const [i, j] = pairs[idx];
    console.log(`\n--- [${idx + 1}/${pairs.length}] Pair (${i}, ${j}) ---`);
    const res = followHighCap(i, j, cap, bound);
    console.log(`>>> RESULT (${i},${j}): status=${res.status.toUpperCase()} last_d=${res.last_d} peak=${res.peak} last_e=${res.last_e} phys24_hits=${res.phys24_hits.length} [${res.sec}s]`);
    const rec = {
      batch_id: `closed_clock_pass2_${i}_${j}`,
      family: 'w5_I0_48pair_allwidths',
      pair: [i, j],
      status: res.status,
      last_d: res.last_d,
      peak: res.peak,
      last_e: res.last_e,
      phys24_hits: res.phys24_hits,
      sec: res.sec,
      nums: res.nums,
    };
    fs.appendFileSync(outPath, JSON.stringify(rec) + '\n');
    const covRec = { ...rec }; delete covRec.nums;
    fs.appendFileSync(covPath, JSON.stringify(covRec) + '\n');
    if (res.status === 'witness48') {
      const wFile = path.join(EV, `WITNESS_CLOSED_CLOCK_PASS2_${i}_${j}_d${res.witness.d}.json`);
      fs.writeFileSync(wFile, JSON.stringify(res.witness, null, 2));
      console.log(`!!! JACKPOT 48-STEP PHYSICAL WITNESS SAVED TO ${wFile} !!!`);
      break;
    }
  }
  console.log(`\nDONE HIGH-CAP PASS 2 -> ${outPath}`);
}

main();
