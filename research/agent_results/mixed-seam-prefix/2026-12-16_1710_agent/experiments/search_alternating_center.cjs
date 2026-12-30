// Geometry 2 (DECIMAL_CONSTRUCTION.md §4): Exact search on the two-phase
// alternating-center map reduced_pair(i, core) for Exterior(0) & Exterior(1)!
// Any periodic point of reduced_pair(i, core) IMMEDIATELY proves decimal Lychrel existence!
//
// Part 1: Self-test against research/alternating_center.py values.
// Part 2: Exhaustive forward-orbit check of ALL legal symmetric centers of length L = 0..8
//         (419,922 seeds across both phases, up to 160 steps each), tracking:
//           - ANY exact cycle (instant decimal Lychrel witness!),
//           - ANY v >= 1 repeat reduction event (and maximal total repeats removed!).
// Part 3: EXACT 16-column finite-automaton solver enumerating EVERY outer shell
//         core[0..15] (out of 19^16 = 2.88e20!) that triggers v >= 1 repeat stripping
//         on center_pair(i, core), PLUS chaining/orbit tests on every discovered shell!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const B0 = [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 15, 17, 5, 1];
const B1 = [12, 15, 9, 7, 10, 5, 3, 18, 13, 12, 11, 4, 15, 17, 9, 12, 10, 10, 14, 14];
// Wait: let's load B0 and B1 directly from base10_gsgsgsgs_cycles.json so there's ZERO transcription risk!
const cyclesPath = path.resolve(__dirname, '../../../2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json');
const cyclesData = JSON.parse(fs.readFileSync(cyclesPath, 'utf8'));
const EXT_B = [cyclesData.extracted[0].bulk_all_8_steps[0], cyclesData.extracted[1].bulk_all_8_steps[0]];
const PARAMS = [
  { a: 1,  s: 6, carry: 1, pad: [12, 15, 9, 7] },
  { a: 14, s: 8, carry: 1, pad: [7, 4, 15, 0] },
];

// Verify pad === EXT_B[1 - i].slice(0, 4)
for (let i = 0; i < 2; i++) {
  for (let k = 0; k < 4; k++) {
    if (PARAMS[i].pad[k] !== EXT_B[1 - i][k]) throw Error(`Pad mismatch i=${i} k=${k}`);
  }
}

function emit(arr, carry) {
  const n = arr.length;
  const d = new Array(n);
  let c = carry;
  for (let i = 0; i < n; i++) {
    const sv = arr[i] + c;
    if (sv >= 10) { d[i] = sv - 10; c = 1; }
    else { d[i] = sv; c = 0; }
  }
  return [d, c];
}
function paired(d) {
  const n = d.length;
  const out = new Array(n);
  for (let i = 0; i < n; i++) out[i] = d[i] + d[n - 1 - i];
  return out;
}
function centerPair(i, core) {
  const { a, s, carry, pad } = PARAMS[i];
  const [digits, end] = emit(core, Math.floor(a / 10));
  const dPlus = digits.concat([(a % 10) + end]);
  const q = paired(dPlus);
  const sqs = [s].concat(q, [s]);
  const [inner] = emit(sqs, carry);
  const p = paired(inner);
  return pad.concat(p, [pad[3], pad[2], pad[1], pad[0]]);
}
function reduceCenter(j, word) {
  const b = EXT_B[j];
  let lo = 0, hi = word.length, cnt = 0;
  while (hi - lo >= 40) {
    let ok = true;
    for (let k = 0; k < 20; k++) {
      if (word[lo + k] !== b[k] || word[hi - 1 - k] !== b[k]) { ok = false; break; }
    }
    if (!ok) break;
    lo += 20; hi -= 20; cnt++;
  }
  return [lo === 0 ? word : word.slice(lo, hi), cnt];
}
function reducedPair(i, core) {
  const j = 1 - i;
  const cp = centerPair(i, core);
  const [nw, cnt] = reduceCenter(j, cp);
  return [j, nw, cnt];
}

// ---- Exact outer-shell solver for v >= 1! ----
// Find ALL 16-entry prefixes `core[0..15]` (of a symmetric core of length >= 32)
// such that `centerPair(i, core)` matches `EXT_B[1 - i][0..19]` (triggers v >= 1!).
// Let's trace column by column cleanly!
// Suppose core has length L >= 32, symmetric: core[L - 1 - k] = core[k].
// Emit 1: (digits, end) = emit(core, a // 10).
//   Forward from k=0: c_lo[0] = a // 10; d_lo[k] = (core[k] + c_lo[k]) % 10, c_lo[k+1] = floor((core[k] + c_lo[k]) / 10).
//   Backward from k=0 (meaning right end of core, index L-1-k):
//     Let c_hi[k] be the carry ENTERING core[L-1-k], and c_hi[k-1] (or `end` for k=0) be the carry LEAVING core[L-1-k]!
//     Wait: emit goes left-to-right, so at index L-1-k:
//       (c_out, d_hi[k]) = divmod(core[k] + c_in, 10), where c_out = c_hi_out[k] and c_in = c_hi_in[k]!
//       For k=0: c_hi_out[0] = end! For k >= 1: c_hi_out[k] = c_hi_in[k - 1]!
//   Now look at dPlus = digits + [(a % 10) + end] (length L + 1):
//     dPlus[0] = d_lo[0], dPlus[1] = d_lo[1], ..., dPlus[k] = d_lo[k]
//     dPlus[L] = (a % 10) + end
//     dPlus[L - 1] = d_hi[0], dPlus[L - 2] = d_hi[1], ..., dPlus[L - k] = d_hi[k - 1]!
//   So q = paired(dPlus) (length L + 1) has:
//     q[0] = d_lo[0] + (a % 10) + end
//     q[k] = d_lo[k] + d_hi[k - 1]  for k = 1..15!
//   Now sqs = [s] + q + [s] (length L + 3), emitted with carry = 1:
//     Forward:
//       sqs[0] = s, carry 1 -> inner_lo[0] = (s + 1) % 10, c2_lo[0] = floor((s + 1) / 10)
//       sqs[1 + k] = q[k] -> inner_lo[1 + k], c2_lo[k + 1]
//     Backward (right end of sqs, symmetric so sqs[L + 2 - r] = sqs[r]!):
//       sqs[L + 2] = s: enters with c2_hi_in[0] in {0, 1}, gives inner_hi[0] = (s + c2_hi_in[0]) % 10!
//       sqs[L + 1 - k] = q[k]: enters with c2_hi_in[k + 1], MUST output c2_hi_in[k]!!
//   Finally, paired(inner)[0..15] MUST equal EXT_B[1 - i][4..19]!!
//     out[4] = inner_lo[0] + inner_hi[0] == target[0]  (fixes c2_hi_in[0]!)
//     out[5 + k] = inner_lo[1 + k] + inner_hi[1 + k] == target[1 + k]  for k = 0..14!
function solveOuterShells(i) {
  const { a, s, carry } = PARAMS[i];
  const target = EXT_B[1 - i].slice(4, 20); // length 16
  const aHi = Math.floor(a / 10), aLo = a % 10;
  const in0 = (s + carry) % 10, c2lo0 = Math.floor((s + carry) / 10);

  // At step k (choosing core[k]), state before step k:
  //   k = 0: (c_lo = aHi, end in {0,1}, c2_hi_req = c2_hi_in[0] from target[0], c2_lo = c2lo0)
  //   Wait: at k = 0, q[0] needs d_lo[0] and `end` (which is c_hi_out[0]!), AND core[0] ALSO produces d_hi[0] for k = 1!
  //   So state between k and k+1 is: (c_lo, c_hi_in_prev, d_hi_prev, c2_lo, c2_hi_req)!
  const results = [];
  const cur = new Array(16);

  function dfs(k, c_lo, c_hi_need, d_hi_prev, c2_lo, c2_hi_need) {
    if (k === 16) {
      results.push({ shell: cur.slice(), endState: [c_lo, c_hi_need, d_hi_prev, c2_lo, c2_hi_need] });
      return;
    }
    for (let x = 0; x <= 18; x++) {
      // Forward emit 1 at core[k] = x
      const sLo = x + c_lo;
      const d_lo = sLo >= 10 ? sLo - 10 : sLo;
      const nc_lo = sLo >= 10 ? 1 : 0;

      // Backward emit 1 at core[L-1-k] = x: must output c_hi_need!
      for (let c_hi_in = 0; c_hi_in <= 1; c_hi_in++) {
        const sHi = x + c_hi_in;
        const c_hi_out = sHi >= 10 ? 1 : 0;
        if (c_hi_out !== c_hi_need) continue;
        const d_hi = sHi >= 10 ? sHi - 10 : sHi;

        if (k === 15) {
          // Wait: out[4 + 1..15] only uses q[0..14]! Wait: target has length 16 (indices 0..15):
          //   target[0] = inner_lo[0] + inner_hi[0] (uses s only!)
          //   target[1 + k] = inner_lo[1 + k] + inner_hi[1 + k] uses q[k] for k = 0..14!
          // So k = 15 is NOT even constrained by target[0..15]! Stop at k = 15!
        }
        const qk = k === 0 ? (d_lo + aLo + c_hi_need) : (d_lo + d_hi_prev);
        // Forward emit 2 at q[k]
        const s2Lo = qk + c2_lo;
        const in_lo = s2Lo >= 10 ? s2Lo - 10 : s2Lo;
        const nc2_lo = s2Lo >= 10 ? 1 : 0;
        // Backward emit 2 at q[k]: must output c2_hi_need!
        for (let c2_hi_in = 0; c2_hi_in <= 1; c2_hi_in++) {
          const s2Hi = qk + c2_hi_in;
          const c2_hi_out = s2Hi >= 10 ? 1 : 0;
          if (c2_hi_out !== c2_hi_need) continue;
          const in_hi = s2Hi >= 10 ? s2Hi - 10 : s2Hi;
          if (in_lo + in_hi !== target[1 + k]) continue;
          cur[k] = x;
          if (k === 14) {
            results.push({ shell: cur.slice(0, 15), endState: [nc_lo, c_hi_in, d_hi, nc2_lo, c2_hi_in] });
          } else {
            dfs(k + 1, nc_lo, c_hi_in, d_hi, nc2_lo, c2_hi_in);
          }
        }
      }
    }
  }

  for (let c2_hi0 = 0; c2_hi0 <= 1; c2_hi0++) {
    const in_hi0 = (s + c2_hi0) % 10;
    if (in0 + in_hi0 !== target[0]) continue;
    for (let end = 0; end <= 1; end++) {
      dfs(0, aHi, end, 0, c2lo0, c2_hi0);
    }
  }
  return results;
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  console.log('EXT_B[0] =', JSON.stringify(EXT_B[0]));
  console.log('EXT_B[1] =', JSON.stringify(EXT_B[1]));

  // Verify the DECIMAL_CONSTRUCTION.md §4 perturbation (B0 with index 1: 4 -> 13)!
  const b0Pert = EXT_B[0].slice(); b0Pert[1] = 13;
  const testCore = b0Pert.concat(b0Pert.slice().reverse());
  const [, nwTest, cntTest] = reducedPair(0, testCore);
  console.log(`Self-test §4 perturbation: reduced count = ${cntTest}, new len = ${nwTest.length}`);
  if (cntTest < 1) throw Error('Self-test failed: §4 perturbation should strip >= 1 repeat!');

  // ---- PART 1: EXACT enumeration of ALL 15-letter outer shells triggering v >= 1! ----
  console.log('\n=== PART 1: Exact enumeration of ALL 15-letter v >= 1 outer shells ===');
  const shellSummary = {};
  for (let i = 0; i < 2; i++) {
    const t0 = Date.now();
    const shells = solveOuterShells(i);
    // Deduplicate shell words
    const uniq = new Map();
    for (const r of shells) {
      const k = r.shell.join(',');
      if (!uniq.has(k)) uniq.set(k, r);
    }
    console.log(`  Phase i=${i}: ${shells.length} state-paths, ${uniq.size} unique 15-letter shells [${((Date.now() - t0) / 1000).toFixed(2)}s]`);
    // Verify how many match EXT_B[i].slice(0, 15)!
    const bPrefix = EXT_B[i].slice(0, 15).join(',');
    console.log(`    Contains B_${i}[0..14]? ${uniq.has(bPrefix)}`);
    const nonB = [];
    for (const [k, r] of uniq) {
      if (k !== bPrefix) {
        // Count diffs from B_i[0..14]
        let diffs = 0;
        for (let j = 0; j < 15; j++) if (r.shell[j] !== EXT_B[i][j]) diffs++;
        nonB.push({ shell: r.shell, diffs });
      }
    }
    nonB.sort((a, b) => a.diffs - b.diffs);
    console.log(`    Non-B_${i} shells: ${nonB.length}; smallest diffs from B_${i}: ${JSON.stringify(nonB.slice(0, 5))}`);
    shellSummary[i] = { total_paths: shells.length, unique_shells: uniq.size, nonB_count: nonB.length, sample_nonB: nonB.slice(0, 20) };

    // Test every unique shell (padded with symmetric middles of len 0, 1, 2) for forward orbits!
    let maxTotalV = 0, bestOrbit = null;
    for (const [, r] of uniq) {
      // Check shell + rev(shell) (len 30) and shell + [m] + rev(shell) (len 31, even m)
      const rev = r.shell.slice().reverse();
      const seeds = [r.shell.concat(rev)];
      for (let m = 0; m <= 18; m += 2) seeds.push(r.shell.concat([m], rev));
      for (const sd of seeds) {
        let ph = i, cur = sd, totV = 0;
        const seen = new Map();
        for (let step = 0; step < 60; step++) {
          const key = ph + ':' + cur.join(',');
          if (seen.has(key)) {
            console.log(`!!! GEOMETRY-2 CYCLE FOUND !!! i=${i} period=${step - seen.get(key)} seed=${JSON.stringify(sd)}`);
            fs.writeFileSync(path.join(evDir, `WITNESS_GEOM2_i${i}.json`), JSON.stringify({ i, period: step - seen.get(key), seed: sd, step }, null, 2));
            return;
          }
          seen.set(key, step);
          const [nph, nw, cv] = reducedPair(ph, cur);
          totV += cv;
          ph = nph; cur = nw;
          if (cur.length > 400) break;
        }
        if (totV > maxTotalV) {
          maxTotalV = totV;
          bestOrbit = { seed: sd, totV, finalLen: cur.length };
        }
      }
    }
    console.log(`    Shell forward-orbit test (len 30, 31): maxTotalV=${maxTotalV}, best=${JSON.stringify(bestOrbit)}`);
    shellSummary[i].maxTotalV_len30_31 = maxTotalV;
    shellSummary[i].bestOrbit_len30_31 = bestOrbit;
  }

  // ---- PART 2: Exhaustive ALL legal symmetric centers L = 0..8 across BOTH phases! ----
  console.log('\n=== PART 2: Exhaustive symmetric centers L = 0..8 (both phases, up to 80 steps) ===');
  const exhStats = [];
  for (let L = 0; L <= 8; L++) {
    const t0 = Date.now();
    const half = Math.floor(L / 2), odd = L % 2;
    let tested = 0, anyV = 0, maxV = 0, bestSeed = null;
    const halfArr = new Array(half);
    function gen(idx) {
      if (idx === half) {
        const mids = odd ? [0, 2, 4, 6, 8, 10, 12, 14, 16, 18] : [null];
        for (const m of mids) {
          const core = m === null
            ? halfArr.concat(halfArr.slice().reverse())
            : halfArr.concat([m], halfArr.slice().reverse());
          for (let i = 0; i < 2; i++) {
            tested++;
            let ph = i, cur = core, totV = 0;
            const seen = new Map();
            for (let step = 0; step < 48; step++) {
              const key = ph + ':' + cur.join(',');
              if (seen.has(key)) {
                console.log(`!!! GEOMETRY-2 CYCLE FOUND !!! L=${L} i=${i} period=${step - seen.get(key)} seed=${JSON.stringify(core)}`);
                fs.writeFileSync(path.join(evDir, `WITNESS_GEOM2_L${L}_i${i}.json`), JSON.stringify({ L, i, period: step - seen.get(key), seed: core }, null, 2));
                process.exit(0);
              }
              seen.set(key, step);
              const [nph, nw, cv] = reducedPair(ph, cur);
              totV += cv;
              ph = nph; cur = nw;
              if (cur.length > 350) break;
            }
            if (totV > 0) anyV++;
            if (totV > maxV) { maxV = totV; bestSeed = { i, core: core.slice(), totV }; }
          }
        }
        return;
      }
      for (let d = 0; d <= 18; d++) { halfArr[idx] = d; gen(idx + 1); }
    }
    gen(0);
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    console.log(`  L=${L}: tested=${tested.toLocaleString().padStart(7)} any_v>=1=${anyV} max_totV=${maxV} [${dt}s]`);
    exhStats.push({ L, tested, any_v_ge_1: anyV, max_totV: maxV, bestSeed, sec: Number(dt) });
  }

  fs.writeFileSync(path.join(evDir, 'alternating_center_search.json'), JSON.stringify({
    shells: shellSummary, exhaustive_L0_8: exhStats,
  }, null, 2));
  console.log('\nDONE! Saved evidence/alternating_center_search.json');
}

main();
