"use strict";
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");

const dir = __dirname;
const model = JSON.parse(fs.readFileSync(path.join(dir, "model_data.json"), "utf8"));
const resultsPath = path.join(dir, "logs", "batch_results.jsonl");
const certDir = path.join(dir, "certificates");
fs.mkdirSync(certDir, { recursive: true });

// Merge all records per pair (initial + resumed runs)
const merged = new Map(); // "i,j" -> { pair, countsByDepth: Map, contactByDepth: Map, vanished_at, hits, runs: [] }

if (fs.existsSync(resultsPath)) {
  const lines = fs.readFileSync(resultsPath, "utf8").trim().split(/\r?\n/).filter(Boolean);
  for (const line of lines) {
    const rec = JSON.parse(line);
    const key = rec.pair.join(",");
    if (!merged.has(key)) {
      merged.set(key, {
        pair: rec.pair,
        countsByDepth: new Map(),
        contactByDepth: new Map(),
        vanished_at: null,
        hits: 0,
        runs: [],
      });
    }
    const m = merged.get(key);
    const startD = rec.resumed_from || 0;
    for (let k = 0; k < rec.counts.length; k++) {
      m.countsByDepth.set(startD + 1 + k, rec.counts[k]);
    }
    for (const [d, c0, c24] of rec.contact24 || []) {
      m.contactByDepth.set(d, [c0, c24]);
    }
    if (rec.vanished_at !== null) {
      if (m.vanished_at === null || rec.vanished_at < m.vanished_at) {
        m.vanished_at = rec.vanished_at;
      }
    }
    m.hits += rec.hits || 0;
    m.runs.push({
      resumed_from: startD,
      stopped_depth: rec.stopped_depth,
      vanished_at: rec.vanished_at,
      peak_edges: rec.peak_edges,
      elapsed_s: rec.elapsed_s,
    });
  }
}

const covLines = [];
const addCov = o => covLines.push(JSON.stringify(o));

// Baseline shared physical exclusions m <= 33 for all 55 orders
for (const [i, j] of model.remaining) {
  const ords = i === j ? [[i, j]] : [[i, j], [j, i]];
  for (const ord of ords) {
    addCov({
      rep: [i, j],
      order: ord,
      phase: "all4",
      pin_range: [0, 33],
      last_contact_depth: 27,
      last_graph_depth: 20,
      test_type: "baseline_shared_physical",
      outcome: "excluded",
      evidence: "research/canonical_cuts.json#widths",
    });
  }
}

let allWidthReps = 0, allWidthOrders = 0;
let openReps = 0, openOrders = 0;
let hitReps = 0;
const rows = [];

for (const [i, j] of model.remaining) {
  const key = `${i},${j}`;
  const mult = i === j ? 1 : 2;
  const ords = i === j ? [[i, j]] : [[i, j], [j, i]];
  const m = merged.get(key);

  let baseContact = 27; // m=33 from shared physical
  if (i === 5 && j === 9) baseContact = 28;
  if (i === 3 && j === 10) baseContact = 45;

  if (!m) {
    openReps++;
    openOrders += mult;
    rows.push({ pair: [i, j], mult, status: "open", first_open_m: baseContact + 7, max_contact_d: baseContact, stopped_d: 0, peak: 0 });
    continue;
  }

  const depths = [...m.countsByDepth.keys()].sort((a, b) => a - b);
  const maxD = depths.length ? depths[depths.length - 1] : 0;
  let peak = 0;
  for (const v of m.countsByDepth.values()) if (v > peak) peak = v;

  // Verify contiguous coverage from d = 1..maxD
  for (let d = 1; d <= maxD; d++) {
    if (!m.countsByDepth.has(d)) {
      throw new Error(`Gap in graph depths for (${i},${j}) at d=${d}`);
    }
  }

  // Compute max contiguous contact depth starting from 26 (or baseContact)
  let maxContigContact = baseContact;
  const contactMaxLen = [0, 0];
  for (let d = 26; d <= maxD; d++) {
    const val = m.countsByDepth.get(d);
    if (val === 0) break;
    if (m.contactByDepth.has(d)) {
      const [c0, c24] = m.contactByDepth.get(d);
      if (c0 <= 0 || c0 > 24 || c24 <= 0 || c24 > 24) {
        throw new Error(`Invalid contact24 at (${i},${j}) d=${d}: [${c0},${c24}]`);
      }
      if (c0 > contactMaxLen[0]) contactMaxLen[0] = c0;
      if (c24 > contactMaxLen[1]) contactMaxLen[1] = c24;
      if (d === maxContigContact + 1 || d <= baseContact) {
        if (d > maxContigContact) maxContigContact = d;
      }
    } else if (d > baseContact) {
      break;
    }
  }

  if (m.hits > 0) {
    hitReps++;
    rows.push({ pair: [i, j], mult, status: "CANDIDATE_HIT", max_contact_d: maxContigContact, stopped_d: maxD, peak });
  } else if (m.vanished_at !== null) {
    const D = m.vanished_at;
    // Verify EVERY d in 26..D-1 has non-zero contact24 <= 24 (or D <= 26, covered by baseContact >= 27)
    for (let d = 26; d < D; d++) {
      if (!m.contactByDepth.has(d)) {
        throw new Error(`Missing contact check for vanished (${i},${j}) at d=${d}`);
      }
    }
    allWidthReps++;
    allWidthOrders += mult;
    const certPath = path.join(certDir, `excl_${i}_${j}.json`);
    const countsArr = [];
    for (let d = 1; d <= D; d++) countsArr.push(m.countsByDepth.get(d));
    const contactsArr = [];
    for (let d = 26; d < D; d++) contactsArr.push([d, ...m.contactByDepth.get(d)]);
    const cert = {
      representative: [i, j],
      orders: ords,
      status: "excluded_all_width",
      vanished_depth: D,
      pins_excluded_by_emptiness: `m >= ${D + 6} (odd), m >= ${D + 5} (even)`,
      earlier_pins_checked: D > 26 ? `m = 32..${D + 5} via exact_cut contact24 (all 4 phases, both orders), m <= 33 via canonical_cuts.json#widths` : `m <= 33 via canonical_cuts.json#widths (D=${D} <= 26)`,
      max_contact24_steps: contactMaxLen,
      peak_edges: peak,
      input_hashes: model.hashes,
      replay_command: `exact_cut.exe model_data.txt run ${i} ${j} ${D + 5} ${Math.max(peak + 100000, 30000000)} 4 - -`,
      counts: countsArr,
      contact24: contactsArr,
    };
    fs.writeFileSync(certPath, JSON.stringify(cert, null, 2) + "\n", "utf8");
    for (let idx = 0; idx < ords.length; idx++) {
      addCov({
        rep: [i, j],
        order: ords[idx],
        phase: "all4",
        pin_range: [0, "infinity"],
        last_contact_depth: Math.max(baseContact, D - 1),
        last_graph_depth: D,
        test_type: "exact_cyclic_support_all_width",
        outcome: "excluded_all_width",
        max_contact24: contactMaxLen[idx],
        peak_edges: peak,
        evidence: `certificates/excl_${i}_${j}.json`,
      });
    }
    rows.push({ pair: [i, j], mult, status: "EXCLUDED_ALL_WIDTH", vanished_at: D, max_contact_d: Math.max(baseContact, D - 1), stopped_d: D, peak, contactMaxLen });
  } else {
    openReps++;
    openOrders += mult;
    for (let idx = 0; idx < ords.length; idx++) {
      if (maxContigContact > 27) {
        addCov({
          rep: [i, j],
          order: ords[idx],
          phase: "all4",
          pin_range: [32, maxContigContact + 6],
          last_contact_depth: maxContigContact,
          last_graph_depth: maxD,
          test_type: "exact_cyclic_support_finite_contact24",
          outcome: "excluded",
          max_contact24: contactMaxLen[idx],
          peak_edges: peak,
          evidence: "logs/batch_results.jsonl",
        });
      }
      addCov({
        rep: [i, j],
        order: ords[idx],
        phase: "all4",
        pin_range: [maxContigContact + 7, "infinity"],
        last_contact_depth: maxContigContact,
        last_graph_depth: maxD,
        test_type: "frontier",
        outcome: "open",
        peak_edges: peak,
        evidence: `checkpoints/pair_${i}_${j}_d${maxD}.bin`,
      });
    }
    rows.push({ pair: [i, j], mult, status: "open", first_open_m: maxContigContact + 7, max_contact_d: maxContigContact, stopped_d: maxD, peak });
  }
}

fs.writeFileSync(path.join(dir, "coverage.jsonl"), covLines.join("\n") + "\n", "utf8");
console.log(`Reconciliation: ${allWidthReps}/29 reps (${allWidthOrders}/55 orders) EXCLUDED ALL-WIDTH, ${openReps}/29 reps (${openOrders}/55 orders) open, ${hitReps} hits`);
for (const r of rows) {
  console.log(`  (${r.pair[0]},${r.pair[1]}) [${r.mult}]: ${r.status}` +
    (r.vanished_at ? ` vanish_d=${r.vanished_at} max_c24=${JSON.stringify(r.contactMaxLen)}` : ` open_m>=${r.first_open_m}`) +
    ` contact_d=${r.max_contact_d} stop_d=${r.stopped_d} peak=${r.peak}`);
}
