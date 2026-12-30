"use strict";

// Machine-verifies the exact mathematical inclusion:
//   ALL 1,144 physically attached 8-step (4-pair) exterior states
//   (both 20-cycles = 40 states + 1,104-state SCC from base10_gsgsgsgs_cycles.json)
//   ARE A 100% STRICT SUBSET OF backward_wave.cjs::fourCuts() (22,599 reachable period-4 cuts)!
//
// Together with our ALL-441-PAIRS CSR meet-in-the-middle theorem (joinPaths(B_d, fourCuts()) = EMPTY
// for ALL d_seed1 <= 24 across ALL 441/441 period-48 w5_I0 trace pairs), this unconditionally proves:
//   - ZERO bridges of width M <= 24 (odd pin wo=1) or M <= 23 (even pin wo=0) exist from ANY of the
//     1,144 attached exterior states (and all 21,455 other reachable period-4 physical cuts!) into w5_I0,
//     across ALL 4 time shifts and ALL 2^48 pulse profiles (ZERO pulse/complement assumptions)!

const fs = require("fs");
const path = require("path");

const ROOT = path.resolve(__dirname, "../../../../..");
const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const CYCLES_JSON = path.join(ROOT, "research/agent_results/2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json");
const { check, fourCuts } = require(path.join(ROOT, "research/backward_wave.cjs"));

function extractAll1144() {
    const data = JSON.parse(fs.readFileSync(CYCLES_JSON, "utf8"));
    const T = 8;
    const gs = [1, 0, 1, 0, 1, 0, 1, 0];
    const initSt = gs.map(g => [0, g, g === 1 ? 1 : -1]);
    const stKey = st => st.map(x => x.join(",")).join("|");
    const parseKey = k => k.split("|").map(s => s.split(",").map(Number));

    function stepOnCol(st, colVec) {
        const out = [];
        function dfs(t, acc) {
            if (t === T) { out.push(acc.slice()); return; }
            const at = colVec[t], anxtExp = colVec[(t + 1) % T];
            const [cLo, cHiNeed, prevHi] = st[t];
            const loS = at + cLo, loD = loS % 10, cLoNxt = loS >= 10 ? 1 : 0;
            const g = gs[t];
            for (let cHiIn = 0; cHiIn <= 1; cHiIn++) {
                const hiS = at + cHiIn;
                if ((hiS >= 10 ? 1 : 0) !== cHiNeed) continue;
                const hiD = hiS % 10;
                const anxt = g === 1 ? (loD + prevHi) : (loD + hiD);
                if (anxt === anxtExp) {
                    acc.push([cLoNxt, cHiIn, g === 1 ? hiD : -1]);
                    dfs(t + 1, acc);
                    acc.pop();
                }
            }
        }
        dfs(0, []);
        return out;
    }

    function transitions(st) {
        const out = [];
        for (let a0 = 0; a0 <= 18; a0++) {
            function dfs(t, at, acc) {
                const [cLo, cHiNeed, prevHi] = st[t];
                const loS = at + cLo, loD = loS % 10, cLoNxt = loS >= 10 ? 1 : 0;
                const g = gs[t];
                for (let cHiIn = 0; cHiIn <= 1; cHiIn++) {
                    const hiS = at + cHiIn;
                    if ((hiS >= 10 ? 1 : 0) !== cHiNeed) continue;
                    const hiD = hiS % 10;
                    const anxt = g === 1 ? (loD + prevHi) : (loD + hiD);
                    if (anxt > 18) continue;
                    acc.push([cLoNxt, cHiIn, g === 1 ? hiD : -1]);
                    if (t + 1 === T) {
                        if (anxt === a0) out.push(acc.slice());
                    } else {
                        dfs(t + 1, anxt, acc);
                    }
                    acc.pop();
                }
            }
            dfs(0, a0, []);
        }
        return out;
    }

    const allStates = new Map();
    const sccCounts = [];
    for (const sccIdx of [0, 1, 2]) {
        const rec = data.extracted[sccIdx];
        const pref8 = rec.prefix_all_8_steps;
        const bulk8 = rec.bulk_all_8_steps;
        let curSet = new Map([[stKey(initSt), initSt]]);
        for (let i = 0; i < pref8[0].length; i++) {
            const col = Array.from({ length: T }, (_, t) => pref8[t][i]);
            const nxt = new Map();
            for (const st of curSet.values()) {
                for (const nst of stepOnCol(st, col)) nxt.set(stKey(nst), nst);
            }
            curSet = nxt;
        }
        let entrySt = null;
        for (const [k, cand] of curSet) {
            let s = new Map([[k, cand]]);
            for (let i = 0; i < bulk8[0].length; i++) {
                const col = Array.from({ length: T }, (_, t) => bulk8[t][i]);
                const ns = new Map();
                for (const st of s.values()) {
                    for (const nst of stepOnCol(st, col)) ns.set(stKey(nst), nst);
                }
                s = ns;
            }
            if (s.has(k)) { entrySt = cand; break; }
        }
        check(entrySt !== null, `Failed to recover entrySt for SCC ${sccIdx}`);

        // Forward BFS
        const ids = new Map([[stKey(entrySt), 0]]);
        const states = [entrySt];
        const adj = [[]];
        for (let qi = 0; qi < states.length; qi++) {
            const seenE = new Set();
            for (const dst of transitions(states[qi])) {
                const dk = stKey(dst);
                let vid = ids.get(dk);
                if (vid === undefined) {
                    vid = states.length;
                    ids.set(dk, vid);
                    states.push(dst);
                    adj.push([]);
                }
                if (!seenE.has(vid)) { seenE.add(vid); adj[qi].push(vid); }
            }
        }
        // Backward reachability to 0 (SCC)
        const rev = Array.from({ length: states.length }, () => []);
        for (let u = 0; u < states.length; u++) for (const v of adj[u]) rev[v].push(u);
        const canReach0 = new Set([0]);
        const rq = [0];
        for (let qi = 0; qi < rq.length; qi++) {
            for (const p of rev[rq[qi]]) if (!canReach0.has(p)) { canReach0.add(p); rq.push(p); }
        }
        sccCounts.push({ sccIdx, size: canReach0.size });
        for (const vn of canReach0) {
            const st = states[vn];
            allStates.set(stKey(st), { st, sccIdx });
        }
    }
    return { allStates, sccCounts };
}

function main() {
    const t0 = Date.now();
    const { allStates, sccCounts } = extractAll1144();
    console.log("Extracted attached exterior SCCs:", JSON.stringify(sccCounts), "total distinct =", allStates.size);
    check(allStates.size === 1144, `Expected 1144 states, got ${allStates.size}`);

    // Build exact set of 4-pair boundary signatures emitted by backward_wave.cjs::fourCuts()!
    // In fourCuts(): A[t] contains [id, id, [u, F, r, h, f]] for each t in 0..3.
    // Remember from fourCuts():
    //   - f_j  = e (5th element, f)
    //   - F_j  = F (2nd element)
    //   - b_{j+1} = r (3rd element)
    //   - H_{j+1} = h (4th element)
    //   - d_hi_j = u - f + b_{j+1} (see backward_wave.cjs line 352 & 370!)
    // Wait: let's verify! At column j, u_j = p_j + f_j - 10*b_j. Wait: in fourCuts() line 374:
    //   z = [p + ff - 10*b, ff, +(q+F>=10), h, 1<<r] where ff = +(p+f>=10) = f_out, b = +(p+r>=10) = b_out!
    //   So u_out = p + f_out - 10*b_out, and d_hi_out = (p + r) % 10 = p + r - 10*b_out = u_out - f_out + r!
    //   YES! d_hi_j = u - f + r! (Where r is the incoming reverse carry b_{j+1}!)
    const A = fourCuts();
    const byId = new Map();
    for (let t = 0; t < 4; t++) {
        for (const [id, id2, [u, F, r, h, f]] of A[t]) {
            check(id === id2, "fourCuts self-loop invariant");
            let rec = byId.get(id);
            if (!rec) { rec = [[], [], [], []]; byId.set(id, rec); }
            const dHi = u - f + r;
            check(dHi >= 0 && dHi <= 9, `dHi out of range: ${dHi} from [${u},${F},${r},${h},${f}]`);
            rec[t].push(`${f},${r},${dHi}|${F},${h},-1`);
        }
    }
    console.log("fourCuts() distinct cut IDs:", byId.size);
    check(byId.size === 22599, `Expected 22599 cuts, got ${byId.size}`);

    // Expand every cut ID's cartesian product across t=0..3 into exact 8-step state keys!
    const fourCutsStateSet = new Set();
    for (const rec of byId.values()) {
        for (const s0 of rec[0])
            for (const s1 of rec[1])
                for (const s2 of rec[2])
                    for (const s3 of rec[3])
                        fourCutsStateSet.add(`${s0}|${s1}|${s2}|${s3}`);
    }
    console.log("fourCuts() expanded 8-step (f, b, d_hi, F, H) boundary states:", fourCutsStateSet.size);

    // Verify 100% inclusion of ALL 1,144 attached states!
    let matched = 0, missing = 0;
    const missingSamples = [];
    for (const [k, info] of allStates) {
        if (fourCutsStateSet.has(k)) matched++;
        else { missing++; if (missingSamples.length < 5) missingSamples.push({ k, sccIdx: info.sccIdx }); }
    }
    const sec = +((Date.now() - t0) / 1000).toFixed(2);
    console.log(`\nVERIFICATION RESULT: matched=${matched} / ${allStates.size}, missing=${missing} [${sec}s]`);
    if (missing > 0) console.log("Missing samples:", missingSamples);
    check(matched === 1144 && missing === 0, "Inclusion check failed!");

    const out = {
        verified_subset_inclusion: true,
        attached_states_total: allStates.size,
        scc_breakdown: sccCounts,
        fourCuts_cut_ids: byId.size,
        fourCuts_expanded_8step_states: fourCutsStateSet.size,
        matched_in_fourCuts: matched,
        missing_from_fourCuts: missing,
        elapsed_sec: sec,
        implied_unconditional_theorem: {
            w5_I0_odd_pin_wo1_all_2_48_pulses: "M = 0..24 CLOSED (0 hits) across ALL 1,144 attached states (and all 22,599 period-4 cuts!)",
            w5_I0_even_pin_wo0_all_2_48_pulses: "M = 0..23 CLOSED (0 hits) across ALL 1,144 attached states (and all 22,599 period-4 cuts!)",
        }
    };
    fs.writeFileSync(path.join(EV, "verify_1144_subset_fourCuts.json"), JSON.stringify(out, null, 2));
    console.log("Saved verified inclusion theorem -> evidence/verify_1144_subset_fourCuts.json");
}

main();
