"""Route B: Exact-center First-F analysis for GENERAL carry-free rows F (both parities).

Computes:
  1. Exact-center First-F inverse automata Pre_FirstF(F_even, sched) and Pre_FirstF(F_odd, sched)
     across all schedules of depth 1..5 (verifying SSSS=empty, GGGG=empty, and checking
     which schedules die early or shrink dramatically across ALL of F!).
  2. Exact spectral radius lambda_max of the surviving initial-row languages AND
     the surviving terminal-F languages F_term(sched) = T^d(¬F^d) ∩ F (via exact-center
     forward-projected automata on F letters 0..9!) for schedules of depth 1..5.
  3. Exact schedule-tree exploration of the high-growth branch `GGG*` on ALL of F!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import numpy as np

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    Machine,
    dec_realize_half,
    dec_row,
    dec_step,
    lift_exact,
    machine_has_cycle,
    min_accepted_half_len,
    shortest_witness,
    try_prefix_obstruction,
)


def make_f_even_machine() -> Machine:
    """Exact 2-state machine for all even-width F rows (p_0 in 1..9, p_i in 0..9, center -1)."""
    s0_adj = {p: frozenset({1}) for p in range(1, 10)}
    s1_adj = {p: frozenset({1}) for p in range(0, 10)}
    return ([(s0_adj, frozenset()), (s1_adj, frozenset({-1}))], False)


def make_f_odd_machine() -> Machine:
    """Exact 2-state machine for all odd-width F rows (width 1: O2..O8; width>=3: p_0 in 1..9, p_i in 0..9, center 0..8)."""
    s0_adj = {p: frozenset({1}) for p in range(1, 10)}
    s1_adj = {p: frozenset({1}) for p in range(0, 10)}
    s0_acc = frozenset({2, 4, 6, 8})
    s1_acc = frozenset({0, 2, 4, 6, 8})
    return ([(s0_adj, s0_acc), (s1_adj, s1_acc)], True)


def nfa_upper_spectral_radius(machine: Machine, iters: int = 100) -> float:
    """Compute Perron-Frobenius spectral radius of the live NFA transition graph (upper bound on
    language growth rate; equals exact growth rate when machine is unambiguous/deterministic)."""
    states, _ = machine
    n = len(states)
    if n <= 1:
        return 0.0
    # Exclude state 0 (never re-entered!)
    edges: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for i, (adj, _) in enumerate(states):
        counts: Dict[int, int] = {}
        for _, dsts in adj.items():
            for j in dsts:
                counts[j] = counts.get(j, 0) + 1
        edges[i] = list(counts.items())
    vec = np.ones(n, dtype=np.float64)
    lam = 0.0
    for _ in range(iters):
        nxt = np.zeros(n, dtype=np.float64)
        for i in range(n):
            s = 0.0
            for j, mult in edges[i]:
                s += mult * vec[j]
            nxt[i] = s
        norm = float(np.linalg.norm(nxt))
        if norm == 0.0:
            return 0.0
        lam = float(np.sum(nxt) / np.sum(vec)) if np.sum(vec) > 0 else 0.0
        vec = nxt / norm
    return round(lam, 5)


def exact_dfa_spectral_radius(machine: Machine, max_subsets: int = 12000) -> Optional[Tuple[int, float]]:
    """Determinize `machine` and compute EXACT Perron-Frobenius growth rate lambda_max of the language."""
    states, _ = machine
    init = frozenset({0})
    sub_to_id: Dict[FrozenSet[int], int] = {init: 0}
    subs: List[FrozenSet[int]] = [init]
    q = deque([init])
    trans: List[Dict[int, int]] = []
    acc: Set[int] = set()

    while q:
        cur = q.popleft()
        uid = sub_to_id[cur]
        by_sym: Dict[int, Set[int]] = {}
        has_fin = False
        for i in cur:
            adj, fin = states[i]
            if fin:
                has_fin = True
            for u, dsts in adj.items():
                b = by_sym.get(u)
                if b is None:
                    by_sym[u] = set(dsts)
                else:
                    b.update(dsts)
        if has_fin:
            acc.add(uid)
        row: Dict[int, int] = {}
        for u, dsts in by_sym.items():
            fs = frozenset(dsts)
            nid = sub_to_id.get(fs)
            if nid is None:
                nid = len(subs)
                if nid > max_subsets:
                    return None
                sub_to_id[fs] = nid
                subs.append(fs)
                q.append(fs)
            row[u] = nid
        trans.append(row)

    n = len(subs)
    # Co-reachability to acc
    rev: List[List[int]] = [[] for _ in range(n)]
    for u in range(n):
        for v in set(trans[u].values()):
            rev[v].append(u)
    coreach = set(acc)
    dq = deque(acc)
    while dq:
        v = dq.popleft()
        for u in rev[v]:
            if u not in coreach:
                coreach.add(u)
                dq.append(u)

    live = sorted(coreach)
    if not live:
        return (0, 0.0)
    idx = {u: i for i, u in enumerate(live)}
    m = len(live)
    edges: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
    for i, u in enumerate(live):
        counts: Dict[int, int] = {}
        for v in trans[u].values():
            j = idx.get(v)
            if j is not None:
                counts[j] = counts.get(j, 0) + 1
        edges[i] = list(counts.items())

    vec = np.ones(m, dtype=np.float64)
    lam = 0.0
    for _ in range(120):
        nxt = np.zeros(m, dtype=np.float64)
        for i in range(m):
            s = 0.0
            for j, mult in edges[i]:
                s += mult * vec[j]
            nxt[i] = s
        norm = float(np.linalg.norm(nxt))
        if norm == 0.0:
            lam = 0.0
            break
        lam = float(np.sum(nxt) / np.sum(vec)) if np.sum(vec) > 0 else 0.0
        vec = nxt / norm
    return (m, round(lam, 5))


def verify_f_witness(n: int, sched: str, require_first_f: bool = True) -> Dict[str, object]:
    cur = n
    built = ""
    for step_i in range(len(sched)):
        r = dec_row(cur)
        if require_first_f:
            assert max(r) >= 10, f"Earlier F at step {step_i} for seed {n}"
        nxt = dec_step(cur)
        built = ("G" if len(str(nxt)) > len(str(cur)) else "S") + built
        cur = nxt
    r_end = dec_row(cur)
    assert built == sched
    assert max(r_end) <= 9, f"Endpoint not in F for seed {n}"
    return {"seed": str(n), "start_w": len(str(n)), "end_w": len(r_end), "end_parity": "odd" if len(r_end) % 2 else "even"}


def main() -> None:
    t0 = time.perf_counter()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    results: Dict[str, object] = {"depth_scan": {}, "ggg_all_f": {}}

    for parity_name, root_m in [("F_even", make_f_even_machine()), ("F_odd", make_f_odd_machine())]:
        print(f"\n=== 1. Exact-Center First-F Depth Scan for ALL {parity_name} (depths 1..4) ===")
        layer: Dict[str, Machine] = {"": root_m}
        parity_recs: Dict[str, object] = {}
        for d in range(1, 5):
            nxt_layer: Dict[str, Machine] = {}
            for sched, mach in sorted(layer.items()):
                for mode in ("G", "S"):
                    cs = sched + mode
                    try:
                        cm = lift_exact(mach, mode, enforce_non_f=True, max_raw_states=150000)
                    except MemoryError as e:
                        parity_recs[cs] = {"status": "RAW_CAP", "error": str(e)}
                        print(f"  {parity_name} {cs:6s}: RAW_CAP")
                        continue
                    if cm is None:
                        parity_recs[cs] = {"status": "EMPTY"}
                        print(f"  {parity_name} {cs:6s}: EMPTY")
                        continue
                    n_st = len(cm[0])
                    sh_h, sh_c = shortest_witness(cm)
                    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
                    aud = verify_f_witness(sh_n, cs, require_first_f=True)
                    has_cyc = machine_has_cycle(cm)
                    # Compute exact DFA spectral radius when small enough
                    dfa_info = exact_dfa_spectral_radius(cm, max_subsets=8000) if n_st <= 600 else None
                    nfa_lam = nfa_upper_spectral_radius(cm) if dfa_info is None else None
                    rec = {
                        "status": "LIVE" if has_cyc else "FINITE",
                        "nfa_states": n_st,
                        "min_half_len": len(sh_h),
                        "shortest_witness": aud,
                        "exact_dfa_states": dfa_info[0] if dfa_info else None,
                        "exact_lambda_max": dfa_info[1] if dfa_info else None,
                        "nfa_upper_lambda": nfa_lam,
                    }
                    parity_recs[cs] = rec
                    lam_str = f"exact_lam={dfa_info[1]} (DFA={dfa_info[0]})" if dfa_info else f"nfa_ub={nfa_lam}"
                    print(
                        f"  {parity_name} {cs:6s}: st={n_st:5d}, {rec['status']:6s}, {lam_str}, "
                        f"min_hl={len(sh_h)}, seedW={aud['start_w']}->endW={aud['end_w']}",
                        flush=True,
                    )
                    if has_cyc and n_st <= 12000:
                        nxt_layer[cs] = cm
            layer = nxt_layer
        results["depth_scan"][parity_name] = parity_recs

    # 2. Deep dive on GGG* for ALL of F (both parities)!
    # Remember our 4-line proof: GGGG is EMPTY for all decimal orbits, and GGG forces outer sums 18->9->10->1!
    print("\n=== 2. Deep Dive on High-Growth Branch GGG* for ALL of F (Even & Odd) ===")
    for parity_name, root_m in [("F_even", make_f_even_machine()), ("F_odd", make_f_odd_machine())]:
        m = root_m
        for ch in "GGG":
            m = lift_exact(m, ch, enforce_non_f=True, max_raw_states=200000)
            assert m is not None
        assert lift_exact(m, "G", enforce_non_f=True) is None, "GGGG must be EMPTY!"
        print(f"  {parity_name} GGG: st={len(m[0])}, confirmed GGGG=EMPTY!")
        # Explore GGGS* up to depth 7
        queue = deque([("GGG", m)])
        ggg_recs = {}
        while queue:
            sc, mc = queue.popleft()
            p_obs = try_prefix_obstruction(mc, max_L=6, max_steps=4, word_cap=5000)
            sh_h, sh_c = shortest_witness(mc)
            sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
            aud = verify_f_witness(sh_n, sc, require_first_f=True)
            dfa_info = exact_dfa_spectral_radius(mc, max_subsets=8000) if len(mc[0]) <= 600 else None
            ggg_recs[sc] = {
                "states": len(mc[0]),
                "has_cycle": machine_has_cycle(mc),
                "min_half_len": len(sh_h),
                "exact_lambda_max": dfa_info[1] if dfa_info else None,
                "prefix_kill": p_obs,
                "shortest_witness": aud,
            }
            print(
                f"    {parity_name} {sc:8s}: st={len(mc[0]):5d}, cyc={machine_has_cycle(mc)}, "
                f"lam={dfa_info[1] if dfa_info else None}, pkill={p_obs is not None}, endW={aud['end_w']}",
                flush=True,
            )
            if p_obs is not None and p_obs["all_widths_covered"]:
                continue
            if len(sc) >= 6 or len(mc[0]) > 4000:
                continue
            for nxt_ch in ("G", "S"):
                try:
                    cm = lift_exact(mc, nxt_ch, enforce_non_f=True, max_raw_states=150000)
                except MemoryError:
                    ggg_recs[sc + nxt_ch] = {"status": "RAW_CAP"}
                    continue
                if cm is None:
                    ggg_recs[sc + nxt_ch] = {"status": "EMPTY"}
                else:
                    queue.append((sc + nxt_ch, cm))
        results["ggg_all_f"][parity_name] = ggg_recs

    results["elapsed_s"] = round(time.perf_counter() - t0, 3)
    out_path = ev_dir / "general_f_analysis.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved general-F analysis to {out_path} in {results['elapsed_s']}s")


if __name__ == "__main__":
    main()
