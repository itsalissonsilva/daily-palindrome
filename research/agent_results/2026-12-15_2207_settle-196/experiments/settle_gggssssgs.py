"""Settle the SOLE remaining open leaf `GGGSSSSGS` of the entire odd-Q schedule tree,
plus diagnose `GGSG` emptiness for all of F and sweep constant-quotient targets Q^(c).
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    Machine,
    dec_realize_half,
    dec_row,
    extract_outer_prefixes,
    lift_exact,
    machine_has_cycle,
    make_odd_q_machine,
    min_accepted_half_len,
    relaxed_outer_parents,
    shortest_witness,
    try_prefix_obstruction,
    verify_forward_witness,
)


def make_const_q_machine(c: int, is_odd: bool) -> Machine:
    """Exact 2-state machine for flat constant-quotient target Q^(c)_W = (c, 2c, ..., 2c, c), c in 1..4."""
    assert 1 <= c <= 4
    if is_odd:
        # W >= 3: outer pair c, interior pairs 2c, center 2c
        return ([({c: frozenset({1})}, frozenset()), ({2 * c: frozenset({1})}, frozenset({2 * c}))], True)
    else:
        # W >= 2: outer pair c, interior pairs 2c, even meeting -1
        return ([({c: frozenset({1})}, frozenset()), ({2 * c: frozenset({1})}, frozenset({-1}))], False)


def make_all_f_machine(is_odd: bool) -> Machine:
    """Exact 2-state machine for ALL carry-free rows F (outer p_0 in 1..9, interior in 0..9, even center in {0,2,4,6,8})."""
    s0_adj = {p: frozenset({1}) for p in range(1, 10)}
    s1_adj = {p: frozenset({1}) for p in range(0, 10)}
    if is_odd:
        s0_fin = frozenset({2, 4, 6, 8})
        s1_fin = frozenset({0, 2, 4, 6, 8})
        return ([(s0_adj, s0_fin), (s1_adj, s1_fin)], True)
    else:
        return ([(s0_adj, frozenset()), (s1_adj, frozenset({-1}))], False)


def diagnose_ggsg() -> Dict[str, object]:
    """Find the exact reason GGSG is universally empty for ALL of F."""
    print("=== Probe 1: Diagnosing universal emptiness of GGSG for ALL of F ===", flush=True)
    res: Dict[str, object] = {}
    for is_odd in (False, True):
        tag = "F_odd" if is_odd else "F_even"
        for enf in (False, True):
            m = make_all_f_machine(is_odd)
            trace = []
            for ch in "GGSG":
                m = lift_exact(m, ch, enforce_non_f=enf, max_raw_states=400000)
                if m is None:
                    trace.append((ch, 0))
                    break
                trace.append((ch, len(m[0])))
            key = f"{tag}_firstF={enf}"
            res[key] = trace
            print(f"  {key:20s}: {trace}", flush=True)

    # Check outer-prefix trace of GGSG at L=2,3,4,5 (no center, no First-F)
    for L in (2, 3, 4):
        cur: Set[Tuple[int, ...]] = {(p0,) for p0 in range(1, 10)}
        for _ in range(L - 1):
            cur = {w + (p,) for w in cur for p in range(10)}
        counts = [len(cur)]
        for ch in "GGSG":
            cur = {p for w in cur for p in relaxed_outer_parents(w, ch)}
            counts.append(len(cur))
            if not cur:
                break
        res[f"outer_L{L}"] = counts
        print(f"  GGSG outer L={L} counts: {counts}", flush=True)
        if L == 3 and cur:
            print(f"    L=3 sample: {sorted(cur)[:12]}", flush=True)
    return res


def probe_const_quotients() -> Dict[str, object]:
    """Quick schedule-tree probe on constant-quotient targets Q^(c)_W = (c, 2c, ..., 2c, c) for c=1..4, even & odd!"""
    print("\n=== Probe 2: Constant-Quotient Flat Targets Q^(c) (c=1..4, even & odd, unrestricted) ===", flush=True)
    results: Dict[str, object] = {}
    for c in (1, 2, 3, 4):
        for is_odd in (False, True):
            tag = f"Q_c{c}_{'odd' if is_odd else 'even'}"
            root = make_const_q_machine(c, is_odd)
            # BFS up to depth 8, state cap 8000, with prefix kill!
            q: deque[Tuple[str, Machine]] = deque([("", root)])
            max_d = 0
            open_nodes = []
            closed_empty = 0
            closed_prefix = 0
            closed_finite = 0
            deepest_sched = ""
            deepest_w = None
            t0 = time.perf_counter()
            while q and (time.perf_counter() - t0) < 8.0:
                sc, m = q.popleft()
                if len(sc) > max_d:
                    max_d = len(sc)
                    deepest_sched = sc
                    if sc:
                        sh_h, sh_c = shortest_witness(m)
                        deepest_w = 2 * len(sh_h) + (1 if sh_c != -1 else 0)
                if sc and not machine_has_cycle(m):
                    closed_finite += 1
                    continue
                if len(sc) >= 4:
                    pk = try_prefix_obstruction(m, max_L=6, max_steps=5, word_cap=4000)
                    if pk is not None and pk["all_widths_covered"]:
                        closed_prefix += 1
                        continue
                if len(sc) >= 8 or len(m[0]) > 5000:
                    open_nodes.append((sc, len(m[0]), min_accepted_half_len(m)))
                    continue
                for mode in ("G", "S"):
                    try:
                        cm = lift_exact(m, mode, enforce_non_f=False, max_raw_states=80000)
                    except MemoryError:
                        open_nodes.append((sc + mode, -1, -1))
                        continue
                    if cm is None:
                        closed_empty += 1
                    else:
                        q.append((sc + mode, cm))
            while q:
                sc, m = q.popleft()
                open_nodes.append((sc, len(m[0]), min_accepted_half_len(m)))
            summary = {
                "closed": len(open_nodes) == 0,
                "max_d_seen": max_d,
                "deepest_sched": deepest_sched,
                "deepest_min_w": deepest_w,
                "closed_empty": closed_empty,
                "closed_finite": closed_finite,
                "closed_prefix": closed_prefix,
                "open_count": len(open_nodes),
                "open_sample": open_nodes[:8],
            }
            results[tag] = summary
            print(
                f"  {tag:10s}: closed={str(summary['closed']):5s} max_d={max_d:2d} ({deepest_sched:10s}) "
                f"open={len(open_nodes):3d} sample={open_nodes[:4]}",
                flush=True,
            )
    return results


def explore_prefix_schedule_tree(
    words: Set[Tuple[int, ...]],
    L: int,
    min_hl: int,
    max_r: int = 16,
    word_cap: int = 60000,
) -> Dict[str, object]:
    """Explore ALL schedules starting from outer prefix set `words` (length L) up to depth `max_r`.
    Reports BOTH whether the entire tree empties (giving an unconditional all-width kill!)
    AND which exact schedules survive deepest (so we see immediately where any live branch hides!).
    """
    # BFS by depth r so we see exact surviving schedules at every single depth!
    layer: Dict[str, Set[Tuple[int, ...]]] = {"": words}
    dead_leaves: Dict[str, int] = {}
    capped_leaves: Dict[str, int] = {}
    depth_summary: List[Dict[str, object]] = []

    for r in range(1, max_r + 1):
        nxt_layer: Dict[str, Set[Tuple[int, ...]]] = {}
        for ext, cur in sorted(layer.items()):
            for ch in ("G", "S"):
                n_ext = ext + ch
                ns: Set[Tuple[int, ...]] = set()
                blown = False
                for w in cur:
                    ns.update(relaxed_outer_parents(w, ch))
                    if len(ns) > word_cap:
                        blown = True
                        break
                if blown:
                    capped_leaves[n_ext] = word_cap + 1
                elif not ns:
                    dead_leaves[n_ext] = r
                else:
                    nxt_layer[n_ext] = ns
        sizes_map = {k: len(v) for k, v in nxt_layer.items()}
        depth_summary.append({
            "r": r,
            "surviving_schedules": len(nxt_layer),
            "total_prefixes": sum(sizes_map.values()),
            "schedules": sizes_map if len(sizes_map) <= 20 else dict(list(sorted(sizes_map.items()))[:12]),
            "capped_so_far": len(capped_leaves),
        })
        print(
            f"    [L={L:2d}] r={r:2d}: surv={len(nxt_layer):3d} schedules, total_words={sum(sizes_map.values()):6d} "
            f"| sample={list(sorted(sizes_map.items()))[:6]}",
            flush=True,
        )
        layer = nxt_layer
        if not layer:
            break

    completely_dead = (len(layer) == 0 and len(capped_leaves) == 0)
    max_r_used = max(dead_leaves.values()) if dead_leaves else 0
    return {
        "L": L,
        "min_half_len": min_hl,
        "initial_count": len(words),
        "completely_dead": completely_dead,
        "max_r_used": max_r_used,
        "all_widths_covered": completely_dead and ((2 * min_hl) >= (L + max_r_used)),
        "surviving_at_max_r": {k: len(v) for k, v in layer.items()},
        "capped_leaves": capped_leaves,
        "dead_leaves_count": len(dead_leaves),
        "depth_summary": depth_summary,
    }


def settle_gggssssgs() -> Dict[str, object]:
    """Attack `GGGSSSSGS` (the SOLE open node in odd-Q) in BOTH unrestricted and First-F modes!"""
    print("\n=== Probe 3: SETTLING SOLE OPEN ODD-Q LEAF `GGGSSSSGS` ===", flush=True)
    out: Dict[str, object] = {}

    # First check First-F mode on GGGSSSSG and GGGSSSSGS!
    print("  Step 3A: Checking `GGGSSSSG` & `GGGSSSSGS` under First-F (enforce_non_f=True)...", flush=True)
    m_ff = make_odd_q_machine()
    ff_trace = []
    for ch in "GGGSSSSGS":
        m_ff = lift_exact(m_ff, ch, enforce_non_f=True, max_raw_states=2000000)
        if m_ff is None:
            ff_trace.append((ch, 0))
            print(f"    First-F died at {ch}!", flush=True)
            break
        ff_trace.append((ch, len(m_ff[0])))
        print(f"    First-F after {ch}: states={len(m_ff[0])}, min_hl={min_accepted_half_len(m_ff)}", flush=True)
    out["first_f_trace"] = ff_trace

    # Build unrestricted GGGSSSSGS
    print("\n  Step 3B: Building unrestricted `GGGSSSSGS` and extracting outer prefixes L=10..18...", flush=True)
    t0 = time.perf_counter()
    m = make_odd_q_machine()
    for ch in "GGGSSSSGS":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=2500000)
        assert m is not None
    min_hl = min_accepted_half_len(m)
    print(f"  Built `GGGSSSSGS` in {time.perf_counter()-t0:.2f}s: states={len(m[0])}, min_hl={min_hl}, is_odd={m[1]}", flush=True)

    # Check shortest witness and print its exact digits/row!
    sh_h, sh_c = shortest_witness(m)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud = verify_forward_witness(sh_n, "GGGSSSSGS", expect_odd_q=True, require_first_f=False)
    print(f"  Shortest witness of `GGGSSSSGS`: startW={aud['start_width']}, endW={aud['end_width']}, earlier_F={aud['earlier_F_steps']}", flush=True)
    out["shortest_witness"] = aud
    out["states"] = len(m[0])
    out["min_half_len"] = min_hl

    # Extract outer prefix counts up to L=18 (cap 60000)!
    pref_sets: Dict[int, Set[Tuple[int, ...]]] = {}
    pref_counts: Dict[int, object] = {}
    for L in range(10, min(min_hl, 20) + 1):
        ws = extract_outer_prefixes(m, L, cap=60000)
        if ws is None:
            pref_counts[L] = "EXCEEDED_CAP"
            print(f"  L={L}: EXCEEDED_CAP", flush=True)
            break
        pref_counts[L] = len(ws)
        pref_sets[L] = ws
        print(f"  L={L:2d}: |P_L| = {len(ws)}", flush=True)
    out["prefix_counts"] = pref_counts

    # Run prefix schedule tree at L=10 first (only 192 prefixes!!), then higher L if needed!
    tree_results: Dict[int, object] = {}
    killed_L = None
    for L in sorted(pref_sets.keys()):
        if L not in (10, 12, 14, 16, 18, 20) and L != max(pref_sets.keys()):
            continue
        if len(pref_sets[L]) > 25000:
            continue
        print(f"\n  Running prefix-only schedule tree on `GGGSSSSGS` at L={L} (|P_L|={len(pref_sets[L])})...", flush=True)
        tr = explore_prefix_schedule_tree(pref_sets[L], L, min_hl, max_r=16, word_cap=60000)
        tree_results[L] = tr
        if tr["all_widths_covered"]:
            bound = 9 + int(tr["max_r_used"]) - 1
            killed_L = L
            print(
                f"\n  *****************************************************************************\n"
                f"  *** BOOM!! `GGGSSSSGS` COMPLETELY KILLED AT L={L}, r={tr['max_r_used']}!! ***\n"
                f"  *** ALL WIDTHS (2*{min_hl} >= {L}+{tr['max_r_used']}) => branch depth <= {bound}!! ***\n"
                f"  *****************************************************************************",
                flush=True,
            )
            out["killed"] = True
            out["killed_L"] = L
            out["max_branch_depth"] = bound
            break
    out["prefix_trees"] = tree_results
    if killed_L is None:
        out["killed"] = False
    return out


def main() -> None:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    r1 = diagnose_ggsg()
    r2 = probe_const_quotients()
    r3 = settle_gggssssgs()

    out = {"ggsg_diag": r1, "const_quotients": r2, "gggssssgs_settlement": r3}
    (ev_dir / "settle_gggssssgs.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

    # Update frontier.json
    fp = ev_dir / "frontier.json"
    fr = json.loads(fp.read_text(encoding="utf-8"))
    fr["updated_at_sp"] = time.strftime("%Y-%m-%d %H:%M")
    fr["gggssssgs_settlement"] = {
        "killed": r3.get("killed", False),
        "killed_L": r3.get("killed_L"),
        "max_branch_depth": r3.get("max_branch_depth"),
        "prefix_counts": r3.get("prefix_counts"),
    }
    if r3.get("killed"):
        global_b = max(17, int(r3["max_branch_depth"]))
        fr["odd_q_ALL_SCHEDULES_CLOSED"] = True
        fr["odd_q_UNCONDITIONAL_DEPTH_BOUND"] = global_b
    fp.write_text(json.dumps(fr, indent=2), encoding="utf-8")
    print("\nSaved evidence/settle_gggssssgs.json and updated evidence/frontier.json.", flush=True)


if __name__ == "__main__":
    main()
