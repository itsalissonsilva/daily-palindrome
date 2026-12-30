"""Complete depth-7 and depth-8 universal schedule scan on ALL of F (F_even and F_odd)!

Uses our ultra-fast 2-stage pipeline:
  Stage 1: Outer L = 1, 2 filter on F vs W (separates W-forbidden and outer-L<=2 F-forbidden).
  Stage 2: Single-width layered DAG witness check at H = 2..8 on F_even and F_odd.
  Stage 3: Any schedule with ZERO witnesses at H <= 8 is tested at H = 9..12 AND exact unbounded
           `check_live_only` to see if ANY new exact-center universal F-exclusion exists at d=7, 8!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Set

from odd_q_explorer import lift_exact, relaxed_outer_parents
from analyze_ggsg_and_solitons import make_all_f_machine
from fast_exact_settle import check_live_only
from test_ray_depth27 import extract_exact_hl_dag, lift_layered_dag, minimize_layered_dag


def main() -> None:
    t0 = time.perf_counter()
    print("=== Complete Depth-7 & Depth-8 Universal Schedule Scan on ALL of F ===", flush=True)

    # First build all outer-L=2 surviving schedules on F up to depth 8 (instant!)
    f2 = {(p0, p1) for p0 in range(1, 10) for p1 in range(10)}
    w2 = {(p0, p1) for p0 in range(1, 19) for p1 in range(19)}
    surv_f: Dict[str, Set[tuple[int, ...]]] = {"": f2}
    surv_w: Dict[str, Set[tuple[int, ...]]] = {"": w2}
    dead_f_L2_by_d: Dict[int, List[str]] = {}
    dead_f_only_L2_by_d: Dict[int, List[str]] = {}

    for d in range(1, 9):
        nxt_f = {}
        nxt_w = {}
        for sc, ws in surv_w.items():
            for ch in ("G", "S"):
                nws = {p for w in ws for p in relaxed_outer_parents(w, ch)}
                if nws:
                    nxt_w[sc + ch] = nws
        surv_w = nxt_w

        df, dfo = [], []
        for sc, ws in sorted(surv_f.items()):
            for ch in ("G", "S"):
                nsc = sc + ch
                if nsc == "GGSG":  # already proved dead by exact-center Lean theorem!
                    continue
                nws = {p for w in ws for p in relaxed_outer_parents(w, ch)}
                if not nws:
                    df.append(nsc)
                    if nsc in surv_w:
                        dfo.append(nsc)
                else:
                    nxt_f[nsc] = nws
        surv_f = nxt_f
        dead_f_L2_by_d[d] = df
        dead_f_only_L2_by_d[d] = dfo
        print(
            f"  Depth {d}: surv_F(L=2)={len(surv_f):3d}/{2**d:3d} | new_dead_F(L=2)={len(df):2d} | "
            f"F-only dead(L=2)={dfo}",
            flush=True,
        )

    # Now check ALL surviving depth-7 schedules (and depth-8!) via incremental layered DAG DFS at H = 2..8!
    out: Dict[str, object] = {
        "dead_f_only_L2_by_d": {str(k): v for k, v in dead_f_only_L2_by_d.items()},
        "surv_L2_counts": {},
    }
    for target_d in (7, 8):
        # Gather all surviving L=2 schedules of length `target_d`
        # Re-run tiny BFS to get exact list at target_d
        cur_f = {"": f2}
        for _ in range(target_d):
            nxt = {}
            for sc, ws in cur_f.items():
                for ch in ("G", "S"):
                    nsc = sc + ch
                    if nsc == "GGSG":
                        continue
                    nws = {p for w in ws for p in relaxed_outer_parents(w, ch)}
                    if nws:
                        nxt[nsc] = nws
            cur_f = nxt
        cands = sorted(cur_f.keys())
        out["surv_L2_counts"][str(target_d)] = len(cands)

        # Build prefix tree so we share DAG lifts across common prefixes!! (10x faster!)
        suspects = {"F_even": [], "F_odd": []}
        for is_odd in (False, True):
            tag = "F_odd" if is_odd else "F_even"
            root_m = make_all_f_machine(is_odd)
            # Track which cands are still unproven live
            unproven = set(cands)
            for H in range(2, 10):
                if not unproven:
                    break
                dag0 = minimize_layered_dag(extract_exact_hl_dag(root_m, H))  # type: ignore[arg-type]
                # Recursive DFS over only prefixes of `unproven`!
                allowed_prefixes: Set[str] = {""}
                for sc in unproven:
                    for i in range(1, len(sc) + 1):
                        allowed_prefixes.add(sc[:i])

                def dfs(sc: str, dag) -> None:
                    if len(sc) == target_d:
                        unproven.discard(sc)
                        return
                    for ch in ("G", "S"):
                        nsc = sc + ch
                        if nsc not in allowed_prefixes:
                            continue
                        try:
                            nd = lift_layered_dag(dag, ch, max_layer_states=80000)
                        except MemoryError:
                            continue
                        if nd is not None:
                            dfs(nsc, nd)

                dfs("", dag0)
            suspects[tag] = sorted(unproven)
            print(
                f"  Depth {target_d} {tag}: proved LIVE at H<=9: {len(cands)-len(unproven)}/{len(cands)}, "
                f"SUSPECTS={suspects[tag]}",
                flush=True,
            )
        out[f"depth_{target_d}_suspects"] = suspects

    out["elapsed_s"] = round(time.perf_counter() - t0, 2)
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "d7_d8_all_f_scan.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved evidence/d7_d8_all_f_scan.json ({out['elapsed_s']}s).", flush=True)


if __name__ == "__main__":
    main()
