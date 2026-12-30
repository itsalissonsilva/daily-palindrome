"""Pinpoint the EXACT layer & mechanism that kills H=39 (at d=24) and H=48 (at d=28),
AND sweep H=52..65 (non-multiples of 3) + H=66,69,72 to see if k=5 (d=31) wakes up!
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    dec_realize_half,
    lift_exact,
    make_odd_q_machine,
    verify_forward_witness,
)
from test_ray_depth27 import (
    LayeredDAG,
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def diagnose_G_kill(dag: LayeredDAG, label: str) -> Dict[str, object]:
    """Run forward pass of lift_layered_dag(dag, 'G') and report EXACT layer counts & center status!"""
    old_layers, old_odd = dag
    H_old = len(old_layers) - 1
    is_odd = old_odd ^ True
    H_new = (H_old - 1) if (not old_odd) else H_old

    layer_nodes: List[List[Tuple[int, Tuple[int, int, int]]]] = [[(0, FRAME_G)]]
    layer_counts = [1]
    died_at_col: Optional[int] = None

    for c in range(H_new):
        old_adj_c: List[Dict[int, Tuple[int, ...]]] = old_layers[c]  # type: ignore[assignment]
        nxt_set: Set[Tuple[int, Tuple[int, int, int]]] = set()
        is_col0 = c == 0
        for oi, frame in layer_nodes[c]:
            for q, dsts in old_adj_c[oi].items():
                eds = EDGE_TBL.get((frame, q))
                if not eds:
                    continue
                for u, nf in eds:
                    if is_col0 and u == 0:
                        continue
                    for j in dsts:
                        nxt_set.add((j, nf))
        nxt_nodes = sorted(nxt_set)
        layer_counts.append(len(nxt_nodes))
        if not nxt_nodes:
            died_at_col = c + 1
            break
        layer_nodes.append(nxt_nodes)

    center_info: Dict[str, object] = {}
    if died_at_col is None:
        end_nodes = layer_nodes[H_new]
        ab_pairs = sorted({(a, b) for _, (a, b, _) in end_nodes})
        frames_end = sorted({fr for _, fr in end_nodes})
        if not is_odd:
            old_fins_end: List[FrozenSet[int]] = old_layers[H_old]  # type: ignore[assignment]
            eq_ab = [(oi, fr, sorted(old_fins_end[oi])) for oi, fr in end_nodes if fr[0] == fr[1]]
            h_matches = [
                (oi, fr, sorted(old_fins_end[oi]))
                for oi, fr in end_nodes
                if (2 * fr[2]) in old_fins_end[oi]
            ]
            both = [
                (oi, fr) for oi, fr in end_nodes if fr[0] == fr[1] and (2 * fr[2]) in old_fins_end[oi]
            ]
            center_info = {
                "target_input_parity": "even",
                "end_nodes_count": len(end_nodes),
                "distinct_ab_at_center": ab_pairs,
                "count_a_eq_b": len(eq_ab),
                "count_2h_in_old_fin": len(h_matches),
                "count_both_valid": len(both),
                "sample_a_eq_b": eq_ab[:6],
                "sample_2h_match": h_matches[:6],
            }
        else:
            old_adj_last: List[Dict[int, Tuple[int, ...]]] = old_layers[H_new]  # type: ignore[assignment]
            old_fins_end = old_layers[H_old]  # type: ignore[assignment]
            valid = 0
            q_lasts_avail = set()
            q_lasts_needed = set()
            for oi, (a, b, h) in end_nodes:
                q_lasts_avail.update(old_adj_last[oi].keys())
                for p in range(0, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top == b:
                        q_lasts_needed.add(d + h)
                        dsts = old_adj_last[oi].get(d + h)
                        if dsts and any(-1 in old_fins_end[j] for j in dsts):
                            valid += 1
            center_info = {
                "target_input_parity": "odd",
                "end_nodes_count": len(end_nodes),
                "distinct_ab_at_center": ab_pairs,
                "valid_center_matches": valid,
                "q_lasts_avail": sorted(q_lasts_avail),
                "q_lasts_needed": sorted(q_lasts_needed),
            }

    print(
        f"  [{label}] H_old={H_old} -> H_new={H_new} | died_at_col={died_at_col} | "
        f"last_5_layer_counts={layer_counts[-5:]} | center={center_info}",
        flush=True,
    )
    return {
        "label": label,
        "H_old": H_old,
        "H_new": H_new,
        "died_at_col": died_at_col,
        "layer_counts": layer_counts,
        "center_info": center_info,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== 1. Exact Kill Mechanism at H=39 (d=24) and H=48 (d=28) ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None

    diags = {}
    for H, k_target in ((39, 3), (48, 4)):
        dag = extract_exact_hl_dag(m8, H)
        assert dag is not None
        dag = minimize_layered_dag(dag)
        for _ in range(k_target):
            for ch in "SSSG":
                dag = lift_layered_dag(dag, ch, max_layer_states=800000)
                assert dag is not None
        for ch in "SSS":
            dag = lift_layered_dag(dag, ch, max_layer_states=800000)
            assert dag is not None
        diags[f"H{H}_d{8+4*k_target+4}"] = diagnose_G_kill(dag, f"H={H} d={8+4*k_target+3}->G")

    print("\n=== 2. Sweep Missing H in 52..65 (All Non-Multiples of 3!) ===", flush=True)
    sweep = {}
    best_d = 27
    for H in [52, 53, 55, 56, 58, 59, 61, 62, 64, 65]:
        tH = time.perf_counter()
        dag = extract_exact_hl_dag(m8, H)
        if dag is None:
            continue
        dag = minimize_layered_dag(dag)
        init_st = dag_total_states(dag)
        sc = "GGGSSSSG"
        max_k = 0
        trace = []
        ok = True
        for k in range(1, 7):
            for ch in "SSSG":
                try:
                    nd = lift_layered_dag(dag, ch, max_layer_states=900000)
                except MemoryError as e:
                    trace.append((sc + ch, f"CAP:{e}"))
                    ok = False
                    break
                if nd is None:
                    ok = False
                    break
                dag = nd
                sc += ch
            if not ok:
                break
            max_k = k
            trace.append((sc, dag_total_states(dag)))

        aud = None
        if max_k >= 4:
            # Extend by S steps and audit!
            dag_s = dag
            sc_s = sc
            for _ in range(3):
                nd = lift_layered_dag(dag_s, "S", max_layer_states=900000)
                if nd is None:
                    break
                dag_s = nd
                sc_s += "S"
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            aud = verify_forward_witness(wn, sc_s, expect_odd_q=True, require_first_f=False)
            if aud["depth"] > best_d:
                best_d = aud["depth"]
                print(
                    f"  !!! NEW RECORD d={aud['depth']} at H={H} (endW={aud['end_width']}) seed={aud['seed']} !!!",
                    flush=True,
                )
        print(
            f"  H={H:2d} (endW={2*H+5:3d}): init={init_st:6d} max_k={max_k} trace={trace} ({time.perf_counter()-tH:.2f}s)",
            flush=True,
        )
        sweep[str(H)] = {"H": H, "endW": 2 * H + 5, "init": init_st, "max_k": max_k, "trace": trace, "witness": aud}
        gc.collect()
        if (time.perf_counter() - t0) > 150.0:
            print("  (time budget reached)", flush=True)
            break

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "d28_kill_and_sweep.json").write_text(
        json.dumps({"diags": diags, "sweep": sweep, "best_d": best_d}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/d28_kill_and_sweep.json.", flush=True)


if __name__ == "__main__":
    main()
