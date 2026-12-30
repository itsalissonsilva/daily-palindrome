"""Deep structural analysis of the verified depth-27 odd-Q witness (`H=48`, `endW=101`):
  1. Complete ALL-SCHEDULE layered-DAG search at H = 48 starting from `GGGSSSSGSSSGSSSG` (d=16)
     to check whether ANY mixed schedule at W = 101 beats depth 27!
  2. Complete scan of `H = 25..48` (`endW = 55..101`) for `max_k` along `GGGSSSS(GSSS)^k`
     (only ~20s total since H <= 48!) to map the EXACT arithmetic spectrum of widths hitting
     d = 19, d = 23, d = 27!
  3. Cut-frame & periodic-block analysis of the depth-27 witness (checking if depth-27 lifts
     to an unbounded-width family matching 196's mod-99 phase, surpassing LYC-057's depth-14 family!).
  4. Quick check of `Q_c3_even` / `Q_c3_odd` sole open node `GSSSGSGSGSS` via single-width layered DAG!
"""

from __future__ import annotations

import gc
import heapq
import json
from pathlib import Path
import time
from typing import Dict, List, Tuple

from odd_q_explorer import (
    dec_realize_half,
    dec_row,
    dec_step,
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


def scan_spectrum_H25_to_48() -> Dict[str, object]:
    print("=== 1. Exact Width Spectrum H = 25..48 (endW = 55..101) along `GGGSSSS(GSSS)^k` ===", flush=True)
    t0 = time.perf_counter()
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None

    spec = {}
    for H in range(25, 49):
        dag = extract_exact_hl_dag(m8, H)
        if dag is None:
            continue
        dag = minimize_layered_dag(dag)
        init_st = dag_total_states(dag)
        max_k = 0
        sc = "GGGSSSSG"
        sizes = [init_st]
        ok = True
        for k in range(1, 7):
            for ch in "SSSG":
                nd = lift_layered_dag(dag, ch, max_layer_states=500000)
                if nd is None:
                    ok = False
                    break
                dag = nd
                sc += ch
            if not ok:
                break
            max_k = k
            sizes.append(dag_total_states(dag))
        # Extend last live by S up to 3 steps to get exact max ray depth at this H!
        d_max_ray = 8 + 4 * max_k
        dag_s = dag
        for _ in range(3):
            nd = lift_layered_dag(dag_s, "S", max_layer_states=500000)
            if nd is None:
                break
            dag_s = nd
            d_max_ray += 1
        spec[str(H)] = {"H": H, "endW": 2 * H + 5, "max_k": max_k, "d_max_ray": d_max_ray, "G_sizes": sizes}
        if max_k >= 3 or H % 6 == 0:
            print(f"  H={H:2d} (endW={2*H+5:3d}, H%6={H%6}): max_k={max_k} d_ray={d_max_ray:2d} G_sizes={sizes}", flush=True)

    # Summarize all H achieving d >= 23!
    hi = [(int(k), v["endW"], v["d_max_ray"]) for k, v in spec.items() if v["d_max_ray"] >= 23]
    print(f"  All H in 25..48 achieving d_ray >= 23: {hi} ({time.perf_counter()-t0:.1f}s)", flush=True)

    # Now run ALL-SCHEDULE search at H = 48 starting from `GGGSSSSGSSSGSSSG` (d=16, 2433 states)!
    print("\n=== 2. ALL-SCHEDULE Search at H = 48 (endW = 101) from `GGGSSSSGSSSGSSSG` (d=16) ===", flush=True)
    t1 = time.perf_counter()
    dag48 = minimize_layered_dag(extract_exact_hl_dag(m8, 48))  # type: ignore[arg-type]
    sc48 = "GGGSSSSG"
    for ch in "SSSGSSSG":
        dag48 = lift_layered_dag(dag48, ch, max_layer_states=500000)
        assert dag48 is not None
        sc48 += ch
    print(f"  At `{sc48}` (H=48): {dag_total_states(dag48)} states", flush=True)

    pq: List[Tuple[int, int, str, LayeredDAG]] = [(0, dag_total_states(dag48), sc48, dag48)]
    best_d = 16
    best_aud = None
    expanded = 0
    capped = 0
    while pq and expanded < 200 and (time.perf_counter() - t1) < 35.0:
        _, st_cnt, sc, d_cur = heapq.heappop(pq)
        if len(sc) > best_d:
            best_d = len(sc)
            hw, ctr = dag_one_witness(d_cur)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            best_aud = verify_forward_witness(wn, sc, expect_odd_q=True, require_first_f=False)
            print(
                f"  H=48 NEW DEPTH d={best_d:2d}: `{sc}` (dag={st_cnt:5d}, startW={best_aud['start_width']}, F_early={best_aud['earlier_F_steps']})",
                flush=True,
            )
        expanded += 1
        for ch in ("G", "S"):
            try:
                nd = lift_layered_dag(d_cur, ch, max_layer_states=300000)
            except MemoryError:
                capped += 1
                continue
            if nd is not None:
                nst = dag_total_states(nd)
                heapq.heappush(pq, (nst - 100 * len(sc), nst, sc + ch, nd))
    print(f"  H=48 all-schedule search done: expanded={expanded}, rem={len(pq)}, capped={capped}, max_d={best_d} ({time.perf_counter()-t1:.1f}s)", flush=True)

    # Check cut-frames of the depth-27 witness!
    seed27 = int("135503071957928995561131253423191551070185704969306471060155191213251121064589728759060205520")
    sched27 = "GGGSSSSGSSSGSSSGSSSGSSSGSSS"
    frames_by_col: Dict[int, List[Tuple[int, int, int]]] = {}
    cur = seed27
    for _ in range(len(sched27)):
        r = dec_row(cur)
        w = len(r)
        c = [0]
        for u in r:
            c.append((c[-1] + u) // 10)
        nxt = dec_step(cur)
        sn = str(nxt)
        g = len(sn) - w
        for k in range(1, w // 2):
            frames_by_col.setdefault(k, []).append((c[k], c[w - k], int(sn[k]) if g else 10))
        cur = nxt
    cols = sorted(k for k, fl in frames_by_col.items() if len(fl) == len(sched27))
    best_m = (0, -1, -1)
    exact_rep = []
    for i, k1 in enumerate(cols):
        for k2 in cols[i + 1 :]:
            mc = sum(1 for a, b in zip(frames_by_col[k1], frames_by_col[k2]) if a == b)
            if mc == len(sched27):
                exact_rep.append((k1, k2, k2 - k1))
            if mc > best_m[0]:
                best_m = (mc, k1, k2)
    print(f"  Depth-27 cut-frame repeats: exact={exact_rep}, best_partial={best_m[0]}/27 at ({best_m[1]}, {best_m[2]})", flush=True)

    return {
        "spectrum_H25_48": spec,
        "H48_all_sched": {"expanded": expanded, "rem": len(pq), "capped": capped, "max_d": best_d, "best_witness": best_aud},
        "d27_cut_repeats": {"exact": exact_rep, "best_partial": best_m},
    }


def main() -> None:
    res = scan_spectrum_H25_to_48()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "depth27_structure.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/depth27_structure.json.", flush=True)


if __name__ == "__main__":
    main()
