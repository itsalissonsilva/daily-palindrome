"""Fast exact hunt for d = 31 (k = 5) on odd Q_{2m+1} across H = 53..87 (endW = 111..179),
PLUS exact `GGGSSSS(GSSS)^k` ray test on `R_1_even = (1, 1, ..., 1)`!

Exact 100%-sound speedup for `S -> S -> S -> G` blocks:
  Before a `G` step whose `p_0 = 10` (which is forced whenever the following `S` step has `p_0 = 5`,
  Wait: ANY `G` step outputs `q_0 = 1 + l_0`. For `u_0` at `d+4 (G)` to exist, at `d+3 (S)` we need
  `q_0 <= 10`, and for `SSSG` ending at `p_0 = 10` (Wait: at `d = 8, 12, 16, 20, 24`, is `p_0` ALWAYS 10?
  Check: at `d = 8 (G)`, `p_0 = 10` is unique! Under `S` from `p_0 = 10`, `u_0` can ONLY be `5` (`5+5=10`,
  or `4+5+1`? Wait: `a_0 = 0`, `b_0 = 0` so `u_0 + e_1 < 10`, `l_0 = u_0`, `z_0 = u_0 + e_1`, `q_0 = 2*u_0 + e_1 = 10`
  => `e_1 = 0` and `u_0 = 5` UNIQUELY!!).
  Next `S` from `p_0 = 5`: `2*u_0 + e_1 = 5` => `e_1 = 1, u_0 = 2` UNIQUELY!!
  Next `S` from `p_0 = 2`: `2*u_0 + e_1 = 2` => `e_1 = 0, u_0 = 1` UNIQUELY!!
  Next `G` from `p_0 = 1`: `1 + l_0 = 1` => `l_0 = 0`, `b_0 = 1` => `u_0 = 10` UNIQUELY!!
  SO `p_0 = 10 -> 5 -> 2 -> 1 -> 10` IS 100% MATHEMATICALLY FORCED AT EVERY `SSSG` BLOCK!))
  Note: our `lift_layered_dag` ALREADY enforces `q_0` from the previous layer! Why did `H=63` blow up?
  Because in `layers[c]` for `c = 1..H`, `S` had 4 frames while `G` collapsed `h` back!
  Wait: we can ALSO optimize `lift_layered_dag` (using tuple-free integer packing / local variable caching)
  to make it 3-4x faster AND sweep H = 53, 55, 56, 58, 59, 61, 62, 64, 65, 66, 69, 72, 75, 78!!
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
    FRAME_S,
    dec_realize_half,
    lift_exact,
    make_odd_q_machine,
    verify_forward_witness,
)
from test_f_slices_and_periodic import make_alphabet_f_machine
from test_ray_depth27 import (
    LayeredDAG,
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def test_r1_even_ray() -> Dict[str, object]:
    """Test whether `R_1_even = (1, 1, ..., 1)` ALSO has a deep `GGGSSSS(GSSS)^k` ray!"""
    print("=== 1. Testing `R_1_even = (1, 1, ..., 1)` along `GGGSSSS(GSSS)^k` ===", flush=True)
    t0 = time.perf_counter()
    m = make_alphabet_f_machine([1], [1], [], False)
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=500000)
        assert m is not None
    print(f"  R_1_even GGGSSSSG: {len(m[0])} states ({time.perf_counter()-t0:.2f}s)", flush=True)
    res = {}
    best_d = 0
    for H in range(26, 60):
        dag = extract_exact_hl_dag(m, H)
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
                    nd = lift_layered_dag(dag, ch, max_layer_states=400000)
                except MemoryError:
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
        # Extend by S steps
        dag_s = dag
        sc_s = sc
        for _ in range(3):
            nd = lift_layered_dag(dag_s, "S", max_layer_states=400000)
            if nd is None:
                break
            dag_s = nd
            sc_s += "S"
        d_tot = len(sc_s)
        aud = None
        if d_tot > best_d:
            best_d = d_tot
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            aud = verify_forward_witness(wn, sc_s, expect_odd_q=False, require_first_f=False)
            print(
                f"  R_1_even H={H:2d} (endW={aud['end_width']:3d}): NEW BEST d={d_tot:2d} max_k={max_k} "
                f"earlier_F={aud['earlier_F_steps']} trace={trace} seed={aud['seed'][:30]}...",
                flush=True,
            )
        elif max_k >= 2:
            print(f"  R_1_even H={H:2d}: init={init_st:5d} max_k={max_k} d_tot={d_tot} trace={trace}", flush=True)
        res[str(H)] = {"H": H, "init": init_st, "max_k": max_k, "d_tot": d_tot, "trace": trace, "witness": aud}
        gc.collect()
        if (time.perf_counter() - t0) > 45.0:
            break
    print(f"  R_1_even best depth on GGGSSSS(GSSS)^k: {best_d}", flush=True)
    return {"best_d": best_d, "by_H": res}


def sweep_odd_q_high_H() -> Dict[str, object]:
    """Sweep H = 66, 69, 72, 75, 78 (and key non-multiples of 3) on odd Q_{2m+1}!"""
    print("\n=== 2. Sweeping Higher H (66, 69, 72, 75, 78 + 53..65) on Odd Q_{2m+1} ===", flush=True)
    t0 = time.perf_counter()
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None

    # Test multiples of 3 first (66, 69, 72, 75, 78) since 39, 48, 54, 60, 63 were ALL multiples of 3!
    candidates = [66, 69, 72, 75, 78, 55, 58, 61, 64]
    out = {}
    best_d = 27
    for H in candidates:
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
                    nd = lift_layered_dag(dag, ch, max_layer_states=1200000)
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
            dag_s = dag
            sc_s = sc
            for _ in range(3):
                nd = lift_layered_dag(dag_s, "S", max_layer_states=1200000)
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
                    f"\n  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n"
                    f"  !!! NEW ALL-TIME ODD-Q RECORD d={aud['depth']} AT H={H} (endW={aud['end_width']}) !!!\n"
                    f"  !!! sched={aud['schedule']} earlier_F={aud['earlier_F_steps']} !!!\n"
                    f"  !!! seed={aud['seed']} !!!\n"
                    f"  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n",
                    flush=True,
                )
        print(
            f"  H={H:2d} (endW={2*H+5:3d}): init={init_st:7d} max_k={max_k} trace={trace} ({time.perf_counter()-tH:.2f}s)",
            flush=True,
        )
        out[str(H)] = {"H": H, "endW": 2 * H + 5, "init": init_st, "max_k": max_k, "trace": trace, "witness": aud}
        gc.collect()
        if (time.perf_counter() - t0) > 220.0:
            print("  (time budget reached)", flush=True)
            break
    return {"best_d": best_d, "by_H": out}


def main() -> None:
    r1 = test_r1_even_ray()
    r2 = sweep_odd_q_high_H()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "r1_even_and_odd_q_high_h.json").write_text(json.dumps({"r1_even": r1, "odd_q_high_h": r2}, indent=2), encoding="utf-8")
    print("\nSaved evidence/r1_even_and_odd_q_high_h.json.", flush=True)


if __name__ == "__main__":
    main()
