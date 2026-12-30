"""Lightning-fast deep sweep of `R_1_even = (1, 1, ..., 1)` along `GGGSSSS(GSSS)^k` across H = 20..120!

Why `R_1_even` is a 60x faster laboratory than odd Q_{2m+1}:
  - `GGGSSSSG` on `R_1_even` has only 2,928 states (vs 49,000 on odd Q_{2m+1}),
    and at H=58 only 1,302 DAG states (vs 82,097 on odd Q at H=63)!
  - Yet `R_1_even` ALREADY hit First-F depth d = 23 at H = 26 (endW = 56, hitting 56-digit repdigit
    palindrome `111...1` at step 24)!
  - Sweeping H = 20..120 (endW = 44..244) tests whether `R_1_even` reaches d = 27, 31, 35, ...!
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import time

from odd_q_explorer import (
    dec_realize_half,
    dec_row,
    dec_step,
    lift_exact,
    verify_forward_witness,
)
from test_f_slices_and_periodic import make_alphabet_f_machine
from test_ray_depth27 import (
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Deep Sweep of `R_1_even = (1, 1, ..., 1)` on `GGGSSSS(GSSS)^k` (H = 20..130) ===", flush=True)
    m8 = make_alphabet_f_machine([1], [1], [], False)
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=500000)
        assert m8 is not None
    print(f"Built R_1_even GGGSSSSG ({len(m8[0])} st) in {time.perf_counter()-t0:.2f}s", flush=True)

    best_d = 0
    best_wit = None
    results = {}
    for H in range(20, 131):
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
        for k in range(1, 10):
            for ch in "SSSG":
                try:
                    nd = lift_layered_dag(dag, ch, max_layer_states=500000)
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

        dag_s = dag
        sc_s = sc
        for _ in range(3):
            try:
                nd = lift_layered_dag(dag_s, "S", max_layer_states=500000)
            except MemoryError:
                break
            if nd is None:
                break
            dag_s = nd
            sc_s += "S"
        d_tot = len(sc_s)
        aud = None
        if d_tot >= 23:
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            aud = verify_forward_witness(wn, sc_s, expect_odd_q=False, require_first_f=False)
            # Independently verify terminal row is all 1s and next step is repdigit 111...1!
            cur = wn
            for _ in range(d_tot):
                cur = dec_step(cur)
            r_end = dec_row(cur)
            assert all(x == 1 for x in r_end) and len(r_end) % 2 == 0
            pal = dec_step(cur)
            assert str(pal) == "1" * len(r_end)
            if d_tot > best_d:
                best_d = d_tot
                best_wit = aud
                print(
                    f"\n  !!! NEW R_1_even RECORD d={d_tot} AT H={H} (endW={len(r_end)}, pal='1'*{len(r_end)}) !!!\n"
                    f"  !!! sched={sc_s} earlier_F={aud['earlier_F_steps']} trace={trace} !!!\n"
                    f"  !!! seed={aud['seed']} !!!\n",
                    flush=True,
                )
            else:
                print(
                    f"  H={H:3d} (endW={len(r_end):3d}): init={init_st:5d} max_k={max_k} d={d_tot:2d} "
                    f"earlier_F={aud['earlier_F_steps']} trace={trace} ({time.perf_counter()-tH:.2f}s)",
                    flush=True,
                )
        results[str(H)] = {"H": H, "init": init_st, "max_k": max_k, "d_tot": d_tot, "trace": trace, "witness": aud}
        gc.collect()
        if (time.perf_counter() - t0) > 90.0:
            print(f"  (time budget reached at H={H})", flush=True)
            break

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "r1_even_deep_sweep.json").write_text(
        json.dumps({"best_d": best_d, "best_witness": best_wit, "by_H": results}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved evidence/r1_even_deep_sweep.json (best_d={best_d}).", flush=True)


if __name__ == "__main__":
    main()
