"""Targeted single-width layered DAG sweep on golden H % 3 == 0 widths (H = 42, 51, 54, 57, 60, 63)
to test whether `GGGSSSS(GSSS)^k` reaches depth 31, 35, 39+!
Also audits the verified depth-27 witness (`H=48`, `endW=101`) completely and inspects its
exact spatial/temporal structure!
"""

from __future__ import annotations

import gc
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
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def audit_depth27() -> Dict[str, object]:
    seed_str = "135503071957928995561131253423191551070185704969306471060155191213251121064589728759060205520"
    sched = "GGGSSSSGSSSGSSSGSSSGSSSGSSS"
    n = int(seed_str)
    aud = verify_forward_witness(n, sched, expect_odd_q=True, require_first_f=True)
    # Also check t=28 palindrome!
    cur = n
    outer_seq = []
    for t in range(len(sched) + 1):
        r = dec_row(cur)
        outer_seq.append(r[0])
        if t < len(sched):
            cur = dec_step(cur)
    pal = dec_step(cur)
    assert str(pal) == str(pal)[::-1] and str(pal) == "1" + "2" * (aud["end_width"] - 2) + "1"
    print(f"=== Independently Verified Depth-27 Witness (`{aud['start_width']} -> Q_{aud['end_width']}`) ===", flush=True)
    print(f"  outer p_0 sequence (28 rows): {outer_seq}", flush=True)
    print(f"  t=28 palindrome: 1 + 2^{aud['end_width']-2} + 1 ({len(str(pal))} digits) VERIFIED!", flush=True)
    return {"witness": aud, "outer_seq": outer_seq}


def main() -> None:
    d27 = audit_depth27()

    t0 = time.perf_counter()
    print("\n=== Golden H % 3 == 0 Single-Width Sweep for Depth 31, 35+ along `GGGSSSS(GSSS)^k` ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None
    print(f"Built GGGSSSSG ({len(m8[0])} st) in {time.perf_counter()-t0:.1f}s", flush=True)

    results = {}
    best_depth = 27
    for H in [42, 51, 54, 57, 60, 63]:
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
                    nd = lift_layered_dag(dag, ch, max_layer_states=800000)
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

        best_aud = None
        if max_k >= 4:
            dag_s = dag
            sc_s = sc
            for _ in range(3):
                nd = lift_layered_dag(dag_s, "S", max_layer_states=800000)
                if nd is None:
                    break
                dag_s = nd
                sc_s += "S"
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            best_aud = verify_forward_witness(wn, sc_s, expect_odd_q=True, require_first_f=False)
            if best_aud["depth"] > best_depth:
                best_depth = best_aud["depth"]
                print(
                    f"\n  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n"
                    f"  !!! NEW ALL-TIME RECORD DEPTH d={best_aud['depth']} AT H={H} (endW={best_aud['end_width']}) !!!\n"
                    f"  !!! sched={best_aud['schedule']} earlier_F={best_aud['earlier_F_steps']} !!!\n"
                    f"  !!! seed={best_aud['seed']} !!!\n"
                    f"  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n",
                    flush=True,
                )

        print(
            f"  H={H:2d} (endW={2*H+5:3d}): init_dag={init_st:6d} | max_k={max_k} (d_G={8+4*max_k:2d}) | "
            f"trace={trace} ({time.perf_counter()-tH:.2f}s)",
            flush=True,
        )
        results[str(H)] = {
            "H": H,
            "endW": 2 * H + 5,
            "init_dag_states": init_st,
            "max_k": max_k,
            "trace": trace,
            "witness": best_aud,
        }
        gc.collect()

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "layered_odd_q_ray_deep.json").write_text(
        json.dumps({"depth27_audit": d27, "golden_sweep": results, "best_depth": best_depth}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved evidence/layered_odd_q_ray_deep.json (best_depth={best_depth}).", flush=True)


if __name__ == "__main__":
    main()
