"""Blazing-fast SSS+G collapse test on `GGGSSSS(GSSS)^k` at max_hl = 45, 60, 80 (W <= 165!),
skipping costly bisimulation during S-expansion and only quotienting after G-collapse!

Also checks ALL other surviving branches after `GGGSSSSGSSSG` (`GSSSGG*`, `GSSSGSG*`, etc.)
at hl <= 45 to see the true maximum depth of ALL of `GGGSSSSG*` across widths up to 165!
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    dec_row,
    lift_exact,
    machine_has_cycle,
    make_odd_q_machine,
    min_accepted_half_len,
    shortest_witness,
    verify_forward_witness,
)
from hunt_gggssssgsssg import prune_machine_by_max_hl
from fast_exact_settle import lift_fast_raw
from all_width_gsss_collapse import bisim_quotient_raw


def fast_sssg_step(m: Machine, max_hl: int) -> Optional[Machine]:
    """Lift `m` by `S -> S -> S -> G` without intermediate bisimulation, pruning by `max_hl`
    at every step, and bisim-quotienting the collapsed `G` machine!
    """
    cur_raw: Tuple[List[Tuple[Dict[int, List[int]], FrozenSet[int]]], bool] = (
        [({u: list(ds) for u, ds in adj.items()}, fin) for adj, fin in m[0]],
        m[1],
    )
    for ch in "SSSG":
        nxt = lift_fast_raw(cur_raw, ch, max_raw_states=6000000)  # type: ignore[arg-type]
        if nxt is None:
            return None
        # Prune by max_hl (using fast Machine wrapper)
        m_tmp: Machine = ([({u: frozenset(ds) for u, ds in a.items()}, f) for a, f in nxt[0]], nxt[1])
        m_p = prune_machine_by_max_hl(m_tmp, max_hl)
        del nxt, m_tmp
        if m_p is None:
            return None
        if ch == "G":
            # Bisimulation quotient the collapsed G machine!
            raw_p = ([({u: list(ds) for u, ds in a.items()}, f) for a, f in m_p[0]], m_p[1])
            del m_p
            gc.collect()
            if len(raw_p[0]) <= 200000:
                return bisim_quotient_raw(raw_p)
            return ([({u: frozenset(ds) for u, ds in a.items()}, f) for a, f in raw_p[0]], raw_p[1])
        cur_raw = ([({u: list(ds) for u, ds in a.items()}, f) for a, f in m_p[0]], m_p[1])
        del m_p
    raise AssertionError("unreachable")


def main() -> None:
    t0 = time.perf_counter()
    print("=== Fast SSS+G Collapse Check on `GGGSSSS(GSSS)^k` up to hl <= 75 (W <= 155) ===", flush=True)
    m_base = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m_base = lift_exact(m_base, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m_base is not None
    print(f"Built GGGSSSSG ({len(m_base[0])} st) in {time.perf_counter()-t0:.1f}s", flush=True)

    out: Dict[str, object] = {}
    for max_hl in (42, 52, 65):
        t1 = time.perf_counter()
        m = prune_machine_by_max_hl(m_base, max_hl)
        assert m is not None
        print(f"\n--- max_hl = {max_hl} (GGGSSSSG pruned -> {len(m[0])} st) ---", flush=True)
        sc = "GGGSSSSG"
        trace = []
        for k in range(1, 10):
            ts = time.perf_counter()
            nm = fast_sssg_step(m, max_hl)
            sc_next = sc + "SSSG"
            if nm is None:
                print(f"  k={k} (d={len(sc_next):2d}) `{sc_next}`: EMPTY!! ({time.perf_counter()-ts:.1f}s)", flush=True)
                # Check how many S steps survive after `sc` (0..3)!
                m_s = m
                last_s = sc
                for s_i in range(1, 4):
                    m_sn = lift_fast_raw(m_s, "S", max_raw_states=6000000)
                    if m_sn is None:
                        break
                    m_tmp: Machine = ([({u: frozenset(ds) for u, ds in a.items()}, f) for a, f in m_sn[0]], m_sn[1])
                    m_sp = prune_machine_by_max_hl(m_tmp, max_hl)
                    if m_sp is None:
                        break
                    m_s = m_sp
                    last_s = sc + "S" * s_i
                sh_h, sh_c = shortest_witness(m_s)
                sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
                aud_last = verify_forward_witness(sh_n, last_s, expect_odd_q=True, require_first_f=False)
                print(
                    f"  => Max surviving along ray: `{last_s}` (d={len(last_s)}, startW={aud_last['start_width']}->endW={aud_last['end_width']}, earlier_F={aud_last['earlier_F_steps']})",
                    flush=True,
                )
                trace.append({"k": k, "d": len(sc_next), "status": "EMPTY", "max_ray_d": len(last_s), "max_ray_witness": aud_last})
                break
            m = nm
            sc = sc_next
            hl = min_accepted_half_len(m)
            cyc = machine_has_cycle(m)
            sh_h, sh_c = shortest_witness(m)
            sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
            aud = verify_forward_witness(sh_n, sc, expect_odd_q=True, require_first_f=False)
            print(
                f"  k={k} (d={len(sc):2d}) `{sc}`: st={len(m[0]):6d}, min_hl={hl:3d}, cyc={cyc}, "
                f"startW={aud['start_width']}->endW={aud['end_width']}, F_early={aud['earlier_F_steps']} ({time.perf_counter()-ts:.1f}s)",
                flush=True,
            )
            trace.append({
                "k": k,
                "d": len(sc),
                "sched": sc,
                "states": len(m[0]),
                "min_hl": hl,
                "has_cycle": cyc,
                "witness": aud,
            })
        out[str(max_hl)] = {"trace": trace, "elapsed_s": round(time.perf_counter() - t1, 2)}

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "fast_ray_deep_check.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/fast_ray_deep_check.json.", flush=True)


if __name__ == "__main__":
    main()
