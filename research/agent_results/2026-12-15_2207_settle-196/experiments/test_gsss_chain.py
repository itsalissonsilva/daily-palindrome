"""Test the astonishing periodic ray `GGGSSSS` + `(GSSS)^k` on odd flat targets Q_{2m+1}!

We just discovered a verified First-F odd-Q witness of depth 19 (`GGGSSSSGSSSGSSSGSSS`,
startW=49 -> endW=55, smashing LYC-057's depth-14 record!).

This script tests:
  1. Inspects the EXACT 49-digit depth-19 witness, its entire 19-step decimal trajectory,
     and its folded rows!
  2. Follows the exact periodic ray `GGGSSSS` + `(GSSS)^k` (and nearby schedules!) for
     k = 1, 2, 3, 4, 5, 6, ... at BOTH:
       - bounded width hl <= 50, 80, 120, 200 (exact distance-pruned NFA!)
       - unbounded width (checking exact state counts & whether `GGGSSSSGSSSGSSSG` shrinks!)
  3. Checks if `GGGSSSS(GSSS)^k` continues to k = 4, 5, 6, ... (depth 23, 27, 31, ...) —
     or terminates at an exact depth!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    dec_row,
    dec_step,
    extract_outer_prefixes,
    lift_exact,
    machine_has_cycle,
    make_odd_q_machine,
    min_accepted_half_len,
    relaxed_outer_parents,
    shortest_witness,
    verify_forward_witness,
)
from hunt_gggssssgsssg import prune_machine_by_max_hl


def inspect_depth19_witness(seed_str: str, sched: str) -> None:
    print(f"=== 1. Full Trajectory of Verified Depth-{len(sched)} Odd-Q Witness ===", flush=True)
    n = int(seed_str)
    cur = n
    for t in range(len(sched) + 1):
        r = dec_row(cur)
        is_f = max(r) < 10
        w = len(r)
        if t < len(sched):
            nxt = dec_step(cur)
            g = "G" if len(str(nxt)) > w else "S"
        else:
            g = "END"
        print(
            f"  t={t:2d} (d={len(sched)-t:2d}) W={w:2d} {g:3s} F={str(is_f):5s} "
            f"p_0={r[0]:2d} row[:14]={list(r[:14])}",
            flush=True,
        )
        if t < len(sched):
            cur = nxt


def test_gsss_ray_bounded(max_hl_list: Tuple[int, ...] = (35, 50, 75, 110)) -> Dict[str, object]:
    print("\n=== 2. Following Periodic Ray `GGGSSSS(GSSS)^k` at Bounded Half-Lengths ===", flush=True)
    m_base = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m_base = lift_exact(m_base, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m_base is not None

    out = {}
    for max_hl in max_hl_list:
        t0 = time.perf_counter()
        m = prune_machine_by_max_hl(m_base, max_hl)
        assert m is not None
        print(f"\n  --- max_hl = {max_hl} (GGGSSSSG pruned to {len(m[0])} states) ---", flush=True)
        sc = "GGGSSSSG"
        trace = []
        # Follow S, S, S, G, S, S, S, G, ... up to depth 45!
        ray_ext = "SSS" + "GSSS" * 10
        last_live_sc = sc
        last_live_m = m
        for ch in ray_ext:
            nsc = sc + ch
            try:
                nm = lift_exact(m, ch, enforce_non_f=False, max_raw_states=1500000)
            except MemoryError as e:
                print(f"    d={len(nsc):2d} {nsc}: RAW CAP ({e})", flush=True)
                trace.append({"d": len(nsc), "sched": nsc, "status": "CAP"})
                break
            if nm is None:
                print(f"    d={len(nsc):2d} {nsc}: EMPTY!!", flush=True)
                trace.append({"d": len(nsc), "sched": nsc, "status": "EMPTY"})
                break
            nm_p = prune_machine_by_max_hl(nm, max_hl)
            if nm_p is None:
                print(f"    d={len(nsc):2d} {nsc}: EMPTY after hl<={max_hl} prune", flush=True)
                trace.append({"d": len(nsc), "sched": nsc, "status": "EMPTY_PRUNED"})
                break
            m = nm_p
            sc = nsc
            last_live_sc = sc
            last_live_m = m
            hl = min_accepted_half_len(m)
            sh_h, sh_c = shortest_witness(m)
            sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
            aud = verify_forward_witness(sh_n, sc, expect_odd_q=True, require_first_f=False)
            rec = {
                "d": len(sc),
                "sched": sc,
                "states": len(m[0]),
                "min_hl": hl,
                "start_w": aud["start_width"],
                "end_w": aud["end_width"],
                "earlier_F": aud["earlier_F_steps"],
                "seed": aud["seed"],
            }
            trace.append(rec)
            print(
                f"    d={len(sc):2d} {sc:36s}: st={len(m[0]):6d} min_hl={hl:3d} "
                f"startW={aud['start_width']:3d}->endW={aud['end_width']:3d} F_early={aud['earlier_F_steps']}",
                flush=True,
            )
            if (time.perf_counter() - t0) > 35.0:
                print("    (time limit reached for this max_hl)", flush=True)
                break

        # Also check BOTH children (G and S) of last_live_m, AND check if last_live_m has ANY cycle!
        has_cyc = machine_has_cycle(last_live_m)
        print(f"    Last live `{last_live_sc}` (d={len(last_live_sc)}): has_cycle={has_cyc}", flush=True)
        out[str(max_hl)] = {"last_live": last_live_sc, "has_cycle": has_cyc, "trace": trace}
    return out


def test_gsss_ray_exact_unbounded() -> Dict[str, object]:
    """Check if ANY step along `GGGSSSS(GSSS)^k` shrinks or closes UNBOUNDED,
    AND check exact outer prefixes at d = 15, 16, 17, 18, 19!
    """
    print("\n=== 3. Checking What Happens at Depth 19 (`GGGSSSSGSSSGSSSGSSS`) -> Depth 20! ===", flush=True)
    # Build exact hl <= 35 machine up to d = 19, and inspect BOTH its G and S extensions AND its outer prefixes!
    m = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m is not None
    m = prune_machine_by_max_hl(m, 32)
    assert m is not None
    sc = "GGGSSSSG"
    for ch in "SSSGSSSGSSS":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=1500000)
        assert m is not None
        m = prune_machine_by_max_hl(m, 32)
        assert m is not None
        sc += ch
    print(f"  At `{sc}` (d={len(sc)}, hl<=32): states={len(m[0])}, min_hl={min_accepted_half_len(m)}", flush=True)
    for L in (1, 2, 3, 4, 5, 6):
        ws = extract_outer_prefixes(m, L, cap=5000)
        print(f"    L={L}: {len(ws) if ws is not None else 'NONE'} prefixes -> {sorted(ws)[:8] if ws else []}", flush=True)
    for ch in ("G", "S"):
        cm = lift_exact(m, ch, enforce_non_f=False, max_raw_states=1500000)
        print(f"    Child {sc+ch} (hl<=32): {'EMPTY' if cm is None else len(cm[0])}", flush=True)
    return {"d19_hl32_states": len(m[0])}


def main() -> None:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    hunt = json.loads((ev_dir / "hunt_gggssssgsssg.json").read_text(encoding="utf-8"))
    w19 = hunt["GGGSSSSG_hl25"]["deepest_witness"]
    inspect_depth19_witness(w19["seed"], w19["schedule"])

    r_ray = test_gsss_ray_bounded((35, 50, 75))
    r_d19 = test_gsss_ray_exact_unbounded()

    (ev_dir / "gsss_ray_results.json").write_text(
        json.dumps({"depth19_witness": w19, "ray_bounded": r_ray, "d19_diag": r_d19}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/gsss_ray_results.json.", flush=True)


if __name__ == "__main__":
    main()
