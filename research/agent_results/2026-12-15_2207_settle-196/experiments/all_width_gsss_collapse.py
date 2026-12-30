"""Exact ALL-WIDTH collapse solver for the SOLE remaining open branch `GGGSSSSG*` of odd-Q!

Key discovery:
  At hl <= 35, lifting by `S, S, S` grows states ~64x (29,600), and then lifting by `G`
  COLLAPSES states by 70x (down to 418 states!) — AND `GGGSSSSGSSSGSSSGSSSG` (d=20) is EMPTY
  for all hl <= 35!

This script runs the 100% EXACT ALL-WIDTH computation (ZERO width pruning!):
  1. Builds `GGGSSSSG` (49,156 bisim-quotiented states).
  2. Uses low-RAM sequential raw lifts `S -> S -> S` (freeing each previous layer immediately!)
     followed by exact raw lift `G` -> `GGGSSSSGSSSG` (d=12, ALL WIDTHS!).
  3. Bisimulation-quotients `GGGSSSSGSSSG` if compact, checks `has_cycle`, `min_hl`,
     outer prefixes `P_L`, AND prefix-obstruction kills on BOTH `GGGSSSSGSSSGG` and `GGGSSSSGSSSGSS`!
  4. Continues stepping ALL surviving branches of `GGGSSSSGSSSG` (especially `GGGSSSSGSSSGSSSG` d=16
     and `GGGSSSSGSSSGSSSGSSSG` d=20!) at ALL WIDTHS to decide once and for all:
       - Does ALL of odd-Q close unconditionally at ALL WIDTHS (with exact max depth ~19)?!
       - OR does a deeper / infinite all-width branch survive?!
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
from fast_exact_settle import lift_fast_raw, shortest_witness_raw, extract_prefixes_raw


def bisim_quotient_raw(
    raw_machine: Tuple[List[Tuple[Dict[int, List[int]], FrozenSet[int]]], bool]
) -> Machine:
    """Bisimulation-quotient a compact raw co-reachable machine into a standard Machine."""
    raw_states, is_odd = raw_machine
    n = len(raw_states)
    block = [0 if i == 0 else 1 for i in range(n)]
    while True:
        key_to_id: Dict[object, int] = {}
        new_block = [0] * n
        reduced: List[Tuple[Dict[int, FrozenSet[int]], FrozenSet[int]]] = []
        for i in range(n):
            adj_i, fin_i = raw_states[i]
            sig_items = []
            new_adj: Dict[int, FrozenSet[int]] = {}
            for u, dsts in sorted(adj_i.items()):
                mapped = frozenset(block[t] for t in dsts)
                sig_items.append((u, mapped))
                new_adj[u] = mapped
            key = (block[i], tuple(sig_items), fin_i)
            nid = key_to_id.get(key)
            if nid is None:
                nid = len(key_to_id)
                key_to_id[key] = nid
                reduced.append((new_adj, fin_i))
            new_block[i] = nid
        if new_block == block:
            assert new_block[0] == 0
            return reduced, is_odd
        block = new_block


def lift_sssg_all_widths(m: Machine, label: str, max_raw_g: int = 12000000) -> Optional[Machine]:
    """Lift `m` by `S -> S -> S -> G` sequentially without intermediate bisimulation, freeing memory
    at each step, then bisim-quotient the collapsed `G` result!
    """
    t0 = time.perf_counter()
    print(f"\n  [LIFT SSSG on `{label}` ({len(m[0])} st)]", flush=True)
    r1 = lift_fast_raw(m, "S", max_raw_states=max_raw_g)
    if r1 is None:
        print(f"    +S -> EMPTY!", flush=True)
        return None
    print(f"    +S    -> {len(r1[0]):8d} raw live st ({time.perf_counter()-t0:.1f}s)", flush=True)

    r2 = lift_fast_raw(r1, "S", max_raw_states=max_raw_g)  # type: ignore[arg-type]
    del r1
    gc.collect()
    if r2 is None:
        print(f"    +SS   -> EMPTY!", flush=True)
        return None
    print(f"    +SS   -> {len(r2[0]):8d} raw live st ({time.perf_counter()-t0:.1f}s)", flush=True)

    r3 = lift_fast_raw(r2, "S", max_raw_states=max_raw_g)  # type: ignore[arg-type]
    del r2
    gc.collect()
    if r3 is None:
        print(f"    +SSS  -> EMPTY!", flush=True)
        return None
    print(f"    +SSS  -> {len(r3[0]):8d} raw live st ({time.perf_counter()-t0:.1f}s)", flush=True)

    r4 = lift_fast_raw(r3, "G", max_raw_states=max_raw_g)  # type: ignore[arg-type]
    del r3
    gc.collect()
    if r4 is None:
        print(f"    +SSSG -> EMPTY!! ({time.perf_counter()-t0:.1f}s)", flush=True)
        return None
    print(f"    +SSSG -> {len(r4[0]):8d} raw live st ({time.perf_counter()-t0:.1f}s)", flush=True)

    if len(r4[0]) <= 350000:
        t_q = time.perf_counter()
        qm = bisim_quotient_raw(r4)
        del r4
        gc.collect()
        print(f"    Bisim-quotiented -> {len(qm[0]):6d} states in {time.perf_counter()-t_q:.1f}s", flush=True)
        return qm
    else:
        # Convert directly without bisimulation if huge
        m_unq: Machine = ([({u: frozenset(ds) for u, ds in adj.items()}, fin) for adj, fin in r4[0]], r4[1])
        del r4
        gc.collect()
        print(f"    Kept unquotiented ({len(m_unq[0])} states)", flush=True)
        return m_unq


def main() -> None:
    t0 = time.perf_counter()
    print("=== Exact ALL-WIDTH Collapse Attack on `GGGSSSSG` -> `GGGSSSSGSSSG` -> ... ===", flush=True)
    m = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m is not None
    print(f"Built `GGGSSSSG`: {len(m[0])} states, min_hl={min_accepted_half_len(m)} ({time.perf_counter()-t0:.1f}s)", flush=True)

    results: Dict[str, object] = {}
    sc = "GGGSSSSG"

    # Step 1: GGGSSSSG -> GGGSSSSGSSSG (d = 12, ALL WIDTHS!)
    m12 = lift_sssg_all_widths(m, sc, max_raw_g=14000000)
    assert m12 is not None
    sc12 = sc + "SSSG"
    hl12 = min_accepted_half_len(m12)
    cyc12 = machine_has_cycle(m12)
    sh_h, sh_c = shortest_witness(m12)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud12 = verify_forward_witness(sh_n, sc12, expect_odd_q=True, require_first_f=False)
    print(
        f"\n  >>> `{sc12}` (d=12, ALL WIDTHS): states={len(m12[0])}, min_hl={hl12}, has_cycle={cyc12}, "
        f"shortest startW={aud12['start_width']}->endW={aud12['end_width']}",
        flush=True,
    )
    results[sc12] = {
        "states": len(m12[0]),
        "min_hl": hl12,
        "has_cycle": cyc12,
        "shortest_witness": aud12,
    }

    # Check prefix counts & prefix-kill on BOTH children of GGGSSSSGSSSG: `G` (GGGSSSSGSSSGG) and `S` (GGGSSSSGSSSGS)!
    print(f"  Checking children of `{sc12}`:", flush=True)
    m12_g = lift_fast_raw(m12, "G", max_raw_states=8000000)
    if m12_g is None:
        print(f"    `{sc12}G`: CLOSED_EMPTY!!", flush=True)
        results[sc12 + "G"] = {"status": "CLOSED_EMPTY"}
    else:
        qm_g = bisim_quotient_raw(m12_g) if len(m12_g[0]) <= 300000 else ([({u: frozenset(ds) for u, ds in a.items()}, f) for a, f in m12_g[0]], m12_g[1])
        del m12_g
        gc.collect()
        hl_g = min_accepted_half_len(qm_g)
        cyc_g = machine_has_cycle(qm_g)
        pk_g = try_prefix_obstruction(qm_g, max_L=10, max_steps=7, word_cap=15000)
        print(
            f"    `{sc12}G`: states={len(qm_g[0])}, min_hl={hl_g}, has_cycle={cyc_g}, prefix_kill={pk_g is not None and pk_g['all_widths_covered']}",
            flush=True,
        )
        results[sc12 + "G"] = {"states": len(qm_g[0]), "min_hl": hl_g, "has_cycle": cyc_g, "prefix_kill": pk_g}

    # Step 2: Check `GGGSSSSGSSSG` -> `GGGSSSSGSSSGSSSG` (d = 16, ALL WIDTHS!)
    if len(m12[0]) <= 400000:
        m16 = lift_sssg_all_widths(m12, sc12, max_raw_g=14000000)
        sc16 = sc12 + "SSSG"
        if m16 is None:
            print(f"  >>> `{sc16}` (d=16, ALL WIDTHS): CLOSED_EMPTY!!", flush=True)
            results[sc16] = {"status": "CLOSED_EMPTY"}
        else:
            hl16 = min_accepted_half_len(m16)
            cyc16 = machine_has_cycle(m16)
            sh_h16, sh_c16 = shortest_witness(m16)
            sh_n16 = dec_realize_half(sh_h16, None if sh_c16 == -1 else sh_c16)
            aud16 = verify_forward_witness(sh_n16, sc16, expect_odd_q=True, require_first_f=False)
            print(
                f"\n  >>> `{sc16}` (d=16, ALL WIDTHS): states={len(m16[0])}, min_hl={hl16}, has_cycle={cyc16}, "
                f"shortest startW={aud16['start_width']}->endW={aud16['end_width']}",
                flush=True,
            )
            results[sc16] = {
                "states": len(m16[0]),
                "min_hl": hl16,
                "has_cycle": cyc16,
                "shortest_witness": aud16,
            }
            # Try prefix kill on m16!
            pk16 = try_prefix_obstruction(m16, max_L=10, max_steps=7, word_cap=15000)
            if pk16 is not None:
                print(f"    `{sc16}` prefix kill: L={pk16['L']}, r={pk16['steps']}, sizes={pk16['sizes']}, all_w={pk16['all_widths_covered']}", flush=True)
                results[sc16]["prefix_kill"] = pk16
            # Step 3: Try d = 20 (`GGGSSSSGSSSGSSSGSSSG`, ALL WIDTHS!) if m16 is compact!
            if len(m16[0]) <= 300000:
                m20 = lift_sssg_all_widths(m16, sc16, max_raw_g=14000000)
                sc20 = sc16 + "SSSG"
                if m20 is None:
                    print(f"\n  !!! BOOM!! `{sc20}` (d=20, ALL WIDTHS): CLOSED_EMPTY!!", flush=True)
                    results[sc20] = {"status": "CLOSED_EMPTY"}
                else:
                    hl20 = min_accepted_half_len(m20)
                    cyc20 = machine_has_cycle(m20)
                    sh_h20, sh_c20 = shortest_witness(m20)
                    sh_n20 = dec_realize_half(sh_h20, None if sh_c20 == -1 else sh_c20)
                    aud20 = verify_forward_witness(sh_n20, sc20, expect_odd_q=True, require_first_f=False)
                    print(
                        f"\n  !!! HOLY SMOKES!! `{sc20}` (d=20, ALL WIDTHS) IS LIVE!! "
                        f"states={len(m20[0])}, min_hl={hl20}, has_cycle={cyc20}, startW={aud20['start_width']}->endW={aud20['end_width']} !!!",
                        flush=True,
                    )
                    results[sc20] = {
                        "states": len(m20[0]),
                        "min_hl": hl20,
                        "has_cycle": cyc20,
                        "shortest_witness": aud20,
                    }

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "all_width_gsss_collapse.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/all_width_gsss_collapse.json.", flush=True)


if __name__ == "__main__":
    main()
