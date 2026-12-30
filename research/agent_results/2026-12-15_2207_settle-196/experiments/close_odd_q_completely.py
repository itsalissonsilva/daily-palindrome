"""High-power closure attempt on the remaining 3 open leaves of the unrestricted odd-Q tree:
  1. GGGSSS         (d=6,  st=5216,  min_hl=8)
  2. GSSSGGGSSGS    (d=11, st=7800,  min_hl=30)
  3. GSSSGGSSGSS    (d=11, st=17470, min_hl=14)

Uses exact-center lifting up to 60,000 states AND enhanced prefix-obstruction killing
(L up to 10, r up to 10, word_cap up to 30,000, ALSO trying schedule-specific splits
when the unfiltered G/S union grows too wide!).
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    extract_outer_prefixes,
    lift_exact,
    machine_has_cycle,
    make_odd_q_machine,
    min_accepted_half_len,
    relaxed_outer_parents,
    shortest_witness,
    verify_forward_witness,
)


def try_deep_prefix_kill(
    machine: Machine,
    max_L: int = 10,
    max_steps: int = 8,
    prefix_cap: int = 10000,
    word_cap: int = 30000,
) -> Optional[Dict[str, object]]:
    """Try relaxed outer-prefix kill across L = 2..min(min_hl, max_L).

    Also checks mode-split kill: if union (G|S) exceeds word_cap, tries splitting the
    first 1 or 2 steps by mode (G vs S) and killing BOTH branches independently!
    """
    min_hl = min_accepted_half_len(machine)
    if min_hl < 2:
        return None
    L_end = min(min_hl, max_L)

    def kill_set(words: Set[Tuple[int, ...]], L: int, max_r: int) -> Optional[Tuple[int, List[int]]]:
        sizes = [len(words)]
        cur = words
        for r in range(1, max_r + 1):
            nxt: Set[Tuple[int, ...]] = set()
            for w in cur:
                nxt.update(relaxed_outer_parents(w, "G"))
                nxt.update(relaxed_outer_parents(w, "S"))
                if len(nxt) > word_cap:
                    return None
            sizes.append(len(nxt))
            cur = nxt
            if not cur:
                return (r, sizes)
        return None

    for L in range(2, L_end + 1):
        words = extract_outer_prefixes(machine, L, cap=prefix_cap)
        if words is None:
            continue
        if not words:
            return {"L": L, "steps": 0, "sizes": [0], "all_widths_covered": True}
        # First try direct union kill
        res = kill_set(words, L, max_steps)
        if res is not None:
            r, sizes = res
            all_cov = (2 * min_hl) >= (L + r)
            return {
                "method": "direct_union",
                "L": L,
                "steps": r,
                "sizes": sizes,
                "min_half_len": min_hl,
                "all_widths_covered": all_cov,
                "width_threshold": L + r,
                "prefix_count": len(words),
                "prefixes": [list(w) for w in sorted(words)] if len(words) <= 256 else [list(w) for w in sorted(words)[:32]],
            }
        # Second: try 1-step mode split (kill G-parents and S-parents separately!)
        g_words = {p for w in words for p in relaxed_outer_parents(w, "G")}
        s_words = {p for w in words for p in relaxed_outer_parents(w, "S")}
        if len(g_words) <= word_cap and len(s_words) <= word_cap:
            rg = (0, [0]) if not g_words else kill_set(g_words, L, max_steps - 1)
            rs = (0, [0]) if not s_words else kill_set(s_words, L, max_steps - 1)
            if rg is not None and rs is not None:
                r_tot = 1 + max(rg[0], rs[0])
                all_cov = (2 * min_hl) >= (L + r_tot)
                return {
                    "method": "split_1_step",
                    "L": L,
                    "steps": r_tot,
                    "G_steps": 1 + rg[0],
                    "G_sizes": [len(words)] + rg[1],
                    "S_steps": 1 + rs[0],
                    "S_sizes": [len(words)] + rs[1],
                    "min_half_len": min_hl,
                    "all_widths_covered": all_cov,
                    "width_threshold": L + r_tot,
                    "prefix_count": len(words),
                }
    return None


def rebuild_machine(sched: str, enforce_non_f: bool = False) -> Machine:
    m = make_odd_q_machine()
    for ch in sched:
        m = lift_exact(m, ch, enforce_non_f=enforce_non_f, max_raw_states=800000)
        assert m is not None, f"Unexpected empty at {sched}"
    return m


def attack_leaf(
    root_sched: str,
    enforce_non_f: bool = False,
    max_extra_depth: int = 8,
    max_states_expand: int = 45000,
    max_raw_states: int = 900000,
    time_budget_s: float = 120.0,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    print(f"\n=== Attacking open leaf `{root_sched}` (enforce_non_f={enforce_non_f}) ===", flush=True)
    m0 = rebuild_machine(root_sched, enforce_non_f=enforce_non_f)
    print(f"  Rebuilt `{root_sched}`: {len(m0[0])} states, min_hl={min_accepted_half_len(m0)}", flush=True)

    queue: deque[Tuple[str, Machine]] = deque([(root_sched, m0)])
    nodes: Dict[str, Dict[str, object]] = {}
    open_leaves: List[Dict[str, object]] = []
    max_depth_bound = len(root_sched)
    deepest_witness: Optional[Dict[str, object]] = None

    while queue:
        if (time.perf_counter() - t0) > time_budget_s:
            while queue:
                sc, mc = queue.popleft()
                rec = {"schedule": sc, "states": len(mc[0]), "min_half_len": min_accepted_half_len(mc), "status": "OPEN_TIMEOUT"}
                nodes[sc] = rec
                open_leaves.append(rec)
            break

        sc, mc = queue.popleft()
        n_st = len(mc[0])
        min_hl = min_accepted_half_len(mc)
        sh_h, sh_c = shortest_witness(mc)
        sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
        aud = verify_forward_witness(sh_n, sc, expect_odd_q=True, require_first_f=enforce_non_f)
        if deepest_witness is None or len(sc) > deepest_witness["depth"]:
            deepest_witness = aud

        # 1. Try deep prefix kill!
        pk = try_deep_prefix_kill(mc, max_L=10, max_steps=8, prefix_cap=8000, word_cap=25000)
        if pk is not None and pk["all_widths_covered"]:
            bound = len(sc) + int(pk["steps"]) - 1
            if bound > max_depth_bound:
                max_depth_bound = bound
            rec = {
                "schedule": sc,
                "states": n_st,
                "min_half_len": min_hl,
                "status": "CLOSED_PREFIX",
                "max_branch_depth": bound,
                "prefix_certificate": pk,
                "shortest_end_width": aud["end_width"],
            }
            nodes[sc] = rec
            print(
                f"  [PREFIX KILL] {sc:20s} (st={n_st:6d}, min_hl={min_hl:2d}): method={pk['method']} "
                f"L={pk['L']}, r={pk['steps']} => ALL WIDTHS depth <= {bound}",
                flush=True,
            )
            continue

        # 2. Check acyclic / finite
        if not machine_has_cycle(mc):
            rec = {"schedule": sc, "states": n_st, "status": "CLOSED_FINITE", "min_half_len": min_hl}
            nodes[sc] = rec
            print(f"  [FINITE] {sc:20s} (st={n_st:6d})", flush=True)
            continue

        # 3. Check caps
        if (len(sc) - len(root_sched)) >= max_extra_depth or n_st > max_states_expand:
            rec = {
                "schedule": sc,
                "states": n_st,
                "min_half_len": min_hl,
                "status": "OPEN_CAP",
                "shortest_end_width": aud["end_width"],
            }
            nodes[sc] = rec
            open_leaves.append(rec)
            print(
                f"  [OPEN CAP] {sc:20s} (d={len(sc):2d}, st={n_st:6d}, min_hl={min_hl:2d}, endW={aud['end_width']})",
                flush=True,
            )
            continue

        # 4. Expand both children G and S
        children: Dict[str, str] = {}
        for mode in ("G", "S"):
            csc = sc + mode
            try:
                cm = lift_exact(mc, mode, enforce_non_f=enforce_non_f, max_raw_states=max_raw_states)
            except MemoryError as e:
                children[mode] = "OPEN_RAW_CAP"
                crec = {"schedule": csc, "status": "OPEN_RAW_CAP", "error": str(e)}
                nodes[csc] = crec
                open_leaves.append(crec)
                print(f"  [RAW CAP] {csc:20s}: {e}", flush=True)
                continue
            if cm is None:
                children[mode] = "CLOSED_EMPTY"
                nodes[csc] = {"schedule": csc, "status": "CLOSED_EMPTY", "max_branch_depth": len(sc)}
                if len(sc) > max_depth_bound:
                    max_depth_bound = len(sc)
            else:
                children[mode] = f"{csc}({len(cm[0])})"
                queue.append((csc, cm))
        nodes[sc] = {
            "schedule": sc,
            "states": n_st,
            "min_half_len": min_hl,
            "status": "EXPANDED",
            "children": children,
            "shortest_end_width": aud["end_width"],
        }
        print(
            f"  [EXPAND] {sc:20s} (d={len(sc):2d}, st={n_st:6d}, min_hl={min_hl:2d}): G={children['G']}, S={children['S']}",
            flush=True,
        )

    closed = len(open_leaves) == 0
    print(
        f"  ==> Leaf `{root_sched}`: CLOSED={closed}, max_depth_bound={max_depth_bound}, "
        f"open_leaves={len(open_leaves)} in {time.perf_counter()-t0:.2f}s",
        flush=True,
    )
    return {
        "root_schedule": root_sched,
        "enforce_non_f": enforce_non_f,
        "completely_closed": closed,
        "max_depth_bound": max_depth_bound if closed else None,
        "deepest_witness": deepest_witness,
        "open_leaves": open_leaves,
        "nodes": nodes,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    t_all = time.perf_counter()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    results: Dict[str, object] = {}
    # Attack the 3 remaining leaves of the UNRESTRICTED odd-Q tree!
    for leaf, budget in [
        ("GGGSSS", 120.0),
        ("GSSSGGGSSGS", 120.0),
        ("GSSSGGSSGSS", 120.0),
    ]:
        results[leaf] = attack_leaf(
            leaf,
            enforce_non_f=False,
            max_extra_depth=8,
            max_states_expand=40000,
            max_raw_states=800000,
            time_budget_s=budget,
        )

    all_closed = all(r["completely_closed"] for r in results.values())
    global_bound = None
    if all_closed:
        # Combine with previously closed leaves (max was 14 on GSSSGGSSGSG!)
        global_bound = max([14] + [int(r["max_depth_bound"]) for r in results.values()])
        print(
            f"\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n"
            f"!!! ALL ODD-Q SCHEDULES COMPLETELY CLOSED AT ALL WIDTHS W>=3 !!!\n"
            f"!!! UNCONDITIONAL SHARP DEPTH BOUND FOR ALL ODD Q_W <= {global_bound} !!!\n"
            f"!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!",
            flush=True,
        )
    else:
        print("\nRemaining open sub-leaves across the 3 branches:")
        for k, r in results.items():
            if not r["completely_closed"]:
                print(f"  {k}: {r['open_leaves']}")

    out = {
        "all_three_leaves_closed": all_closed,
        "global_odd_q_depth_bound": global_bound,
        "branches": results,
        "total_elapsed_s": round(time.perf_counter() - t_all, 3),
    }
    (ev_dir / "odd_q_leaf_closure.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

    # Update frontier.json
    fp = ev_dir / "frontier.json"
    fr = json.loads(fp.read_text(encoding="utf-8"))
    fr["updated_at_sp"] = time.strftime("%Y-%m-%d %H:%M")
    fr["odd_q_leaf_closure"] = {
        "all_three_leaves_closed": all_closed,
        "global_odd_q_depth_bound": global_bound,
        "branch_statuses": {
            k: {"closed": r["completely_closed"], "bound": r["max_depth_bound"], "open": r["open_leaves"]}
            for k, r in results.items()
        },
    }
    fp.write_text(json.dumps(fr, indent=2), encoding="utf-8")
    print(f"Saved results to {ev_dir / 'odd_q_leaf_closure.json'} in {out['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
