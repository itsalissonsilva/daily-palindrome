"""Focused high-power attack on the SOLE remaining open leaf `GGGSSSSG` of the entire odd-Q tree,
plus exact diagnosis of universal forbidden schedules (`GGSG`, `GSGG`, etc.) for ALL of F!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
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


def inspect_prefixes(machine: Machine, max_L: int = 12, cap: int = 50000) -> Dict[int, object]:
    info = {}
    min_hl = min_accepted_half_len(machine)
    for L in range(1, min(min_hl, max_L) + 1):
        ws = extract_outer_prefixes(machine, L, cap=cap)
        if ws is None:
            info[L] = "EXCEEDED_CAP"
            break
        info[L] = len(ws)
        if L <= 8 and len(ws) <= 64:
            print(f"    L={L}: {len(ws)} prefixes -> sample {sorted(ws)[:8]}", flush=True)
        else:
            print(f"    L={L}: {len(ws)} prefixes", flush=True)
    return info


def try_schedule_tree_prefix_kill(
    words: Set[Tuple[int, ...]],
    L: int,
    min_hl: int,
    max_r: int = 8,
    word_cap: int = 40000,
) -> Optional[Dict[str, object]]:
    """Recursive schedule-splitting prefix killer!

    Tries to prove every schedule of length <= max_r starting from `words` empties.
    Uses DFS over schedules ('G', 'S') with memoization on frozenset? No, pure branch splitting:
    if a union step stays small, use union; if union grows, branch into G and S separately!
    Returns exact finite tree certificate of dead branches if ALL branches empty!
    """
    def solve(cur: Set[Tuple[int, ...]], depth: int) -> Optional[Tuple[int, Dict[str, object]]]:
        if not cur:
            return (depth, {"status": "EMPTY", "depth": depth})
        if depth >= max_r:
            return None
        if len(cur) > word_cap:
            return None

        # Check G and S children separately
        g_set: Set[Tuple[int, ...]] = set()
        g_ok = True
        for w in cur:
            g_set.update(relaxed_outer_parents(w, "G"))
            if len(g_set) > word_cap:
                g_ok = False
                break

        s_set: Set[Tuple[int, ...]] = set()
        s_ok = True
        for w in cur:
            s_set.update(relaxed_outer_parents(w, "S"))
            if len(s_set) > word_cap:
                s_ok = False
                break

        if not g_ok or not s_ok:
            return None

        # Quick win: if union is small (<= 1500), try union first to keep certificate super tiny!
        if g_set and s_set and len(g_set | s_set) <= 1500:
            u_res = solve(g_set | s_set, depth + 1)
            if u_res is not None:
                return (u_res[0], {"mode": "UNION", "size": len(cur), "next": u_res[1]})

        # Otherwise kill G and S branches separately!
        g_res = solve(g_set, depth + 1)
        if g_res is None:
            return None
        s_res = solve(s_set, depth + 1)
        if s_res is None:
            return None
        return (
            max(g_res[0], s_res[0]),
            {"mode": "SPLIT", "size": len(cur), "G": g_res[1], "S": s_res[1]},
        )

    res = solve(words, 0)
    if res is None:
        return None
    max_r_used, cert = res
    return {
        "L": L,
        "max_r": max_r_used,
        "min_half_len": min_hl,
        "all_widths_covered": (2 * min_hl) >= (L + max_r_used),
        "width_threshold": L + max_r_used,
        "initial_prefix_count": len(words),
        "tree_cert": cert,
    }


def attack_gggssssg(enforce_non_f: bool = False) -> Dict[str, object]:
    t0 = time.perf_counter()
    print(f"\n=== Attacking SOLE remaining odd-Q leaf `GGGSSSSG` (enforce_non_f={enforce_non_f}) ===", flush=True)
    m = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=enforce_non_f, max_raw_states=1500000)
        assert m is not None
    min_hl = min_accepted_half_len(m)
    sh_h, sh_c = shortest_witness(m)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud = verify_forward_witness(sh_n, "GGGSSSSG", expect_odd_q=True, require_first_f=enforce_non_f)
    print(f"  `GGGSSSSG`: states={len(m[0])}, min_hl={min_hl}, shortest startW={aud['start_width']}->endW={aud['end_width']}", flush=True)
    print("  Outer prefix counts of `GGGSSSSG`:", flush=True)
    pinfo = inspect_prefixes(m, max_L=10, cap=30000)

    # Try recursive schedule-splitting prefix kill on GGGSSSSG directly!
    for L in range(4, min(min_hl, 10) + 1):
        ws = extract_outer_prefixes(m, L, cap=20000)
        if ws is None:
            break
        print(f"  Trying recursive schedule-split prefix kill on `GGGSSSSG` at L={L} (|P_L|={len(ws)})...", flush=True)
        pk = try_schedule_tree_prefix_kill(ws, L, min_hl, max_r=9, word_cap=30000)
        if pk is not None and pk["all_widths_covered"]:
            bound = 8 + int(pk["max_r"]) - 1
            print(f"  !!! [KILLED DIRECTLY] `GGGSSSSG` at L={L}, r={pk['max_r']} => ALL WIDTHS depth <= {bound} !!!", flush=True)
            return {
                "enforce_non_f": enforce_non_f,
                "closed": True,
                "max_depth_bound": bound,
                "kill_method": "direct_schedule_split_prefix",
                "prefix_counts": pinfo,
                "certificate": pk,
                "elapsed_s": round(time.perf_counter() - t0, 3),
            }

    # If not killed directly, lift BOTH children GGGSSSSGG and GGGSSSSGS!
    print("  Not killed directly; lifting children `GGGSSSSGG` and `GGGSSSSGS`...", flush=True)
    children_res: Dict[str, object] = {}
    queue: deque[Tuple[str, Machine]] = deque()
    for mode in ("G", "S"):
        cs = "GGGSSSSG" + mode
        try:
            cm = lift_exact(m, mode, enforce_non_f=enforce_non_f, max_raw_states=2500000)
        except MemoryError as e:
            print(f"  {cs}: RAW CAP {e}", flush=True)
            children_res[cs] = {"status": "OPEN_RAW_CAP", "error": str(e)}
            continue
        if cm is None:
            print(f"  {cs}: CLOSED_EMPTY!!", flush=True)
            children_res[cs] = {"status": "CLOSED_EMPTY", "max_branch_depth": 8}
        else:
            c_hl = min_accepted_half_len(cm)
            ch_h, ch_c = shortest_witness(cm)
            ch_n = dec_realize_half(ch_h, None if ch_c == -1 else ch_c)
            c_aud = verify_forward_witness(ch_n, cs, expect_odd_q=True, require_first_f=enforce_non_f)
            print(
                f"  {cs}: states={len(cm[0])}, min_hl={c_hl}, shortest startW={c_aud['start_width']}->endW={c_aud['end_width']}",
                flush=True,
            )
            queue.append((cs, cm))

    open_leaves = []
    max_bound = 8
    while queue:
        sc, mc = queue.popleft()
        c_hl = min_accepted_half_len(mc)
        print(f"  Inspecting `{sc}` (st={len(mc[0])}, min_hl={c_hl}):", flush=True)
        cpinfo = inspect_prefixes(mc, max_L=10, cap=25000)
        killed = False
        for L in range(4, min(c_hl, 10) + 1):
            ws = extract_outer_prefixes(mc, L, cap=15000)
            if ws is None:
                break
            pk = try_schedule_tree_prefix_kill(ws, L, c_hl, max_r=9, word_cap=30000)
            if pk is not None and pk["all_widths_covered"]:
                b = len(sc) + int(pk["max_r"]) - 1
                max_bound = max(max_bound, b)
                print(f"  !!! [KILLED] `{sc}` at L={L}, r={pk['max_r']} => ALL WIDTHS depth <= {b} !!!", flush=True)
                children_res[sc] = {"status": "CLOSED_PREFIX", "max_branch_depth": b, "certificate": pk, "prefix_counts": cpinfo}
                killed = True
                break
        if killed:
            continue
        if len(sc) >= 12 or len(mc[0]) > 120000:
            rec_o = {"schedule": sc, "states": len(mc[0]), "min_half_len": c_hl, "status": "OPEN_CAP", "prefix_counts": cpinfo}
            children_res[sc] = rec_o
            open_leaves.append(rec_o)
            continue
        for mode in ("G", "S"):
            nsc = sc + mode
            try:
                nm = lift_exact(mc, mode, enforce_non_f=enforce_non_f, max_raw_states=2500000)
            except MemoryError as e:
                rec_o = {"schedule": nsc, "status": "OPEN_RAW_CAP", "error": str(e)}
                children_res[nsc] = rec_o
                open_leaves.append(rec_o)
                continue
            if nm is None:
                print(f"    {nsc}: CLOSED_EMPTY!!", flush=True)
                children_res[nsc] = {"status": "CLOSED_EMPTY", "max_branch_depth": len(sc)}
                max_bound = max(max_bound, len(sc))
            else:
                print(f"    {nsc}: states={len(nm[0])}, min_hl={min_accepted_half_len(nm)}", flush=True)
                queue.append((nsc, nm))

    closed = len(open_leaves) == 0 and all(
        v.get("status") not in ("OPEN_RAW_CAP", "OPEN_CAP") for v in children_res.values()
    )
    return {
        "enforce_non_f": enforce_non_f,
        "closed": closed,
        "max_depth_bound": max_bound if closed else None,
        "prefix_counts": pinfo,
        "children": children_res,
        "open_leaves": open_leaves,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def diagnose_all_f_forbidden_schedules() -> Dict[str, object]:
    """Check ALL forbidden binary schedules of length <= 7 for ALL of F using outer-prefix projection!"""
    print("\n=== Diagnosing Universal Forbidden Schedules for ALL of F (outer prefixes L=1..4) ===", flush=True)
    # Start with all L-letter outer prefixes in F: p_0 in 1..9, p_1..p_{L-1} in 0..9
    # Wait: check exact outer-column witness for GGSG and GSGG!
    for L in (1, 2, 3):
        # Generate all F prefixes of length L
        f_words: Set[Tuple[int, ...]] = {(p0,) for p0 in range(1, 10)}
        for _ in range(L - 1):
            f_words = {w + (p,) for w in f_words for p in range(10)}
        # Test depth-4 schedules on f_words
        dead_d4 = []
        for bits in range(16):
            sched = "".join("G" if (bits >> (3 - i)) & 1 else "S" for i in range(4))
            cur = f_words
            for ch in sched:
                cur = {p for w in cur for p in relaxed_outer_parents(w, ch)}
                if not cur:
                    break
            if not cur:
                dead_d4.append(sched)
        print(f"  Outer L={L} (|F_L|={len(f_words)}): dead depth-4 schedules = {dead_d4}", flush=True)

    # Trace GGSG specifically at L=2 to get the minimal human-readable proof!
    print("  Tracing GGSG at L=2 (outer 2 columns of F):")
    cur = {(p0, p1) for p0 in range(1, 10) for p1 in range(10)}
    trace_ggsg = []
    for ch in "GGSG":
        cur = {p for w in cur for p in relaxed_outer_parents(w, ch)}
        trace_ggsg.append({"after": ch, "count": len(cur), "sample": sorted(cur)[:15]})
        print(f"    after {ch}: {len(cur)} prefixes, sample={sorted(cur)[:10]}")

    print("  Tracing GSGG at L=1 (outer 1 column of F):")
    cur1 = {(p0,) for p0 in range(1, 10)}
    trace_gsgg = []
    for ch in "GSGG":
        cur1 = {p for w in cur1 for p in relaxed_outer_parents(w, ch)}
        trace_gsgg.append({"after": ch, "count": len(cur1), "sample": sorted(cur1)[:15]})
        print(f"    after {ch}: {len(cur1)} prefixes, sample={sorted(cur1)[:10]}")

    # Also check ALL schedules of length 5 & 6 at L=2 (fast!)
    f2 = {(p0, p1) for p0 in range(1, 10) for p1 in range(10)}
    dead_new = {5: [], 6: []}
    # BFS of surviving schedules at L=2
    surv = {"": f2}
    for d in range(1, 7):
        nxt = {}
        for sc, ws in sorted(surv.items()):
            for ch in ("G", "S"):
                nws = {p for w in ws for p in relaxed_outer_parents(w, ch)}
                if not nws:
                    if d in dead_new:
                        dead_new[d].append(sc + ch)
                else:
                    nxt[sc + ch] = nws
        surv = nxt
        print(f"  Outer L=2 depth {d}: {len(surv)}/{2**d} schedules survive", flush=True)
    print(f"  New minimal dead schedules at L=2: d=5 -> {dead_new[5]}, d=6 -> {dead_new[6]}")

    return {"trace_ggsg_L2": trace_ggsg, "trace_gsgg_L1": trace_gsgg, "minimal_dead_L2": dead_new}


def main() -> None:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    diag = diagnose_all_f_forbidden_schedules()
    res_unr = attack_gggssssg(enforce_non_f=False)

    out = {"all_f_schedule_diag": diag, "gggssssg_unrestricted": res_unr}
    (ev_dir / "gggssssg_closure.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

    # Update frontier.json
    fp = ev_dir / "frontier.json"
    fr = json.loads(fp.read_text(encoding="utf-8"))
    fr["updated_at_sp"] = time.strftime("%Y-%m-%d %H:%M")
    fr["gggssssg_closure"] = {
        "closed": res_unr["closed"],
        "max_depth_bound": res_unr["max_depth_bound"],
        "open_leaves": res_unr.get("open_leaves", []),
    }
    if res_unr["closed"]:
        global_b = max(17, int(res_unr["max_depth_bound"]))
        fr["odd_q_ALL_SCHEDULES_CLOSED"] = True
        fr["odd_q_UNCONDITIONAL_DEPTH_BOUND"] = global_b
        print(
            f"\n*********************************************************************\n"
            f"*** COMPLETE ALL-WIDTH RESOLUTION OF ALL ODD FLAT TARGETS Q_{{2m+1}} ***\n"
            f"*** EVERY HISTORY TO ANY ODD Q_W HAS DEPTH <= {global_b} (ALL WIDTHS!) ***\n"
            f"*********************************************************************",
            flush=True,
        )
    fp.write_text(json.dumps(fr, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
