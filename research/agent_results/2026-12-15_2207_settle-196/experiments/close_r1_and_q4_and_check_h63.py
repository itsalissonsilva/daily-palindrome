"""Push `R_1_even = (1, 1, ..., 1)` and `Q_c4_even` to closure or deep witnesses,
audit exact leaf lists of all closed constant rows R_r, AND inspect the mod-9 structure
+ exact kill column of H=63 at d=27->G!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    dec_row,
    dec_step,
    lift_exact,
    make_odd_q_machine,
    min_accepted_half_len,
    shortest_witness,
    try_prefix_obstruction,
    verify_forward_witness,
)
from settle_gggssssgs import make_const_q_machine
from test_f_slices_and_periodic import make_alphabet_f_machine
from test_ray_depth27 import (
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)
from diagnose_d28_kill import diagnose_G_kill


def detailed_close(
    tag: str,
    root: Machine,
    max_depth: int = 14,
    max_states: int = 50000,
    time_budget_s: float = 40.0,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    q: deque[Tuple[str, Machine]] = deque([("", root)])
    closed_leaves = []
    open_leaves = []
    max_bound = 0
    expanded = 0

    while q and (time.perf_counter() - t0) < time_budget_s:
        sc, m = q.popleft()
        d = len(sc)
        n_st = len(m[0])
        hl = min_accepted_half_len(m)

        if d >= 4:
            pk = try_prefix_obstruction(m, max_L=min(10, hl), max_steps=8, word_cap=30000)
            if pk is not None and pk["all_widths_covered"]:
                b = d + int(pk["steps"]) - 1
                max_bound = max(max_bound, b)
                closed_leaves.append({
                    "sched": sc, "type": "PREFIX", "states": n_st, "min_hl": hl,
                    "L": pk["L"], "steps": pk["steps"], "sizes": pk["sizes"], "bound": b,
                })
                continue

        if d >= max_depth or n_st > max_states:
            hw, ctr = shortest_witness(m)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            open_leaves.append({"sched": sc, "states": n_st, "min_hl": hl, "sample_seed_W": len(str(wn))})
            continue

        expanded += 1
        for mode in ("G", "S"):
            nsc = sc + mode
            try:
                cm = lift_exact(m, mode, enforce_non_f=False, max_raw_states=700000)
            except MemoryError:
                open_leaves.append({"sched": nsc, "states": -1, "min_hl": -1})
                continue
            if cm is None:
                max_bound = max(max_bound, d)
                closed_leaves.append({"sched": nsc, "type": "EMPTY", "bound": d})
            else:
                q.append((nsc, cm))

    while q:
        sc, m = q.popleft()
        open_leaves.append({"sched": sc, "states": len(m[0]), "min_hl": min_accepted_half_len(m)})

    closed = len(open_leaves) == 0
    kraft = False
    if closed and closed_leaves:
        ml = max(len(x["sched"]) for x in closed_leaves)
        kraft = sum(1 << (ml - len(x["sched"])) for x in closed_leaves) == (1 << ml)

    print(
        f"  {tag:14s}: CLOSED={str(closed):5s} Kraft={str(kraft):5s} bound={str(max_bound if closed else None):4s} "
        f"exp={expanded:3d} cl={len(closed_leaves):3d} op={len(open_leaves):2d} "
        f"open={[(x['sched'], x.get('states'), x.get('min_hl')) for x in open_leaves[:5]]} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    return {
        "tag": tag,
        "closed": closed,
        "kraft": kraft,
        "bound": max_bound if closed else None,
        "expanded": expanded,
        "closed_leaves": closed_leaves,
        "open_leaves": open_leaves,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    res: Dict[str, object] = {}
    print("=== 1. Exact Detailed Closure Certificates for Closed Constant Rows R_r ===", flush=True)
    for r, is_odd in [(2, True), (4, True), (6, True), (8, True), (3, False), (6, False), (7, False), (5, False)]:
        tag = f"R_{r}_{'odd' if is_odd else 'even'}"
        m = make_alphabet_f_machine([r], [r], [r] if is_odd else [], is_odd)
        res[tag] = detailed_close(tag, m, max_depth=12, max_states=30000, time_budget_s=20.0)

    print("\n=== 2. Push R_1_even = (1, 1, ..., 1) and Q_c4_even Deeper ===", flush=True)
    m_r1 = make_alphabet_f_machine([1], [1], [], False)
    res["R_1_even"] = detailed_close("R_1_even", m_r1, max_depth=14, max_states=60000, time_budget_s=45.0)

    m_q4e = make_const_q_machine(4, False)
    res["Q_c4_even"] = detailed_close("Q_c4_even", m_q4e, max_depth=14, max_states=150000, time_budget_s=60.0)

    # Check 196 finite avoidance t=1..30 for ALL constant rows R_1..9!
    n = 196
    r_hits = {f"R_{r}": False for r in range(1, 10)}
    for _ in range(1, 31):
        n = dec_step(n)
        row = dec_row(n)
        for r in range(1, 10):
            if all(x == r for x in row):
                r_hits[f"R_{r}"] = True
    print(f"  196 finite check t=1..30 hits on R_1..9: {r_hits}", flush=True)
    res["196_R_hits_t1_to_30"] = r_hits

    print("\n=== 3. Exact Kill Column of H=63 at d=27->G ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None
    dag = extract_exact_hl_dag(m8, 63)
    assert dag is not None
    dag = minimize_layered_dag(dag)
    for _ in range(4):
        for ch in "SSSG":
            dag = lift_layered_dag(dag, ch, max_layer_states=900000)
            assert dag is not None
    # Record mod-9 classes at every column of H=63 d=24!
    mod9_cols = [sorted({u % 9 for d in dag[0][c] for u in d.keys()}) for c in range(len(dag[0]) - 1)]  # type: ignore[arg-type, union-attr]
    print(f"  H=63 d=24 (209 st): mod-9 per column (len={len(mod9_cols)}): {mod9_cols[:25]}", flush=True)
    for ch in "SSS":
        dag = lift_layered_dag(dag, ch, max_layer_states=900000)
        assert dag is not None
    res["H63_d28_diag"] = diagnose_G_kill(dag, "H=63 d=27->G")
    res["H63_d24_mod9"] = mod9_cols

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "r_and_q4_and_h63_certs.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/r_and_q4_and_h63_certs.json.", flush=True)


if __name__ == "__main__":
    main()
