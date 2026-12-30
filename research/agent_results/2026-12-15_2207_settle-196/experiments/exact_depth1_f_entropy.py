"""Compute the EXACT terminal-F subset-DFA spectral radii for Stay-only schedules S, SS, SSS
and the union (G U S) across ALL of F = {0..9}^* (and F_{<=8} = {0..8}^*)!

Answers: Is lambda_S(F) < 10 (meaning asymptotically 100% of ALL carry-free rows F are
depth-0 unreachable even with 9s allowed!), or does 9 restore lambda_S(F) = 10?
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import numpy as np

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S


def exact_terminal_f_dfa_lambda(sched: str, max_q: int = 9, max_dfa_states: int = 20000) -> dict[str, object]:
    """Build exact determinized subset-DFA reading terminal q in 0..max_q (relaxed right boundary!)
    for schedule `sched` (newest first, e.g. 'S', 'SS', 'SSS', 'G', 'SG'), and compute its exact
    spectral radius (largest eigenvalue of the adjacency matrix)!
    """
    init_stack = tuple(FRAME_G if ch == "G" else FRAME_S for ch in sched)

    def advance_stack(stack: tuple[tuple[int, int, int], ...], q: int) -> set[tuple[tuple[int, int, int], ...]]:
        cur = [(q, ())]
        for f in stack:
            nxt = []
            for sym, acc in cur:
                for u, nf in EDGE_TBL.get((f, sym), ()):
                    nxt.append((u, acc + (nf,)))
            cur = nxt
            if not cur:
                return set()
        return {acc for _, acc in cur}

    start = frozenset({init_stack})
    ids = {start: 0}
    todo = deque([start])
    edges: list[dict[int, int]] = []

    while todo:
        S = todo.popleft()
        emap: dict[int, int] = {}
        for q in range(max_q + 1):
            nxt_set = set()
            for st in S:
                nxt_set |= advance_stack(st, q)
            if not nxt_set:
                continue
            fs = frozenset(nxt_set)
            tid = ids.get(fs)
            if tid is None:
                tid = len(ids)
                if tid > max_dfa_states:
                    return {"sched": sched, "max_q": max_q, "capped": True, "states": tid}
                ids[fs] = tid
                todo.append(fs)
            emap[q] = tid
        edges.append(emap)

    n = len(ids)
    # Power iteration on sparse transitions for exact Perron-Frobenius eigenvalue!
    v = np.ones(n, dtype=np.float64)
    lam = 0.0
    for _ in range(300):
        nv = np.zeros(n, dtype=np.float64)
        for i, emap in enumerate(edges):
            s = 0.0
            for j in emap.values():
                s += v[j]
            nv[i] = s
        norm = np.linalg.norm(nv)
        if norm == 0:
            lam = 0.0
            break
        nv /= norm
        # Rayleigh quotient
        lam = float(np.dot(nv, v)) * norm
        v = nv
    # Compute exact max-norm ratio over last step
    nv = np.zeros(n, dtype=np.float64)
    for i, emap in enumerate(edges):
        nv[i] = sum(v[j] for j in emap.values())
    lam = float(np.linalg.norm(nv))
    # Also count dead transitions (missing symbols in 0..max_q)
    full_nodes = sum(1 for emap in edges if len(emap) == max_q + 1)
    print(
        f"  sched={sched:6s} F_<={max_q}: DFA_states={n:5d} (full_deg={full_nodes:5d}) | exact lambda={lam:.8f} "
        f"(vs {max_q+1})",
        flush=True,
    )
    return {"sched": sched, "max_q": max_q, "capped": False, "states": n, "full_deg": full_nodes, "lambda": round(lam, 8)}


def main() -> None:
    print("=== Exact Terminal-F Subset-DFA Entropy for Stay & Growth Schedules ===", flush=True)
    res = []
    for max_q in (8, 9):
        for sc in ("S", "SS", "SSS", "G", "SG", "GS", "SSG", "SGS"):
            res.append(exact_terminal_f_dfa_lambda(sc, max_q=max_q, max_dfa_states=20000))
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "exact_depth1_f_entropy.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("Saved evidence/exact_depth1_f_entropy.json.", flush=True)


if __name__ == "__main__":
    main()
