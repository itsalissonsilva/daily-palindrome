"""Check alternating (b-1)^k bulk outer cycles across bases b = 2..17 to see WHICH bases
admit small proven regular Lychrel templates (specifically comparing b=2, 4, 8, 10, 11, 16, 17)!
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict, List, Set, Tuple


def step_prefix_alt_bm1(A: Tuple[int, ...], b: int, e_in: int) -> Tuple[Tuple[int, ...], str, int]:
    """Exact deterministic evolution of outer prefix A in front of alternating (b-1)^k bulk in base b.
    Low side enters bulk with c_lo_out; high side enters A[L-1] from bulk with e_in in {0, 1}.
    Since bulk is (b-1)^k with opposite carries:
      high side carry entering A[L-1] is e_in;
      low side carry exiting A[L-1] MUST equal 1 - e_in to keep bulk at (b-1)^k!
    Wait: let's check BOTH exact preservation of (b-1)^k AND general stepping where bulk digit is
    lo_bulk = (b-1 + c_lo_out) % b, hi_bulk = (b-1 + e_in) % b!
    If c_lo_out == 1 - e_in, then lo_bulk + hi_bulk = b - 1 (bulk stays (b-1)^k!).
    If c_lo_out == e_in, then bulk becomes 0^k (if both 1) or (2b-2)^k (if both 0) — which kills the (b-1)^k bulk!
    """
    L = len(A)
    # Forward pass on low half
    lo = [0] * L
    c = 0
    for i in range(L):
        s = A[i] + c
        lo[i] = s % b
        c = s // b
    c_lo_out = c
    if c_lo_out != 1 - e_in:
        return ((), "BULK_BROKEN", -1)

    # Backward pass on high half (entering A[L-1] with carry e_in)
    hi = [0] * L
    ch = e_in
    for i in range(L - 1, -1, -1):
        s = A[i] + ch
        hi[i] = s % b
        ch = s // b
    grew = ch  # carry out at MSB!

    # Bulk digits
    lo_b = (b - 1 + c_lo_out) % b
    hi_b = (b - 1 + e_in) % b
    assert lo_b + hi_b == b - 1

    if grew == 0:
        # Stay: row'[i] = lo[i] + hi[i]
        An = [lo[i] + hi[i] for i in range(L)]
        step = "S"
    else:
        # Growth: row'[0] = lo[0] + 1, row'[i] = lo[i] + hi[i-1] for i=1..L-1, row'[L] = lo_b + hi[L-1]
        An = [lo[0] + 1] + [lo[i] + hi[i - 1] for i in range(1, L)] + [lo_b + hi[L - 1]]
        step = "G"

    # Strip trailing (b-1)s that match the bulk!
    while An and An[-1] == b - 1:
        An.pop()
    return (tuple(An), step, 1 - e_in if False else e_in)  # Wait: next e_in can be 0 or 1 depending on center!


def search_base(b: int, max_len: int = 3) -> dict:
    """In base b, find ALL finite cycles of (A, e_in) with len(A) <= max_len (allowing e_in to flip or stay
    deterministically — wait: on a finite seed, e_in at step t is determined by the center! So any valid
    outer cycle has a sequence of (A_t, e_t) where at each step e_t = 1 - c_lo_out(A_t), which is UNIQUELY
    determined by A_t alone!!).
    HOLD ON! CHECK THAT!
    At any prefix A, c_lo_out(A) is 100% DETERMINED by A (since c_0 = 0)!
    And to preserve the (b-1)^k bulk, we MUST have e_in = 1 - c_lo_out(A)!
    So the map A -> A' is 100% DETERMINISTIC (UNIQUE next state!)!
    """
    from itertools import product

    def nxt_state(A: Tuple[int, ...]) -> Tuple[Tuple[int, ...], str, int]:
        L = len(A)
        c = 0
        for v in A:
            c = (v + c) // b
        e_in = 1 - c
        An, step, _ = step_prefix_alt_bm1(A, b, e_in)
        return An, step, e_in

    # Exhaustively test all A of length 1..max_len with A[0] >= 1 and A[-1] != b-1
    cycles: Dict[Tuple[Tuple[int, ...], ...], Tuple[str, List[int]]] = {}
    tested = 0
    for L in range(1, max_len + 1):
        # Cap search for large bases
        if (2 * b - 1) ** L > 60000:
            continue
        for A in product(range(2 * b - 1), repeat=L):
            if A[0] == 0 or A[-1] == b - 1:
                continue
            tested += 1
            cur = A
            seen: Dict[Tuple[int, ...], int] = {}
            path: List[Tuple[int, ...]] = []
            steps: List[str] = []
            es: List[int] = []
            ok = True
            for _ in range(40):
                if cur in seen:
                    idx = seen[cur]
                    cyc = tuple(path[idx:])
                    # canonicalize cycle
                    m = min(range(len(cyc)), key=lambda i: cyc[i])
                    ccyc = cyc[m:] + cyc[:m]
                    csteps = "".join(steps[idx:][m:] + steps[idx:][:m])
                    ces = es[idx:][m:] + es[idx:][:m]
                    if "G" in csteps and ccyc not in cycles:
                        cycles[ccyc] = (csteps, ces)
                    break
                seen[cur] = len(path)
                path.append(cur)
                nxt, st, ein = nxt_state(cur)
                if st == "BULK_BROKEN" or not nxt or len(nxt) > max_len + 3 or nxt[0] == 0:
                    ok = False
                    break
                steps.append(st)
                es.append(ein)
                cur = nxt
    print(
        f"  Base {b:2d} (tested={tested:6d}, max_L={max_len}): found {len(cycles):3d} alternating-(b-1)^k G-cycles!",
        flush=True,
    )
    for cyc, (sc, es) in list(cycles.items())[:5]:
        print(f"    sched={sc:8s} e_in={es} states={[list(x) for x in cyc]}", flush=True)
    return {
        "base": b,
        "tested": tested,
        "num_cycles": len(cycles),
        "samples": [{"sched": sc, "e_in": es, "states": [list(x) for x in cyc]} for cyc, (sc, es) in list(cycles.items())[:10]],
    }


def main() -> None:
    print("=== Multi-Base Alternating (b-1)^k Outer-Cycle Census (b = 2..17) ===", flush=True)
    res = []
    for b in range(2, 18):
        max_l = 4 if b <= 6 else (3 if b <= 11 else 2)
        res.append(search_base(b, max_len=max_l))
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "multibase_bm1_outer_cycles.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/multibase_bm1_outer_cycles.json.", flush=True)


if __name__ == "__main__":
    main()
