"""Exact Finite-State Transducer for ALL-LENGTH Alternating-(b-1)^k Outer Cycles!

Instead of brute-forcing prefixes A of length L <= 4 (O((2b-1)^L)), a periodic outer cycle
with schedule w in {S, G}^T (e.g. 'SG', 'SSG', 'GGS', 'SSSG') on a (b-1)^k bulk is an
EXACT FINITE AUTOMATON reading column i = 0, 1, ..., L-1 from left to right!

For a T-step cycle A^{(0)} -> A^{(1)} -> ... -> A^{(T)} = A^{(0)} (modulo trailing (b-1)s):
  - At step t in {0..T-1}, let s_t in {'S', 'G'} be the step type, and g_t = 1 if s_t=='G' else 0.
  - Let the carry entering bulk on low side be c_lo_bulk[t] in {0, 1}, and high side carry from bulk
    be e_bulk[t] = 1 - c_lo_bulk[t] (so bulk (b-1)^k is preserved!).
  - At each column i = 0, 1, ..., we choose `a[0]` in {0..2b-2} (with a[0] >= 1 at i=0), and
    propagating through the T steps determines `a[1], ..., a[T-1]` AND checks `a[T] == a[0]`!
  - The state carried from column i to column i+1 is JUST:
      tuple of (c_lo[t], c_hi[t], prev_hi_digit[t] if g_t==1 else None) for t=0..T-1!
    For 'SG' (T=2, 1 growth): at most 2^4 * b = 160 states in Base 10!!
    For 'SSG' (T=3, 1 growth): at most 2^6 * b = 640 states in Base 10!!
    For 'SSSG' (T=4, 1 growth): at most 2^8 * b = 2,560 states in Base 10!!
    For 'GGS' (T=3, 2 growths): at most 2^6 * b^2 = 6,400 states in Base 10!!

  - Start state at i=0:
      c_lo[t] = 0 for all t
      c_hi[t] = g_t for all t  (because step t grows iff MSB carry out c_hi[t][0] == 1!)
      prev_hi_digit[t] = 1 if g_t == 1 else None  (since MSB output digit after G is 1!)
  - Accepting boundary at i = L (entering bulk (b-1)^k):
      We allow trailing (b-1)s of different steps to be absorbed/emitted seamlessly!
      Specifically, at i = L, EVERY future column i >= L has `a[t] == b - 1` for ALL t!
      So a state `st` at i = L is ACCEPTING iff reading the bulk symbol `a[0] = b - 1` keeps
      the bulk self-consistent: i.e. `c_lo[t] + c_hi[t] == 1` for all t, AND for every growth step t,
      `prev_hi_digit[t]` can connect to bulk — wait: even cleaner! Just check if reading
      `a[0] = b - 1` (so ALL a[t] = b - 1 at column L and beyond!) reaches a self-looping bulk state
      where EVERY step has `a[t] = b - 1` and `c_lo[t] + c_hi[t] = 1`!
      Wait: even BETTER! Because some steps have prefix length L + 1 while step 0 has length L,
      simply allow the path in the automaton to terminate at ANY state that equals a valid
      ALL-BULK steady state `bulk_st(e)` where for every t:
        - `c_lo[t] = 1 - e[t]`, `c_hi[t] = e[t]`
        - if `g_t == 1`: `prev_hi_digit[t] = (b - 1 + e[t]) % b` (which is `b - 1` if e[t]=0, `0` if e[t]=1)!
      Let's double check! If the prefix transitions into `bulk_st(e)` at column L_max, then for EVERY
      column i >= L_max, choosing `a[0] = b - 1` maps `bulk_st(e) -> bulk_st(e)` with `a[t] = b - 1` for ALL t!!
      YES!! THAT'S 100% EXACT FOR ARBITRARY PREFIX LENGTHS L_0, L_1, ..., L_{T-1}!!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


def solve_transducer_all_lengths(b: int, sched: str) -> dict:
    """Exact BFS over ALL prefix lengths L >= 1 for schedule `sched` in base `b` on alternating (b-1)^k bulk."""
    T = len(sched)
    gs = [1 if ch == "G" else 0 for ch in sched]

    # Start state at column 0:
    # For each t: (c_lo[t]=0, c_hi[t]=gs[t], prev_hi[t]=1 if gs[t]==1 else -1)
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    # Accepting bulk steady states: for any bit-vector e in {0,1}^T:
    # c_lo[t] = 1 - e[t], c_hi[t] = e[t], prev_hi[t] = ((b - 1 + e[t]) % b) if gs[t] == 1 else -1
    # Check: if at column i we are in bulk_st(e) and feed a[0] = b - 1:
    #   Step t: a[t] = b - 1, c_lo_in = 1 - e[t], c_hi_out = e[t].
    #   Choose c_hi_in = e[t]: then (b-1 + e[t]) // b == e[t] == c_hi_out (VALID!).
    #   lo_d = (b-1 + 1 - e[t]) % b = 0 if e[t]==0 else b-1; c_lo_out = 1 - e[t] (UNCHANGED!).
    #   hi_d = (b-1 + e[t]) % b = b-1 if e[t]==0 else 0 (UNCHANGED!).
    #   If S: a[t+1] = lo_d + hi_d = b - 1!
    #   If G: a[t+1] = lo_d + prev_hi[t] = lo_d + hi_d = b - 1!
    #   So bulk_st(e) self-loops forever on a = (b-1, ..., b-1)!
    accept_states: Set[Tuple[Tuple[int, int, int], ...]] = set()
    for mask in range(1 << T):
        st = tuple(
            (1 - ((mask >> t) & 1), (mask >> t) & 1, ((b - 1 + ((mask >> t) & 1)) % b) if gs[t] == 1 else -1)
            for t in range(T)
        )
        accept_states.add(st)

    # Transition from state `st` at column `i`:
    # Choose a_0 in {1..2b-2} if i==0 else {0..2b-2}
    # And for each t, choose next high-side carry `c_hi_next[t] in {0, 1}`!
    # Wait: propagating t = 0, 1, ..., T-1 sequentially:
    #   Given a_t and st[t] = (c_lo, c_hi_needed, prev_hi):
    #     lo_s = a_t + c_lo -> lo_d = lo_s % b, c_lo_next = lo_s // b
    #     For c_hi_in in (0, 1):
    #       hi_s = a_t + c_hi_in -> if hi_s // b == c_hi_needed:
    #         hi_d = hi_s % b
    #         a_{t+1} = (lo_d + prev_hi) if gs[t] == 1 else (lo_d + hi_d)
    #         next_st[t] = (c_lo_next, c_hi_in, hi_d if gs[t] == 1 else -1)
    #   At t = T-1: require a_T == a_0!!
    #   Also at column 0: require a_t >= 1 for ALL t (no leading zero pair-sum at any step!).

    def transitions(st: Tuple[Tuple[int, int, int], ...], is_col0: bool) -> List[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...]]]:
        out = []
        a0_start = 1 if is_col0 else 0
        for a0 in range(a0_start, 2 * b - 1):
            # DFS over t = 0..T-1
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                if is_col0 and at == 0:
                    continue
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % b
                c_lo_nxt = lo_s // b
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // b != c_hi_need:
                        continue
                    hi_d = hi_s % b
                    anxt = (lo_d + prev_hi) if gs[t] == 1 else (lo_d + hi_d)
                    if anxt > 2 * b - 2:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if gs[t] == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    # BFS from (init_st, col=0) to find shortest accepting path (and count all reachable states!)
    # Note: col 0 is special (a_t >= 1), so step col 0 first, then BFS on state space!
    parent: Dict[Tuple[Tuple[int, int, int], ...], Tuple[Optional[Tuple[Tuple[int, int, int], ...]], Tuple[int, ...]]] = {}
    q = deque()
    found_witness = None

    for a_vec, nst in transitions(init_st, is_col0=True):
        if nst in accept_states:
            found_witness = [a_vec]
            break
        if nst not in parent:
            parent[nst] = (None, a_vec)
            q.append(nst)

    while q and found_witness is None:
        st = q.popleft()
        for a_vec, nst in transitions(st, is_col0=False):
            if nst in accept_states:
                # Reconstruct path
                path = [a_vec]
                cur = st
                while cur is not None:
                    prev, av = parent[cur]
                    path.append(av)
                    cur = prev
                path.reverse()
                found_witness = path
                break
            if nst not in parent:
                parent[nst] = (st, a_vec)
                q.append(nst)

    # Also finish BFS to count total reachable states if no witness found (exact proof of non-existence!)
    if found_witness is None:
        reachable = len(parent)
    else:
        reachable = len(parent)

    witness_rows = None
    if found_witness is not None:
        witness_rows = [[col[t] for col in found_witness] for t in range(T)]
        # Strip trailing b-1 if ALL steps have b-1? Keep exact columns!
    return {
        "base": b,
        "sched": sched,
        "exists": found_witness is not None,
        "min_len": len(found_witness) if found_witness else None,
        "reachable_states": reachable,
        "witness_rows": witness_rows,
    }


def main() -> None:
    print("=== Exact All-Length Transducer Proof/Search for Alternating (b-1)^k Outer Cycles ===", flush=True)
    # 1. Sanity check on Base 2, 4, 6, 8!
    print("\n--- Sanity check on Bases 2, 4, 6, 8 ---", flush=True)
    sanity = []
    for b, sc in [(2, "SG"), (4, "SSG"), (6, "SG"), (6, "SGSG"), (8, "SG"), (8, "SSSG")]:
        r = solve_transducer_all_lengths(b, sc)
        sanity.append(r)
        print(f"  b={b:2d} sched={sc:6s}: exists={str(r['exists']):5s} min_L={str(r['min_len']):4s} states={r['reachable_states']:5d} witness={r['witness_rows']}", flush=True)

    # 2. EXHAUSTIVE ALL-LENGTH PROOF/SEARCH IN BASE 10!
    print("\n--- BASE 10: ALL-LENGTH EXACT TRANSDUCER SEARCH (L = 1 to INFINITY!) ---", flush=True)
    # Test ALL valid short cyclic schedules up to length 5 (no SSSS, no GGGG, >=1 G, >=1 S)
    # Wait: with 1 growth: SG, SSG, SSSG!
    # With 2 growths: GGS, GGSG, GGSS, GSGS, GGSSS, GSGSS!
    # With 3 growths: GGGS, GGGSS, GGSGS, GGGSSS (state space 2^T * 10^g <= 64*1000 = 64000, fast!)
    b10_scheds = [
        "SG", "SSG", "SSSG",
        "GGS", "GGSS", "GSGS", "GGSSS", "GSGSS", "GGSSSS", "GSGSSS", "GSSGSS",
        "GGGS", "GGGSS", "GGSGS",
    ]
    b10_res = []
    for sc in b10_scheds:
        r = solve_transducer_all_lengths(10, sc)
        b10_res.append(r)
        print(
            f"  b=10 sched={sc:7s}: exists={str(r['exists']):5s} min_L={str(r['min_len']):4s} "
            f"reachable={r['reachable_states']:6d} witness={r['witness_rows']}",
            flush=True,
        )

    # 3. Also check Base 11 and Base 17 for SG, SSG, SSSG, GGS, GGSS, GSGS!
    print("\n--- BASE 11 & BASE 17: ALL-LENGTH EXACT TRANSDUCER SEARCH ---", flush=True)
    b11_17_res = []
    for b in (11, 17):
        for sc in ("SG", "SSG", "SSSG", "GGS", "GGSS", "GSGS"):
            r = solve_transducer_all_lengths(b, sc)
            b11_17_res.append(r)
            if r["exists"]:
                print(
                    f"  b={b:2d} sched={sc:7s}: EXISTS!! min_L={r['min_len']} witness={r['witness_rows']}",
                    flush=True,
                )
            else:
                print(f"  b={b:2d} sched={sc:7s}: NONE (exact over ALL L >= 1, states={r['reachable_states']})", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "exact_transducer_bm1_lychrel.json").write_text(
        json.dumps({"sanity": sanity, "base10": b10_res, "base11_17": b11_17_res}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/exact_transducer_bm1_lychrel.json.", flush=True)


if __name__ == "__main__":
    main()
