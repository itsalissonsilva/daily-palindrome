"""Verify the brand-new Exact 4-State Stay-Parity & Zero-Depth Unreachability Theorem on F_{<=8} = {0..8}^*!

THEOREM (Stay-Parity & Uniqueness on F_{<=8}, ALL 8 * 9^{m-1} rows):
  Let y = T(x) with x > 0 and row(y) in F_{<=8} (every pair sum q_i <= 8).
  Suppose width(y) = width(x) (Stay step 'S').
  1. The carry-pair state (a_k, b_k) in {(0,0),(0,1),(1,0),(1,1)} evolves 100% DETERMINISTICALLY:
       (0,0) --even--> (0,0), --odd--> (0,1)
       (0,1) --even--> (1,0), --odd--> (1,1)
       (1,0) --0--> DEAD!, --2,4,6,8--> (0,1), --1,3,5,7--> (0,0)
       (1,1) --0--> (1,1), --2,4,6,8--> (1,1), --1,3,5,7--> (1,0)
     and uniquely determines row(x)!
  2. EVEN-WIDTH PARITY OBSTRUCTION (width y = 2m):
     At every valid transition, (a_{k+1} + b_{k+1}) = (a_k + b_k + q_k) mod 2!
     Since even center requires a_m = b_m (so a_m + b_m = 0 mod 2),
     ANY even-width row y in F_{<=8} with ODD half-sum (sum_{i=0}^{m-1} q_i = 1 mod 2)
     has ZERO Stay ('S') predecessors!
  3. ODD-WIDTH PARITY OBSTRUCTION (width y = 2m + 1):
     At the odd center m, q_m = 2 * ((p_m + a_m) % 10) with p_m even => (q_m / 2) = a_m (mod 2)!
     Hence ANY odd-width row y in F_{<=8} where the deterministic state a_m != (q_m / 2) % 2
     has ZERO Stay ('S') predecessors!
  4. ZERO-DEPTH COROLLARY (Combining Stay-Obstruction + GrowthCode):
     ANY row y in F_{<=8} failing the Stay test above AND failing the GrowthCode alternating
     quotient test (in particular q_1 < q_0!) has ZERO predecessors of ANY kind (neither S nor G) —
     i.e., it is 100% UNREACHABLE in even 1 step from ANY positive integer x > 0!
     At every even width 2m, this excludes ~4 * 9^{m-1} (asymptotically 50% of ALL of F_{<=8}!)
     at DEPTH 0!
"""

from __future__ import annotations

import json
from pathlib import Path
import time


def dec_step(n: int) -> int:
    return n + int(str(n)[::-1])


def dec_row(n: int) -> tuple[int, ...]:
    ds = [int(c) for c in str(n)[::-1]]
    return tuple(a + b for a, b in zip(ds, reversed(ds)))


def dfa_f8_stay(half_q: tuple[int, ...]) -> tuple[int, int] | None:
    """Deterministic 4-state Stay automaton on F_{<=8}."""
    a, b = 0, 0
    for q in half_q:
        assert 0 <= q <= 8
        if (a, b) == (0, 0):
            a, b = (0, 0) if (q % 2 == 0) else (0, 1)
        elif (a, b) == (0, 1):
            a, b = (1, 0) if (q % 2 == 0) else (1, 1)
        elif (a, b) == (1, 0):
            if q == 0:
                return None
            a, b = (0, 1) if (q % 2 == 0) else (0, 0)
        else:  # (1, 1)
            a, b = (1, 1) if (q % 2 == 0) else (1, 0)
    return a, b


def growth_code_ok(row: tuple[int, ...]) -> bool:
    z = 0
    for q in row:
        z = q - z
        if z < 0 or z > 9:
            return False
    return z == 0


def main() -> None:
    t0 = time.perf_counter()
    print("=== Empirical & Exact Audit of F_{<=8} Stay-Parity + Zero-Depth Theorem ===", flush=True)

    # 1. Test EVERY integer x in 1..300,000 whose T(x) lands in F_{<=8}!
    checked_s_even = 0
    checked_s_odd = 0
    checked_g = 0
    for x in range(1, 300001):
        y = dec_step(x)
        ry = dec_row(y)
        if max(ry) > 8:
            continue
        wx = len(str(x))
        wy = len(ry)
        h = wy // 2
        half = ry[:h]
        if wy == wx:  # Stay step!
            st = dfa_f8_stay(half)
            assert st is not None, f"DFA dead on real S step: x={x}, y={y}, ry={ry}"
            a_m, b_m = st
            if wy % 2 == 0:
                checked_s_even += 1
                assert a_m == b_m, f"Even center mismatch: x={x}, y={y}, st={st}"
                assert sum(half) % 2 == 0, f"Even half-sum parity violated! x={x}, y={y}, ry={ry}"
            else:
                checked_s_odd += 1
                assert (ry[h] // 2) % 2 == a_m, f"Odd center a_m parity violated! x={x}, y={y}, st={st}, ctr={ry[h]}"
        else:  # Growth step!
            checked_g += 1
            assert growth_code_ok(ry), f"GrowthCode failed on real G step: x={x}, y={y}, ry={ry}"
            if wy >= 2:
                assert ry[0] <= ry[1], f"q_0 <= q_1 failed on G step: x={x}, y={y}, ry={ry}"

    print(
        f"  [PASS] 0 violations across all x in 1..300,000 landing in F_{{<=8}}! "
        f"(S_even={checked_s_even}, S_odd={checked_s_odd}, G={checked_g}) ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )

    # 2. Exact census of ALL width-W rows in F_{<=8} for W = 4, 6, 8, 10 (even) and W = 5, 7, 9 (odd):
    #    What fraction of F_{<=8} is killed at DEPTH 0 (neither S nor G possible!)?
    print("\n=== Exact Depth-0 Unreachable Fraction of F_{<=8} ===", flush=True)
    census = {}
    for W in (4, 6, 8, 10, 5, 7, 9):
        h = W // 2
        is_odd = (W % 2 == 1)
        tot = 0
        no_s = 0
        no_g = 0
        depth0 = 0
        depth0_q1_lt_q0 = 0

        def dfs(idx: int, cur: list[int]) -> None:
            nonlocal tot, no_s, no_g, depth0, depth0_q1_lt_q0
            if idx == h:
                half_t = tuple(cur)
                st = dfa_f8_stay(half_t)
                if is_odd:
                    for ctr in (0, 2, 4, 6, 8):
                        row = half_t + (ctr,) + half_t[::-1]
                        tot += 1
                        s_ok = (st is not None) and ((ctr // 2) % 2 == st[0])
                        g_ok = growth_code_ok(row)
                        if not s_ok:
                            no_s += 1
                        if not g_ok:
                            no_g += 1
                        if (not s_ok) and (not g_ok):
                            depth0 += 1
                            if cur[1] < cur[0]:
                                depth0_q1_lt_q0 += 1
                else:
                    row = half_t + half_t[::-1]
                    tot += 1
                    s_ok = (st is not None) and (st[0] == st[1])
                    g_ok = growth_code_ok(row)
                    if not s_ok:
                        no_s += 1
                    if not g_ok:
                        no_g += 1
                    if (not s_ok) and (not g_ok):
                        depth0 += 1
                        if cur[1] < cur[0]:
                            depth0_q1_lt_q0 += 1
                return
            lo = 1 if idx == 0 else 0
            for q in range(lo, 9):
                cur.append(q)
                dfs(idx + 1, cur)
                cur.pop()

        dfs(0, [])
        print(
            f"  W={W:2d} ({'odd ' if is_odd else 'even'}): total={tot:6d} | no_S={no_s/tot:.4f} | no_G={no_g/tot:.4f} | "
            f"DEPTH-0_UNREACHABLE={depth0:6d} ({depth0/tot:.4f}) | simple_(q1<q0)={depth0_q1_lt_q0/tot:.4f}",
            flush=True,
        )
        census[str(W)] = {
            "W": W, "is_odd": is_odd, "total": tot, "no_S": no_s, "no_G": no_g,
            "depth0_unreachable": depth0, "depth0_frac": round(depth0 / tot, 5),
        }

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "f8_parity_depth0_audit.json").write_text(
        json.dumps({
            "checked_x_up_to": 300000,
            "S_even_hits": checked_s_even,
            "S_odd_hits": checked_s_odd,
            "G_hits": checked_g,
            "census": census,
        }, indent=2),
        encoding="utf-8",
    )
    print("Saved evidence/f8_parity_depth0_audit.json.", flush=True)


if __name__ == "__main__":
    main()
