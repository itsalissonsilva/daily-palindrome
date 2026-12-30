"""Hunt for a decimal Lychrel witness using the brand-new ASYMMETRIC periodic waves
discovered by classify_all_rings_L1_5.cjs (especially L=4, P=2: W = [1, 11, 17, 7]!!).
For an asymmetric wave W of length L and period P_ret (divisible by 4 and by L):
  A decimal Lychrel witness P = A + W^k + M + (W^rev)^k + A^rev requires TWO decoupled checks:
    1. LEFT physical prefix A (A[0] = 17, f_in = 0, F_in = 0, q[0] = 8) entering W^inf
       with period P_ret (tested for BOTH W and W^rev!).
    2. RIGHT/CENTER symmetric core M bridging W^inf (left) to (W^rev)^inf (right)
       with period P_ret! (In fact, for W -> M -> W^rev, the symmetric reflection means
       ONLY the left half of M needs to be solved with symmetry at the center!)
  FIRST: check mod-9 finite-cut solvability & strip rigidity (both W and W^rev!) for ALL
  short asymmetric waves (P <= 12) from evidence/all_rings_L1_5.json!
  THEN: for EVERY non-rigid wave, test BOTH left prefix A (n=1..16) AND symmetric center M!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.alternating_center import column_step
from strip_rigidity_turbo import ring_history_and_right_carries, test_turbo_strip
from hunt_zero9_waves import solve_physical_zero9_z3

EV = Path(__file__).resolve().parent.parent / "evidence"


def solve_symmetric_center_z3(tile, P_pairs, center_len, tile_rot=0, timeout_ms=10000):
    """Test if a symmetric center M of length `center_len` bridges `tile^inf` (left)
    to `(tile^rev)^inf` (right) with return period `P_pairs`!
    Full row at pair t: ... + tile_t + M_t + (tile_t)^rev + ...
    Wait: in fixed exterior coordinates, after 1 growth-stay pair, the half-width grows by +1!
    So M_t has length `center_len + 2 * t`? NO! If `tile` sits in FIXED coordinates from the
    left edge, after `P_pairs` pairs the wave `tile` has NOT shifted in fixed coordinates,
    while the mirror midpoint moved RIGHT by `+P_pairs` columns (adding `P_pairs` entries to
    each half = `P_pairs / L` copies of `tile`!).
    Wait: that means relative to the CENTER, the boundary of `tile` moves OUTWARD by +1 per pair!
    So we model a fixed window around the center of half-width `H = ceil(center_len/2) + P_pairs`
    Wait: simpler! At t=0, half-row is `tile_tail(K) + M_half` where `K = P_pairs + 4`.
    After P_pairs steps, we want `half_row(P_pairs)` to end with `tile_tail(K + P_pairs)`?
    Wait: let's just simulate the FULL symmetric word `tile_rot_rep * R + M + rev(tile_rot_rep * R)`!
    Actually, because M is symmetric, let's check BOTH strip rigidity on W and W^rev first!
    """
    pass


def test_asymmetric_wave(name, tile, P_base):
    L = len(tile)
    from math import gcd
    def lcm(a, b): return a * b // gcd(a, b)
    # Return period P_ret: must be multiple of P_base, multiple of 4 (actually even P_base if A returns, wait: 1 pair = 2 additions, GS is 1 pair! Does P_ret need to be multiple of 4? NO! A[0]=17 returns after ANY integer number of pairs P_ret, we only need P_ret % P_base == 0 AND P_ret % L == 0 so P_ret/L copies of W are inserted!!)
    # WAIT A SECOND!! CHECK THAT!!
    # After 1 pair (G then S), length of each half grows by +1 (17 -> 8 -> 17)!
    # So after P_ret pairs, each half grew by +P_ret entries!
    # For `A + W^k` to return to `A + W^{k + c}`, we ONLY need `P_ret % P_base == 0` AND `P_ret % L == 0`!!
    P_ret = lcm(P_base, L)
    print(f"\n=== {name}: L={L}, P_base={P_base}, P_ret={P_ret}, tile={tile} (sum={sum(tile)}, mod9={sum(tile)%9}) ===", flush=True)
    res = {"name": name, "L": L, "P_base": P_base, "P_ret": P_ret, "tile": tile, "orientations": {}}

    for orient_name, w in [("fwd", tile), ("rev", tile[::-1])]:
        # Test strip rigidity on j_pin = 0 (at free = 6, 8)
        st6, dt6 = test_turbo_strip(f"{name}_{orient_name}", w, P_ret, 6, j_pin_mod=0, unit_t0=None, timeout_ms=10000)
        st8 = None
        if st6 == "sat":
            st8, dt8 = test_turbo_strip(f"{name}_{orient_name}", w, P_ret, 8, j_pin_mod=0, unit_t0=None, timeout_ms=15000)
        ores = {"free6": st6, "free8": st8, "phys": []}
        # If non-rigid (or even check small n!), test direct physical left prefix A -> w^inf!
        if st6 != "unsat" and st8 != "unsat" and P_ret <= 12:
            for n in range(1, 13):
                any_sat = False
                all_unsat = True
                for rot in range(L):
                    st, a0, rtile = solve_physical_zero9_z3(w, P_ret, n, tile_rot=rot, timeout_ms=6000)
                    if st == "sat":
                        print(f"  !!! LEFT PREFIX HIT !!! {name}_{orient_name} P={P_ret} n={n} rot={rot} A={a0}", flush=True)
                        any_sat = True
                        all_unsat = False
                        ores["phys"].append({"n": n, "rot": rot, "status": "sat", "A": a0})
                        break
                    elif st != "unsat":
                        all_unsat = False
                if any_sat:
                    break
                ores["phys"].append({"n": n, "all_unsat": all_unsat})
                if not all_unsat:
                    print(f"  PHYS {name}_{orient_name} P={P_ret} n={n}: unknown (stopping)", flush=True)
                    break
            else:
                print(f"  PHYS {name}_{orient_name} P={P_ret} n=1..12: ALL UNSAT across all {L} rots!", flush=True)
        res["orientations"][orient_name] = ores
    return res


def main():
    data = json.loads((EV / "all_rings_L1_5.json").read_text())
    targets = []
    # Pick ALL asymmetric waves with P_ret <= 18, plus check L=4 P=2 [1,11,17,7] at P=4 AND P=8!
    targets.append(("L4_asym_P4", [1, 11, 17, 7], 2))
    targets.append(("L4_asym_P8", [1, 11, 17, 7], 8))
    for L_str in ("3", "4", "5"):
        for c in data[L_str]:
            if c["has_sym"]:
                continue
            L = c["L"]
            P = c["period"]
            from math import gcd
            P_ret = P * L // gcd(P, L)
            if P_ret <= 12 and not (L == 4 and P == 2):
                targets.append((f"L{L}_asym_P{P}_{c['rep'][0]}_{c['rep'][1]}", c["rep"], P))

    results = []
    for name, tile, P_base in targets:
        results.append(test_asymmetric_wave(name, tile, P_base))
    (EV / "asymmetric_L3_5_hunt.json").write_text(json.dumps(results, indent=2))
    print("\nDONE! Saved evidence/asymmetric_L3_5_hunt.json", flush=True)


if __name__ == "__main__":
    main()
