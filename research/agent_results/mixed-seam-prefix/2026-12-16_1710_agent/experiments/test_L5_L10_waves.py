"""Test the newly discovered L=5 (period 5!) and L=10 anti-periodic (w=4 internal-9,
periods 10 and 20!) symmetric periodic waves for:
  1. Mod-9 finite-cut solvability (and whether ANY has a mod-9 obstruction!),
  2. Time-periodic strip rigidity (all-width UNSAT vs non-rigid!),
  3. Direct Z3 physical-edge witness search on non-rigid mod-9-solvable waves!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, scan
from research.self_similar_interior import ring_pair
from strip_rigidity_turbo import cyclic_backward_scan, test_turbo_strip
from hunt_zero9_waves import solve_physical_zero9_z3, verify_zero9_decimal_witness

EV = Path(__file__).resolve().parent.parent / "evidence"


def cyclic_forward_scan(row):
    hi = scan(row, 0)[-1]
    out = scan(row, hi)
    assert hi == out[-1]
    return out


def analyze_mod9_ring(name, tile):
    L = len(tile)
    p = list(tile)
    P_hist, K_hist = [], []
    seen = {}
    while tuple(p) not in seen:
        seen[tuple(p)] = len(P_hist)
        f_p = cyclic_forward_scan(p)
        b_p = cyclic_backward_scan(p)
        d = [r - l for l, r in zip(f_p, b_p)]
        q, nxt = ring_pair(p)
        f_q = cyclic_forward_scan(q)
        h_q = cyclic_backward_scan(q)
        k = [a - b - 2 * c for a, b, c in zip(f_q, h_q[1:] + h_q[:1], d)]
        P_hist.append(p)
        K_hist.append(k)
        p = nxt
    P = len(P_hist)
    def apply_B(seq):
        n_s = len(seq)
        return [(5 * seq[(t + 1) % n_s] - seq[t]) % 9 for t in range(n_s)]
    pm = [P_hist[t][0] % 9 for t in range(P)]
    km = [K_hist[t][0] % 9 for t in range(P)]
    rhs = [(4 * a + 2 * b) % 9 for a, b in zip(apply_B(pm), km)]
    valid = []
    for mult in range(1, 13):
        per = P * mult
        if per % 4 != 0 or per % L != 0:
            continue
        # For odd L, need per % (2*L) == 0 so each side adds an integer number of tiles!
        if L % 2 == 1 and per % (2 * L) != 0:
            continue
        sols = 0
        for s0 in range(9):
            sv = s0
            for t in range(per):
                sv = (4 * sv + rhs[t % P]) % 9
            if sv == s0:
                sols += 1
        if sols > 0:
            valid.append((per, sols))
    print(f"\n=== {name}: L={L}, pair_period={P}, valid_return_P={valid[:4]} ===", flush=True)
    print(f"  tile={tile}", flush=True)
    return P, valid


def main():
    waves = [
        ("L5_17_11", [17, 11, 10, 11, 17]),
        ("L5_1_7", [1, 7, 8, 7, 1]),
        ("L5_17_3", [17, 3, 14, 3, 17]),
        ("L5_1_15", [1, 15, 4, 15, 1]),
        ("L10_w4_A", [9, 3, 6, 6, 3, 9, 15, 12, 12, 15]),
        ("L10_w4_B", [9, 0, 13, 13, 0, 9, 18, 5, 5, 18]),
    ]
    out = []
    for name, tile in waves:
        P, valid = analyze_mod9_ring(name, tile)
        if not valid:
            out.append({"name": name, "P": P, "status": "mod9_obstructed_up_to_12P"})
            continue
        per = valid[0][0]
        # Test strip rigidity at per!
        rigid = False
        for fr in (6, 8):
            st, dt = test_turbo_strip(name, tile, per, fr, j_pin_mod=0, unit_t0=None, timeout_ms=20000)
            out.append({"name": name, "per": per, "free": fr, "strip_status": st, "sec": round(dt, 2)})
            if st == "unsat":
                print(f"  !!! ALL-WIDTH RIGIDITY PROOF FOR {name} AT P={per} (free={fr}) !!!", flush=True)
                rigid = True
                break
            if st == "unknown":
                break
        if not rigid and per <= 20:
            # Test direct physical edge n = 3..9!
            for n in range(3, 10):
                st, a0, rtile = solve_physical_zero9_z3(tile, per, n, tile_rot=0, timeout_ms=8000)
                print(f"  PHYS {name} P={per} n={n}: {st}", flush=True)
                out.append({"name": name, "per": per, "phys_n": n, "status": st})
                if st == "sat":
                    ok = verify_zero9_decimal_witness(a0, rtile, per)
                    print(f"  !!! VERIFIED DECIMAL LYCHREL WITNESS !!! {name} P={per} n={n} A={a0} ok={ok}", flush=True)
                    (EV / f"WITNESS_{name}_P{per}_n{n}.json").write_text(json.dumps({
                        "name": name, "tile": tile, "P_pairs": per, "prefix": a0, "verified": ok
                    }, indent=2))
                    return
                if st == "unknown":
                    break
    (EV / "L5_L10_waves_test.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
