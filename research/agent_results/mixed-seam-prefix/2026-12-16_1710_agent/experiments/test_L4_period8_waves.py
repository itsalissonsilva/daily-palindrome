"""Inspect and test the newly found non-uniform-carry, zero-9 symmetric L=3,4 waves:
  - L=4, P=8:  [2, 10, 10, 2], [4, 2, 2, 4], [14, 16, 16, 14], [16, 8, 8, 16]
  - L=3, P=6:  [18, 0, 18]
  - L=3, P=9:  [0, 2, 0], [10, 2, 10]
  - L=4, P=24: [6, 14, 14, 6], [12, 4, 4, 12]

For each:
  1. Check full orbit (does it have 9s at intermediate steps? Does every step have resets?)
  2. Check finite-cut mod-9 cokernel obstruction (for P_pairs and multiples)!
  3. Check time-periodic strip rigidity (does it block ALL widths or admit a defect?)!
  4. If NO mod-9 obstruction AND NOT rigid, immediately test direct Z3 physical-edge
     existence (A + tile^k -> A + tile^(k+m)) for n = 2..16!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.exceptional_dynamics import codes, scan
from research.self_similar_interior import ring_pair
from strip_rigidity_all import test_strip_rigidity

EV = Path(__file__).resolve().parent.parent / "evidence"


def analyze_zero9_wave(tile):
    p = list(tile)
    L = len(tile)
    P_hist, Q_hist, K_hist = [], [], []
    seen = {}
    while tuple(p) not in seen:
        seen[tuple(p)] = len(P_hist)
        q, nxt = ring_pair(p)
        idx_p = next(i for i, x in enumerate(p) if x != 9)
        lo_p = scan(p[idx_p:] + p[:idx_p], 0)[-1]
        hi_p = scan(p[::-1][L - 1 - idx_p:] + p[::-1][:L - 1 - idx_p], 0)[-1]
        _, _, d = codes(p, lo_p, hi_p)
        idx_q = next(i for i, x in enumerate(q) if x != 9)
        lo_q = scan(q[idx_q:] + q[:idx_q], 0)[-1]
        hi_q = scan(q[::-1][L - 1 - idx_q:] + q[::-1][:L - 1 - idx_q], 0)[-1]
        f = scan(q, lo_q)
        h = scan(q[::-1], hi_q)[::-1]
        k = [a - b - 2 * c for a, b, c in zip(f, h[1:] + h[:1], d)]
        P_hist.append(p)
        Q_hist.append(q)
        K_hist.append(k)
        p = nxt
    assert seen[tuple(p)] == 0
    P = len(P_hist)
    any9_p = any(9 in row for row in P_hist)
    any9_q = any(9 in row for row in Q_hist)
    any_nonzero_K = any(any(x != 0 for x in row) for row in K_hist)
    # Check digit sum mod 9 drift!
    # In P pairs, width grows by +P (so each side adds +P/2 columns, total +P columns of tile!)
    # Check if P % L == 0 and what multiple m makes m*P divisible by L AND (T-4)S=RHS solvable!
    def apply_B(seq):
        n_s = len(seq)
        return [(5 * seq[(t + 1) % n_s] - seq[t]) % 9 for t in range(n_s)]
    pm = [P_hist[t][0] % 9 for t in range(P)]
    km = [K_hist[t][0] % 9 for t in range(P)]
    rhs = [(4 * a + 2 * b) % 9 for a, b in zip(apply_B(pm), km)]
    solvable_mults = []
    for mult in range(1, 10):
        per = P * mult
        # Also need per % 4 == 0 (physical outer triple period 4!) and per % L == 0?
        # Wait: in per pairs, each side adds per/2 columns (must be multiple of L for integer tile copies,
        # or per/2 = L/2 if symmetric!). Check per % L == 0 (adds per/L tiles -> per/2 per side!).
        sols = 0
        for s0 in range(9):
            sv = s0
            for t in range(per):
                sv = (4 * sv + rhs[t % P]) % 9
            if sv == s0:
                sols += 1
        if sols > 0 and per % 4 == 0 and (per % L == 0):
            solvable_mults.append((per, sols))
    print(f"\nWave {tile}: L={L}, pair_period={P}, any9_p={any9_p}, any9_q={any9_q}, nonzero_K={any_nonzero_K}")
    print(f"  Orbit[:min(6,P)]: {P_hist[:min(6, P)]}")
    print(f"  Valid return pair-periods (4|per, L|per, mod9 solvable): {solvable_mults[:5]}")
    return P, solvable_mults


def main():
    candidates = [
        [2, 10, 10, 2],
        [4, 2, 2, 4],
        [14, 16, 16, 14],
        [16, 8, 8, 16],
        [18, 0, 18],
        [0, 2, 0],
        [10, 2, 10],
        [6, 14, 14, 6],
        [12, 4, 4, 12],
    ]
    for tile in candidates:
        P, mults = analyze_zero9_wave(tile)
        if mults:
            per = mults[0][0]
            if per <= 16:
                test_strip_rigidity(f"L{len(tile)}_{tile[0]}_{tile[1]}", tile, per, 8, 4, timeout_ms=15000)


if __name__ == "__main__":
    main()
