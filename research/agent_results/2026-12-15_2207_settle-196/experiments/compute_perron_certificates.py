"""Compute exact integer Perron-Frobenius weight vectors for Lean 4 `FZeroDensity.lean`:
1. Growth (G) on F = {0..9}^*: 10-state deterministic automaton z in 0..9, z' = q - z (for q in z..9).
   Verify: 1000 * sum_{q=z}^9 wG[q-z] <= 6691 * wG[z] for all z in 0..9!
2. Stay (S) on F = {0..9}^*: 15-state subset-DFA over 4-bit masks mask in 1..15 of NFA states (a, b) in {0,1}^2:
   bit 0 = (0,0), bit 1 = (0,1), bit 2 = (1,0), bit 3 = (1,1).
   Transition (a,b) --q--> (f,e) iff exists p in 0..18 with (p+a)%10 + (p+e)%10 == q, (p+a)//10 == f, (p+e)//10 == b!
   Verify: 10000 * sum_{q=0}^9 wS[sStep(mask, q)] <= 99373 * wS[mask] for all mask in 1..15!
3. Stay (S) on F_{<=8} = {0..8}^*: same 15-mask table restricted to q in 0..8 (only 4 masks reachable from 1: {1, 8, ...})!
   Verify: 10000 * sum_{q=0}^8 wS8[sStep(mask, q)] <= 87512 * wS8[mask]!
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np


def build_stay_nfa() -> list[list[int]]:
    """nfa_mask[st][q] = 4-bit mask of next NFA states (f, e) from st=(a,b) reading q in 0..9."""
    # st = 2*a + b, nxt = 2*f + e
    tbl = [[0] * 10 for _ in range(4)]
    for a in (0, 1):
        for b in (0, 1):
            st = 2 * a + b
            for p in range(19):
                lo = (p + a) % 10
                f = (p + a) // 10
                for e in (0, 1):
                    if (p + e) // 10 == b:
                        hi = (p + e) % 10
                        q = lo + hi
                        if q <= 9:
                            nxt = 2 * f + e
                            tbl[st][q] |= (1 << nxt)
    return tbl


def build_stay_dfa(nfa_tbl: list[list[int]]) -> list[list[int]]:
    """sStep[mask][q] for mask in 0..15, q in 0..9."""
    dfa = [[0] * 10 for _ in range(16)]
    for mask in range(16):
        for q in range(10):
            out = 0
            for st in range(4):
                if (mask >> st) & 1:
                    out |= nfa_tbl[st][q]
            dfa[mask][q] = out
    return dfa


def integer_perron(M: np.ndarray, scale_num: int, scale_den: int, mult: int = 100000) -> list[int]:
    """Compute positive integer eigenvector v satisfying scale_den * (M @ v)_i <= scale_num * v_i for all i."""
    vals, vecs = np.linalg.eig(M)
    idx = int(np.argmax(vals.real))
    lam = float(vals[idx].real)
    v = np.abs(vecs[:, idx].real)
    v = v / np.min(v[v > 1e-12])
    # Scale and round up slightly, then verify strict inequality
    for factor in (1000, 10000, 100000, 1000000):
        vi = [int(round(x * factor)) for x in v]
        vi = [max(1, x) for x in vi]
        # Iterative relaxation if rounding violated any row
        for _ in range(50):
            ok = True
            for i in range(len(vi)):
                lhs = scale_den * sum(int(M[i, j]) * vi[j] for j in range(len(vi)))
                rhs = scale_num * vi[i]
                if lhs > rhs:
                    vi[i] = (lhs + scale_num - 1) // scale_num
                    ok = False
            if ok:
                return vi
    raise RuntimeError(f"Could not find integer Perron vector for lam={lam} with {scale_num}/{scale_den}")


def main() -> None:
    # 1. Growth (G) 10x10 matrix
    MG = np.zeros((10, 10), dtype=np.int64)
    for z in range(10):
        for q in range(z, 10):
            MG[z, q - z] += 1
    eigG = float(np.max(np.linalg.eigvals(MG).real))
    wG = integer_perron(MG, 6691, 1000)
    assert all(1000 * sum(wG[q - z] for q in range(z, 10)) <= 6691 * wG[z] for z in range(10))
    print(f"G (10 states): exact lam = {eigG:.8f} <= 6691/1000 | wG = {wG}")

    # 2. Stay (S) 15x15 subset-DFA on q in 0..9
    nfa_tbl = build_stay_nfa()
    print("\nStay 4-state NFA masks (st=2a+b, q=0..9):")
    for st in range(4):
        print(f"  st={st} (a={st//2},b={st%2}): {nfa_tbl[st]}")
    dfa = build_stay_dfa(nfa_tbl)

    MS = np.zeros((15, 15), dtype=np.int64)
    for m in range(1, 16):
        for q in range(10):
            nm = dfa[m][q]
            if nm > 0:
                MS[m - 1, nm - 1] += 1
    eigS = float(np.max(np.linalg.eigvals(MS).real))
    wS_raw = integer_perron(MS, 99373, 10000)
    wS = [0] + wS_raw
    assert all(10000 * sum(wS[dfa[m][q]] for q in range(10)) <= 99373 * wS[m] for m in range(1, 16))
    print(f"\nS on F (15 states): exact lam = {eigS:.8f} <= 99373/10000 | wS = {wS}")
    print(f"  wS[1] = {wS[1]}, max(wS) = {max(wS)}")

    # 3. Stay (S) on F_{<=8} (q in 0..8) over ALL 15 masks (or reachable from mask=1)!
    reach8 = {1}
    changed = True
    while changed:
        changed = False
        for m in list(reach8):
            for q in range(9):
                nm = dfa[m][q]
                if nm > 0 and nm not in reach8:
                    reach8.add(nm)
                    changed = True
    reach8_list = sorted(reach8)
    print(f"\nS on F_<=8 reachable masks from 1: {reach8_list}")
    MS8 = np.zeros((15, 15), dtype=np.int64)
    for m in range(1, 16):
        for q in range(9):
            nm = dfa[m][q]
            if nm > 0:
                MS8[m - 1, nm - 1] += 1
    eigS8 = float(np.max(np.linalg.eigvals(MS8).real))
    wS8_raw = integer_perron(MS8, 87512, 10000)
    wS8 = [0] + wS8_raw
    assert all(10000 * sum(wS8[dfa[m][q]] for q in range(9)) <= 87512 * wS8[m] for m in range(1, 16))
    print(f"S on F_<=8 (all 15 masks): exact lam = {eigS8:.8f} <= 87512/10000 | wS8 = {wS8}")

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "perron_certificates_F.json").write_text(
        json.dumps({
            "G": {"exact_lam": eigG, "bound_num": 6691, "bound_den": 1000, "weights": wG},
            "S_F": {"exact_lam": eigS, "bound_num": 99373, "bound_den": 10000, "weights": wS, "nfa_tbl": nfa_tbl, "dfa_tbl": dfa},
            "S_F8": {"exact_lam": eigS8, "bound_num": 87512, "bound_den": 10000, "weights": wS8, "reach8": reach8_list},
        }, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/perron_certificates_F.json.")


if __name__ == "__main__":
    main()
