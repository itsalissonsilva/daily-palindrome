"""Compute exact integer Perron-Frobenius weight vectors for ALL states (no reachability
filtering needed, or reachability-clean!) of the GrowthCode + k-Stay NFAs:
  - SG   (k=1, 48 states):  1000 * sum w(v) <= 6461 * w(u)   (or <= 6691 * w(u)!)
  - SSG  (k=2, 192 states): 1000 * sum w(v) <= 6529 * w(u)   (or <= 6691 * w(u)!)
  - SSSG (k=3, 768 states): 1000 * sum w(v) <= 6516 * w(u)   (or <= 6691 * w(u)!)
Wait: using a 2% slack margin (e.g. 6691/1000 for ALL of SG, SSG, SSSG!) makes the integer
weights TINY (~10-500 instead of 10^6!) AND fast to verify by `decide`!
Let's check BOTH tight bounds AND tiny-weight `6691/1000` bounds!
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np


def swap_edge(x: int) -> int:
    if x == 0:
        return 11
    if x == 11:
        return 0
    return x


def build_nfa_matrix(k_stays: int, max_q: int = 9):
    num_stays = 4 ** k_stays
    N = 12 * num_stays
    # For each u in 0..N-1, enumerate exact transitions via (c_next in 0..11, e_mask in 0..2^k-1)
    edges: list[list[tuple[int, int]]] = [[] for _ in range(N)]
    M = np.zeros((N, N), dtype=np.int64)
    for c in range(12):
        for st_code in range(num_stays):
            u = c * num_stays + st_code
            # Decode stay states: layer 0 is lowest 2 bits, etc.
            # st_layer = 2*a + b
            a_list = []
            b_list = []
            tmp = st_code
            for _ in range(k_stays):
                ab = tmp % 4
                a_list.append(ab // 2)
                b_list.append(ab % 2)
                tmp //= 4
            seen_v = set()
            for c_next in range(12):
                s0 = c + swap_edge(c_next)
                if s0 < 2 or s0 > 20:
                    continue
                p0 = s0 - 2
                for emask in range(1 << k_stays):
                    p = p0
                    nxt_code = 0
                    ok = True
                    mult = 1
                    for layer in range(k_stays):
                        a = a_list[layer]
                        b = b_list[layer]
                        e = (emask >> layer) & 1
                        if (p + e) // 10 != b:
                            ok = False
                            break
                        lo = (p + a) % 10
                        f = (p + a) // 10
                        hi = (p + e) % 10
                        p = lo + hi
                        nxt_code += (2 * f + e) * mult
                        mult *= 4
                    if ok and p <= max_q:
                        v = c_next * num_stays + nxt_code
                        assert v not in seen_v, "Duplicate v!"
                        seen_v.add(v)
                        edges[u].append((p, v))
                        M[u, v] += 1
    return N, edges, M


def find_small_perron(M: np.ndarray, num: int, den: int, scale: int = 500) -> list[int]:
    """Find positive integer vector w (with w[u] >= 1 for ALL u) satisfying den * (M @ w)[u] <= num * w[u]
    using the exact Neumann resolvent v = (alpha*I - M)^{-1} * 1 (strictly positive with M*v = alpha*v - 1 < alpha*v!)."""
    N = M.shape[0]
    v2 = np.ones(N, dtype=np.float64)
    for _ in range(300):
        nv2 = M @ v2
        nrm = np.linalg.norm(nv2)
        if nrm == 0:
            break
        v2 = nv2 / nrm
    lam_full = float(np.linalg.norm(M @ v2))

    alpha = num / den
    v = np.linalg.solve(alpha * np.eye(N) - M.astype(np.float64), np.ones(N, dtype=np.float64))
    assert np.all(v > 0), f"Resolvent not positive for alpha={alpha}, lam={lam_full}"
    v = v / np.min(v)

    # Try small scales first for compact Lean integers!
    for sc in (10, 25, 50, 100, 500, 2000, 10000):
        w = [max(1, int(round(x * sc))) for x in v]
        for it in range(50):
            ok = True
            for u in range(N):
                nz = np.nonzero(M[u])[0]
                lhs = den * sum(int(M[u, j]) * w[j] for j in nz)
                if lhs > num * w[u]:
                    w[u] = (lhs + num - 1) // num
                    ok = False
            if ok:
                for u in range(N):
                    nz = np.nonzero(M[u])[0]
                    assert den * sum(int(M[u, j]) * w[j] for j in nz) <= num * w[u]
                    assert w[u] >= 1
                return w, lam_full, it
    raise RuntimeError(f"Relaxation did not converge for num={num}, den={den}, lam_full={lam_full}")


def main() -> None:
    out = {}
    for k, name, tight_num in [(1, "SG", 6470), (2, "SSG", 6535), (3, "SSSG", 6525)]:
        N, edges, M = build_nfa_matrix(k, max_q=9)
        w_tight, lam_full, it_t = find_small_perron(M, tight_num, 1000, scale=200)
        w_6691, _, it_u = find_small_perron(M, 6691, 1000, scale=100)
        init_u = 1 * (4 ** k)
        print(
            f"{name:5s} (N={N:3d}): full lam={lam_full:.6f} | "
            f"tight {tight_num}/1000: w[init]={w_tight[init_u]}, max={max(w_tight)} (it={it_t}) | "
            f"unif 6691/1000: w[init]={w_6691[init_u]}, max={max(w_6691)} (it={it_u})"
        )
        out[name] = {
            "k": k,
            "N": N,
            "init_u": init_u,
            "lam_full": round(lam_full, 6),
            "tight_num": tight_num,
            "w_tight": w_tight,
            "w_6691": w_6691,
        }
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "depth4_nfa_perron_weights.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved evidence/depth4_nfa_perron_weights.json.")


if __name__ == "__main__":
    main()
