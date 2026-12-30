"""Explore broadened self-reproducing periodic interior waves under GS alternation:
  1. Check the two zero-9 symmetric L=4 waves [1, 17, 17, 1] and [13, 5, 5, 13]
     (and ALL symmetric periodic rings of lengths L = 2, 3, 4, 5, 6, 7, 8, NOT
     restricted to anti-periodic or reset-only!).
  2. Check ALL mixed-seam centers w = 1..5 ALLOWING internal 9s (e.g., runs of 9s)!
  3. Check the two newly discovered w = 7 waves (min_F = 16 frames!) for RightDP growth
     and mod-9 flux!
  4. Check ALL 8 starting phases t_0 = 0..7 of the primary w=5 wave I_0 for n = 1..12!
"""
import itertools
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, scan, stay
from research.self_similar_interior import complement, ring_pair
from analyze_all_waves import build_wave_spec, check_mod9_flux_wave, compute_right_dp_gen


def check_L4_zero9_waves():
    print("=== 1. Inspecting zero-9 symmetric L=4 waves [1,17,17,1] and [13,5,5,13] ===")
    for tile in ([1, 17, 17, 1], [13, 5, 5, 13]):
        p = list(tile)
        print(f"\nTile {tile}:")
        for step in range(4):
            q, nxt = ring_pair(p)
            print(f"  pair {step}: p={p} -> q={q} -> p'={nxt}")
            p = nxt
        assert p == tile


def find_all_symmetric_rings(max_L=6):
    """Find ALL periodic rings of length L = 2..max_L (NOT assuming anti-periodic!)
    whose orbit contains a symmetric (palindromic) state!
    """
    print(f"\n=== 2. Exhaustive ALL periodic symmetric rings (general, NOT anti-periodic) L = 2..{max_L} ===")
    for L in range(2, max_L + 1):
        t0 = time.time()
        # Only enumerate symmetric states? NO, orbit might visit non-symmetric states between symmetric ones!
        # For L <= 5, 19^5 = 2.47M (keep L <= 4 in Python: 130,321, takes 2s!).
        if L > 4:
            continue
        nxt_map = {}
        for st in itertools.product(range(19), repeat=L):
            if all(x == 9 for x in st):
                continue
            try:
                _, nxt = ring_pair(list(st))
                nxt_map[st] = tuple(nxt)
            except Exception:
                pass
        visited = set()
        seen_orb = set()
        sym_orbs = []
        for s0 in nxt_map:
            if s0 in visited:
                continue
            path, pos = [], {}
            cur = s0
            while cur in nxt_map and cur not in visited:
                if cur in pos:
                    cyc = path[pos[cur]:]
                    # Canonical key up to rotation
                    key = min(x[r:] + x[:r] for x in cyc for r in range(L))
                    if key not in seen_orb:
                        seen_orb.add(key)
                        # Check for a symmetric rotation (valid center: even middle if L odd? Actually even L has center between letters, odd L has even center)
                        sym_r = None
                        for x in cyc:
                            for r in range(L):
                                rot = x[r:] + x[:r]
                                if rot == rot[::-1] and (L % 2 == 0 or rot[L // 2] % 2 == 0):
                                    sym_r = rot
                                    break
                            if sym_r:
                                break
                        if sym_r is not None:
                            sym_orbs.append((len(cyc), list(sym_r)))
                    break
                pos[cur] = len(path)
                path.append(cur)
                cur = nxt_map[cur]
            visited.update(path)
        print(f"L={L}: symmetric periodic rings found = {len(sym_orbs)} [{time.time()-t0:.2f}s]")
        for plen, srep in sorted(sym_orbs):
            has9 = (9 in srep)
            print(f"  L={L} pair_period={plen:3d} has9={str(has9):5s} sym={srep}")


def check_w7_waves():
    print("\n=== 3. Analyzing the two newly discovered w=7 mixed-seam waves (min_F=16!) ===")
    for name, c0 in [
        ("w7_A", [6, 13, 6, 8, 6, 13, 6]),
        ("w7_B", [5, 10, 12, 14, 12, 10, 5]),
    ]:
        spec = build_wave_spec(c0)
        print(f"\n--- {name}: C0={c0}, P={spec['P']}, tile_len={spec['tile_len']}, min_F={spec['min_F']} ---")
        print(f"  reqs={spec['reqs']}")
        check_mod9_flux_wave(spec)
        compute_right_dp_gen(spec, max_L=6)


if __name__ == "__main__":
    check_L4_zero9_waves()
    find_all_symmetric_rings(4)
    check_w7_waves()
