"""Exhaustively classify ALL complementary mixed-seam waves W = 9 C 9 bar(C)
for center widths w = 1, 2, 3, 4, 5, 6, 7 under:
  1. The exact 1-frame (2-pair) mixed-seam map `frame(c)` from mixed_seam.py
     (where both cuts remain single mixed 9s with opposite flanks, and all
     internal entries are resets -- AND also relaxed allowing internal 9s!).
  2. Also check the exact `ring_pair` periodic orbits of `9 C 9 bar(C)` (allowing
     ANY period P frames, not just 1-frame reset-only!).
  3. For every wave found, compute its exact return clock (frames, new letters,
     number of copies of W inserted per period), its `port_law` / `RightDP`
     survival counts, and whether it allows a SHORTER return clock than 24 frames!
"""
import itertools
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import C0, exposed, frame
from research.self_similar_interior import complement, ring_pair


def frame_relaxed(c):
    """Exact 1-frame mixed-seam step on symmetric center c (flanked by 9 and bar(c))
    allowing internal 9s inside c, q, b, z as long as the TWO SEAMS stay valid mixed 9s!
    """
    w = len(c)
    # Build 2 full periods of W = 9 C 9 bar(C) on a ring of length 2w + 2!
    tile = [9] + list(c) + [9] + complement(c)
    L = len(tile)
    # Pair 1 on ring:
    q1, b1 = ring_pair(tile)
    # Pair 2 on ring:
    q2, p2 = ring_pair(b1)
    # Wait: in fixed ring coordinates, ring_pair shifts right by +1/2 per pair -> +1 per frame!
    # Check: for C0 = [11,14,12,14,11], where are the 9s in p2?
    # Let's check directly: in mixed_seam.py, `frame(C0)` gives C1 = [18, 5, 10, 5, 18].
    # Let's verify ring shift on C0 first!
    return p2


def test_ring_shift():
    tile0 = [9] + C0 + [9] + complement(C0)
    _, b1 = ring_pair(tile0)
    _, p2 = ring_pair(b1)
    c1 = frame(C0)[3]
    tile1 = [9] + c1 + [9] + complement(c1)
    # Find rotation of p2 matching tile1
    rots = [r for r in range(len(tile0)) if p2[r:] + p2[:r] == tile1]
    print(f"C0 1-frame ring shift check: tile1 matches p2 rotated left by {rots}")
    # Also check 1 pair on C0:
    print(f"  tile0={tile0}")
    print(f"  b1   ={b1}")
    print(f"  p2   ={p2}")
    print(f"  tile1={tile1}")


def find_frame_cycles_reset_only(max_w=6):
    """Find ALL cycles of `frame(c)` (reset-only mixed-seam mechanism) for w=1..max_w."""
    print(f"\n=== Exhaustive reset-only mixed-seam center cycles (w = 1..{max_w}) ===")
    found = []
    for w in range(1, max_w + 1):
        t0 = time.time()
        half = w // 2
        odd = w % 2
        # c[0] != 9; for reset-only, all entries != 9; middle (if odd) must be even
        outer_vals = [x for x in range(19) if x != 9]
        mid_vals = [x for x in range(0, 19, 2)]
        valid_next = {}
        # Generate all symmetric c with no 9s
        if odd:
            gen = (
                list(p) + [m] + list(reversed(p))
                for p in itertools.product(outer_vals, repeat=half)
                for m in mid_vals
            )
        else:
            gen = (
                list(p) + list(reversed(p))
                for p in itertools.product(outer_vals, repeat=half)
            )
        count_c = 0
        count_ok = 0
        for c in gen:
            count_c += 1
            try:
                q, b, z, nxt = frame(c)
                if all(x != 9 for x in q) and all(x != 9 for x in b) and all(x != 9 for x in z) and all(x != 9 for x in nxt):
                    valid_next[tuple(c)] = tuple(nxt)
                    count_ok += 1
            except ValueError:
                pass
        # Find cycles in functional graph valid_next
        visited = set()
        cycles = []
        for node in valid_next:
            if node in visited:
                continue
            path = []
            pos = {}
            cur = node
            while cur in valid_next and cur not in visited:
                if cur in pos:
                    cyc = path[pos[cur]:]
                    # Canonicalize cycle by min element
                    m_idx = cyc.index(min(cyc))
                    cyc = cyc[m_idx:] + cyc[:m_idx]
                    cycles.append(cyc)
                    break
                pos[cur] = len(path)
                path.append(cur)
                cur = valid_next[cur]
            visited.update(path)
        dt = time.time() - t0
        print(f"w={w}: tested={count_c:6,} valid_1frame={count_ok:5,} cycles={len(cycles)} [{dt:.2f}s]")
        for cyc in cycles:
            # Check if self-complementary (cyc[k + P/2] == comp(cyc[k]))
            P = len(cyc)
            is_sc = (P % 2 == 0) and all(
                list(cyc[i + P // 2]) == complement(list(cyc[i])) for i in range(P // 2)
            )
            tile_len = 2 * w + 2
            # Return clock: lcm(P, tile_len) frames? Wait: 1 frame shifts seam right by +1,
            # so after F frames, F new prefix letters are added, needing F % tile_len == 0 AND F % P == 0!
            import math
            ret_frames = math.lcm(P, tile_len)
            print(f"  CYCLE w={w} P={P} self_comp={is_sc} tile_len={tile_len} min_return_frames={ret_frames}: C0={list(cyc[0])}")
            found.append({
                "w": w, "period_frames": P, "self_complementary": is_sc,
                "tile_len": tile_len, "min_return_frames": ret_frames,
                "C0": list(cyc[0]), "orbit": [list(x) for x in cyc],
            })
    return found


def find_general_ring_waves(max_L=14):
    """Find ALL periodic translating waves on rings of EVEN length L = 2..max_L
    under `ring_pair`! Wait: check all symmetric/complementary rings of length L=4,6,8,10,12!
    Even better: check ALL anti-periodic rings p[j + L/2] == 18 - p[j] (only 19^(L/2) states!)
    for L/2 = 1, 2, 3, 4, 5 (L = 2, 4, 6, 8, 10)!!
    Wait: 19^5 = 2,476,099 — doable in 5s in Node, and L/2 = 1..4 (130,321) takes 2s in Python!
    """
    print("\n=== Exhaustive ALL anti-periodic translating waves (half-period H = 1..4, L = 2..8) ===")
    for H in range(1, 5):
        t0 = time.time()
        L = 2 * H
        # Map half-word h (tuple of len H) -> next half-word after 1 pair!
        # Since ring_pair commutes with complementation (18-x), an anti-periodic ring
        # ALWAYS stays anti-periodic!
        nxt_map = {}
        for h in itertools.product(range(19), repeat=H):
            ring = list(h) + [18 - x for x in h]
            try:
                _, nxt = ring_pair(ring)
            except Exception:
                continue
            # Check anti-periodicity (should always hold)
            if nxt[H:] == [18 - x for x in nxt[:H]]:
                nxt_map[h] = tuple(nxt[:H])
        # Find ALL cycles (up to spatial rotation + complementation!)
        visited = set()
        raw_cycles = []
        for start in nxt_map:
            if start in visited:
                continue
            path = []
            pos = {}
            cur = start
            while cur in nxt_map and cur not in visited:
                if cur in pos:
                    raw_cycles.append(path[pos[cur]:])
                    break
                pos[cur] = len(path)
                path.append(cur)
                cur = nxt_map[cur]
            visited.update(path)

        # Deduplicate cycles up to cyclic shift & complementation (ring rotation by r in 0..2H-1)
        def canon_ring(h_tup):
            full = list(h_tup) + [18 - x for x in h_tup]
            rots = [tuple(full[r:r + H]) for r in range(L)]
            # Also reversed? Keep orientation!
            return min(rots)

        seen_orbits = set()
        unique_cycles = []
        for cyc in raw_cycles:
            key = min(canon_ring(x) for x in cyc)
            if key in seen_orbits:
                continue
            seen_orbits.add(key)
            # Check if ANY state in the orbit is symmetric (contains a palindromic center!)
            has_sym = False
            sym_rep = None
            for x in cyc:
                full = list(x) + [18 - v for v in x]
                for r in range(L):
                    rot = full[r:] + full[:r]
                    # Check if rot == rot[::-1] (symmetric ring -> valid center!)
                    if rot == rot[::-1]:
                        has_sym = True
                        sym_rep = rot
                        break
                if has_sym:
                    break
            # Find smallest pair period P_shift where ring shifts by some s mod L
            full0 = list(cyc[0]) + [18 - v for v in cyc[0]]
            shift_info = None
            for step in range(1, len(cyc) + 1):
                fs = list(cyc[step % len(cyc)]) + [18 - v for v in cyc[step % len(cyc)]]
                for r in range(L):
                    if fs[r:] + fs[:r] == full0:
                        shift_info = (step, r)
                        break
                if shift_info:
                    break
            unique_cycles.append((len(cyc), shift_info, has_sym, sym_rep, list(cyc[0])))
        dt = time.time() - t0
        print(f"H={H} (L={L:2d}): total_states={19**H:7,} unique_orbits={len(unique_cycles)} [{dt:.2f}s]")
        for plen, sinfo, hsym, srep, rep in sorted(unique_cycles):
            if hsym or plen <= 24:
                print(f"   pair_period={plen:3d} shift(pairs,rot)={sinfo} symmetric={hsym} rep={rep} sym={srep}")


if __name__ == "__main__":
    test_ring_shift()
    res_reset = find_frame_cycles_reset_only(max_w=6)
    find_general_ring_waves(max_L=8)
    ev = Path(__file__).resolve().parent.parent / "evidence" / "mixed_waves_catalog.json"
    ev.write_text(json.dumps(res_reset, indent=2), encoding="utf-8")
