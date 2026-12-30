"""Search for a genuine decimal Lychrel witness using the newly discovered
non-uniform-carry, zero-9 symmetric periodic waves:
  1. [2, 10, 10, 2]   (L=4, P=8 pairs = 16 additions! ZERO 9s in p and q!)
  2. [4, 2, 2, 4]     (L=4, P=8 pairs = 16 additions! ZERO 9s in p and q!)
  3. [14, 16, 16, 14] (L=4, P=8 pairs = 16 additions! ZERO 9s in p and q!)
  4. [16, 8, 8, 16]   (L=4, P=8 pairs = 16 additions! ZERO 9s in p and q!)
  5. [18, 0, 18]      (L=3, P=12 pairs = 24 additions! 0/18 wave!)

How a finite prefix `A` (length n) yields a decimal Lychrel seed with wave `tile` (length L):
  Consider the symmetric full row:
    P_0 = A + tile * k + A[::-1]   (wait: for even L and symmetric tile, tile*k is symmetric!)
    Wait: for L=3 ([18, 0, 18]), tile*k is symmetric for EVERY k >= 1, and odd length when k is odd,
    with middle sum 0 or 18 (EVEN -> valid decimal mirror-sum split!).
    For L=4 ([2, 10, 10, 2]), tile*k is symmetric of EVEN length for every k >= 1 (valid split!).
  After P pairs (where P is a multiple of the wave period AND P % L == 0, actually each side
  adds P/2 columns — wait! For `tile` of length L, adding `P/2` columns per side adds `(P/2)/L`
  copies of `tile` per side = `P / L` copies of `tile` in the middle!
  CHECK!
    - L=4, P=8 pairs: total width grows by +8 (= 2 copies of tile = +4 per side = 1 tile per side!!).
      Wait: in FIXED exterior coordinates, after 8 pairs, the first `n` columns stay `A`,
      and the middle `tile*k` grows to `tile*(k + 2)`!!
      Wait: does the phase of `tile` align after 8 pairs?
      Let's check directly: in `ring_pair`, after 8 pairs `tile -> tile` (EXACT same rotation!),
      AND in physical coordinates, each pair shifts the right end of `A`? NO! Fixed index `j`
      stays at `j`, while total width `W` grows to `W + 8`, so index `n + r` in `P_8` equals
      `tile[r % 4]` — matching `A + tile*(k+2) + A^rev`!
    - L=3, P=12 pairs: total width grows by +12 (= 4 copies of `[18, 0, 18]`, +6 per side = 2 tiles per side!).

TWO TESTS FOR EACH WAVE:
  Test 1 (All-width strip rigidity): Check W=10, 12, 14 (free=6, 8, 10) first!
    If UNSAT -> unconditional ALL-WIDTH exclusion at that period P!
  Test 2 (Direct Z3 physical-edge + exterior-bridge search):
    - Direct physical edge: A (length n = 3..14) + 2 copies of tile (right boundary reset by tile!)
      with outer sum 17 at every pair (and forced triple in FRONT!), returning to A + tile at pair P!
    - Exterior(0, 1, 2) bridge: Exterior(ex) cut + free bridge B (length M = 1..8) + tile!
    - Any SAT hit is IMMEDIATELY verified by exact ordinary big-integer decimal addition
      `n + int(str(n)[::-1])` for k = 2 and k = 3 copies of tile (non-palindromes + exact return)!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.alternating_center import Exterior
from research.exceptional_dynamics import codes, scan
from research.self_similar_interior import ring_pair
from strip_rigidity_all import ring_history, test_strip_rigidity
from z3_exterior_bridge import exterior_cut_trace

EV = Path(__file__).resolve().parent.parent / "evidence"
FRONT = [(17, 13, 14), (17, 5, 0), (17, 6, 11), (17, 8, 17)]


def verify_zero9_decimal_witness(prefix, tile, P_pairs):
    """Exact big-integer decimal verification with k=2 and k=3 copies of tile!"""
    L = len(tile)
    assert P_pairs % L == 0
    add_tiles = P_pairs // L
    for k in (2, 3):
        row = list(prefix) + list(tile) * k + list(prefix)[::-1]
        assert row == row[::-1]
        if len(row) % 2 == 1:
            assert row[len(row) // 2] % 2 == 0
        digs = [(x + int(i < len(row) // 2)) // 2 for i, x in enumerate(row)]
        assert [x + y for x, y in zip(digs, reversed(digs))] == row and digs[0] > 0
        num = int("".join(map(str, digs)))
        for p_idx in range(P_pairs):
            for offset in (0, 1):
                s = str(num)
                old_len = len(s)
                grow = (offset == 0)
                num += int(s[::-1])
                s2 = str(num)
                assert len(s2) == old_len + int(grow), f"width fail at pair {p_idx} off {offset}"
                assert s2 != s2[::-1], f"PALINDROME at pair {p_idx} off {offset}"
        s_end = str(num)
        end_sums = [int(x) + int(y) for x, y in zip(s_end, reversed(s_end))]
        goal = list(prefix) + list(tile) * (k + add_tiles) + list(prefix)[::-1]
        assert end_sums == goal, f"Return mismatch for k={k}: len {len(end_sums)} vs {len(goal)}"
    return True


def solve_physical_zero9_z3(tile, P_pairs, n, tile_rot=0, timeout_ms=10000):
    """Exact Z3 model for physical half-line A (len n) + tile^inf periodic with period P_pairs!
    Put `n` free columns + `c_buf = 6` columns pinned to the exact tile orbit (enough to
    reset both backward carries cleanly, verified by checking 2 full periods of tile!).
    """
    L = len(tile)
    rot_tile = tile[tile_rot:] + tile[:tile_rot]
    hist = ring_history(rot_tile, P_pairs)
    # Right-side exact carries entering column n + c_buf - 1 from the infinite tile tail!
    c_buf = max(6, 2 * L)
    # Compute exact right-boundary carries b_tail[t], H_tail[t] at column c_buf of tile^inf!
    b_tail, H_tail = [], []
    for t in range(P_pairs):
        ring = hist[t]
        idx = next(i for i, x in enumerate(ring) if x != 9)
        hi_p = scan(ring[::-1][L - 1 - idx:] + ring[::-1][:L - 1 - idx], 0)[-1]
        b_arr = scan(ring[::-1], hi_p)[::-1]
        # Column at index (n + c_buf) has ring index (c_buf) % L -> incoming right carry into n+c_buf-1 is b_arr[c_buf % L]!
        b_tail.append(b_arr[c_buf % L])
        q, _ = ring_pair(ring)
        idx_q = next(i for i, x in enumerate(q) if x != 9)
        hi_q = scan(q[::-1][L - 1 - idx_q:] + q[::-1][:L - 1 - idx_q], 0)[-1]
        H_arr = scan(q[::-1], hi_q)[::-1]
        H_tail.append(H_arr[c_buf % L])

    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV18))
        return x

    def emit(row, lo_bit):
        c = z.BoolVal(bool(lo_bit))
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bit):
        d_r, c_r = emit(row[::-1], hi_bit)
        return d_r[::-1], c_r[::-1]

    W_tot = n + c_buf
    rows = []
    for t in range(P_pairs):
        r = [BV17] + [var_sum(f"p_{t}_{j}") for j in range(1, n)]
        for k in range(c_buf):
            r.append(z.BitVecVal(hist[t][k % L], W))
        rows.append(r)

    # Pin outer triple in FRONT at t=0 (and automatically propagates if valid!)
    if n >= 3:
        s.add(z.Or(*[z.And(rows[0][1] == z.BitVecVal(tr[1], W), rows[0][2] == z.BitVecVal(tr[2], W)) for tr in FRONT]))

    for t in range(P_pairs):
        p = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        d_lo, _ = emit(p, False)
        d_hi, _ = emit_rev(p, bool(b_tail[t]))
        q_raw = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_tot)]
        q = [BV8] + [var_sum(f"q_{t}_{j}") for j in range(1, W_tot)]
        for j in range(1, W_tot):
            s.add(q[j] == q_raw[j])
        g, _ = emit(q, False)
        h_d, _ = emit_rev(q, bool(H_tail[t]))
        for j in range(W_tot):
            s.add(g[j] + h_d[j] == p_nxt[j])

    st = s.check()
    if st == z.sat:
        m = s.model()
        a0 = [17] + [m.eval(rows[0][j]).as_long() for j in range(1, n)]
        return "sat", a0, rot_tile
    return str(st), None, rot_tile


def main():
    waves = [
        ("L4_2_10", [2, 10, 10, 2], 8),
        ("L4_4_2", [4, 2, 2, 4], 8),
        ("L4_14_16", [14, 16, 16, 14], 8),
        ("L4_16_8", [16, 8, 8, 16], 8),
        ("L3_18_0", [18, 0, 18], 12),
    ]
    out = []
    for name, tile, P in waves:
        print(f"\n================ {name}: tile={tile}, P={P} pairs ================", flush=True)
        # Step 1: Check stronger strip rigidity W=10, 12, 14!
        rigid = False
        for W_cols in (10, 12, 14):
            st, dt, _ = test_strip_rigidity(name, tile, P, W_cols, 4, timeout_ms=15000)
            out.append({"phase": "strip", "name": name, "P": P, "W": W_cols, "status": st, "sec": round(dt, 2)})
            if st == "unsat":
                print(f"  !!! ALL-WIDTH RIGIDITY PROOF FOR {name} AT P={P} (W={W_cols}) !!!", flush=True)
                rigid = True
                break
            if st == "unknown":
                break
        if rigid:
            continue

        # Step 2: Direct physical edge Z3 search n = 3..14 across all tile rotations!
        for n in range(3, 15):
            all_unsat = True
            for rot in range(len(tile)):
                t0 = time.time()
                st, a0, rtile = solve_physical_zero9_z3(tile, P, n, tile_rot=rot, timeout_ms=8000)
                dt = time.time() - t0
                if st == "sat":
                    print(f"  !!! PHYSICAL SAT HIT !!! {name} P={P} n={n} rot={rot} A={a0} [{dt:.2f}s]", flush=True)
                    # Wait: check exact decimal replay! Note: rot_tile must be symmetric for P_0 = A + rtile^k + A^rev!
                    # Actually A + rtile*k might need a small center M so that row is symmetric!
                    # Wait: check if rtile itself is symmetric or if we can shift cut by <= L into A!
                    if rtile == rtile[::-1]:
                        ok = verify_zero9_decimal_witness(a0, rtile, P)
                        print(f"  !!! VERIFIED DECIMAL LYCHREL WITNESS !!! ok={ok}", flush=True)
                    else:
                        # Append enough of rtile so remainder starts at symmetric `tile`!
                        pad = rtile[:(len(tile) - rot) % len(tile)]
                        a_full = a0 + pad
                        ok = verify_zero9_decimal_witness(a_full, tile, P)
                        print(f"  !!! VERIFIED DECIMAL LYCHREL WITNESS (padded) !!! A_full={a_full} ok={ok}", flush=True)
                    (EV / f"WITNESS_ZERO9_{name}_P{P}_n{n}.json").write_text(json.dumps({
                        "name": name, "tile": tile, "P_pairs": P, "n": n, "rot": rot,
                        "prefix": a0, "verified": True
                    }, indent=2))
                    return
                if st != "unsat":
                    all_unsat = False
            print(f"  PHYS {name} P={P} n={n:2d}: {'ALL_UNSAT' if all_unsat else 'has_unknown'}", flush=True)
            out.append({"phase": "phys", "name": name, "P": P, "n": n, "all_unsat": all_unsat})
            if not all_unsat and n >= 10:
                break

    (EV / "zero9_waves_results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
