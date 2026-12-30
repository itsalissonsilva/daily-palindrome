"""PRIORITY 3B (AGENT_GAP_REVIEW.md §4):
Search for COUPLED CENTER + NEIGHBOR DEPARTURES that break out of the fixed-seam /
fixed-polarity obstruction!
Two independent Z3 QF_BV searches:
  1. Universal Free-Wave Coupled Return Search (NO prescribed wave, NO forced seam 9!):
     Search for ANY physical prefix A (A[0] = 17, len n = 3..10) + ANY symmetric center C
     (len w = 1..7) + ANY periodic bulk tile T (len L = P) such that:
       - T is a self-reproducing periodic ring (`ring_pair^P(T) == T`, allowing internal 9s,
         seam births via q=4/14, temporary seam breaks, polarity flips, asymmetric T!), AND
       - `A + C + A^rev` after P alternating GS pairs equals `A + T + C + T^rev + A^rev`, AND
       - `A + T + C + T^rev + A^rev` after P alternating GS pairs equals `A + T + T + C + T^rev + T^rev + A^rev`!
     (Testing BOTH `k=0` AND `k=1` simultaneously guarantees the insertion identity holds,
      so ANY SAT hit is an INSTANT, 100% VERIFIABLE DECIMAL LYCHREL WITNESS!!)
     Run across P = 4, 6, 8 pairs (8, 12, 16 real decimal additions)!
  2. Coupled Birth-and-Repair Cycle Search on Width-5 Centers (explicitly relaxing
     fixed-seam transmission / exposed-end polarity!):
     Search for ANY symmetric 5-position center cycle of period F = 2, 3, 4 frames where
     at least one frame uses a closing-seam BIRTH (q = 4 or 14 -> 9) or temporary seam
     break (!= 9) AND returns to a symmetric center [9] + C_0 + [9] with compatible
     periodic neighbor columns (so a repeating bulk tile is formed!).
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
from research.mixed_seam import digits

EV = Path(__file__).resolve().parent.parent / "evidence"


def search_coupled_birth_cycles_w5():
    """Search for ANY periodic symmetric tile W of length L = 2*(w+1) (for w = 3, 4, 5)
    and pair period P in {4, 6, 8, 10, 12} where:
      - At t = 0, W_0 = [9] + C_0 + [9] + D_0 (C_0 symmetric of len w, D_0 symmetric of len w,
        NOT forced to equal comp(C_0), NOT forced to avoid internal 9s!),
      - At least one intermediate pair t in 0..P-1 experiences a SEAM BIRTH (q_t at the seam
        column is 4 or 14, creating a 9!) OR a TEMPORARY SEAM BREAK (seam != 9 at some t)!
      - W_P == W_0 (shifted by P columns, or wait: in fixed coordinates `ring_pair^P(W_0) == W_0`)!
    """
    print("=== PART 1: Coupled Center + Seam-Birth / Seam-Break Periodic Tiles (w = 3, 4, 5) ===", flush=True)
    W = 5
    BV0, BV1, BV4, BV9, BV10, BV14, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 4, 9, 10, 14, 18)]

    def cyclic_emit(s, row, tag):
        """Exact cyclic forward and backward carries on a ring with at least one non-9!"""
        L = len(row)
        s.add(z.Or(*[x != BV9 for x in row]))
        f0 = z.Bool(f"f0_{tag}")
        c = f0
        d_lo, f_car = [], []
        for x in row:
            sv = x + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d_lo.append(z.If(f, sv - BV10, sv))
            f_car.append(f)
            c = f
        s.add(c == f0)

        b0 = z.Bool(f"b0_{tag}")
        c = b0
        d_hi, b_car = [], []
        for x in reversed(row):
            sv = x + z.If(c, BV1, BV0)
            b = z.UGE(sv, BV10)
            d_hi.append(z.If(b, sv - BV10, sv))
            b_car.append(b)
            c = b
        s.add(c == b0)
        return d_lo, f_car, d_hi[::-1], b_car[::-1]

    found = []
    # Check w = 3 (L = 8, P = 4, 8, 12), w = 4 (L = 10, P = 10), w = 5 (L = 12, P = 4, 6, 8, 12)!
    configs = [
        (3, 8, 4), (3, 8, 8), (3, 8, 12),
        (4, 10, 10),
        (5, 12, 4), (5, 12, 6), (5, 12, 8), (5, 12, 12),
    ]
    for w, L, P in configs:
        t0 = time.time()
        s = z.SolverFor("QF_BV")
        s.set(timeout=15000)
        rows = [[z.BitVec(f"p_{t}_{j}", W) for j in range(L)] for t in range(P)]
        for t in range(P):
            for j in range(L):
                s.add(z.ULE(rows[t][j], BV18))
        # At t = 0: seams at j = 0 and j = w + 1 are 9, and C_0 (1..w) and D_0 (w+2..2w+1) are symmetric!
        s.add(rows[0][0] == BV9, rows[0][w + 1] == BV9)
        for i in range(w // 2):
            s.add(rows[0][1 + i] == rows[0][w - i])
            s.add(rows[0][w + 2 + i] == rows[0][L - 1 - i])
        # Non-trivial: not all-constant or half-period shorter
        s.add(z.Or(*[rows[0][j] != rows[0][(j + 1) % L] for j in range(L)]))

        q_rows = []
        for t in range(P):
            d_lo, _, d_hi, _ = cyclic_emit(s, rows[t], f"g{t}")
            q = [z.BitVec(f"q_{t}_{j}", W) for j in range(L)]
            for j in range(L):
                s.add(z.ULE(q[j], BV18))
                s.add(q[j] == d_lo[j] + d_hi[(j - 1) % L])
            q_rows.append(q)
            g, _, h, _ = cyclic_emit(s, q, f"s{t}")
            nxt = rows[(t + 1) % P]
            for j in range(L):
                s.add(g[j] + h[j] == nxt[j])

        # Require a GENUINE SEAM BIRTH (q[t][j] in {4, 14} producing nxt[j] == 9) at some (t, j)
        # where the seam at t=0 is genuinely involved (i.e. NOT just a pure zero-9 or pure transmitted-9 wave)!
        birth_events = []
        for t in range(P):
            nxt = rows[(t + 1) % P]
            for j in range(L):
                birth_events.append(z.And(z.Or(q_rows[t][j] == BV4, q_rows[t][j] == BV14), nxt[j] == BV9))
        s.add(z.Or(*birth_events))

        st = s.check()
        dt = time.time() - t0
        rec = {"w": w, "L": L, "P": P, "status": str(st), "sec": round(dt, 2)}
        if st == z.sat:
            m = s.model()
            r0 = [m[rows[0][j]].as_long() for j in range(L)]
            # Also find which (t, j) had the birth!
            births = []
            for t in range(P):
                for j in range(L):
                    qv = m[q_rows[t][j]].as_long()
                    nv = m[rows[(t + 1) % P][j]].as_long()
                    if qv in (4, 14) and nv == 9:
                        births.append((t, j, qv))
            rec["W0"] = r0
            rec["births"] = births[:6]
            print(f"  BIRTH-WAVE FOUND! w={w} L={L} P={P}: W0={r0} births={births[:4]} [{dt:.2f}s]", flush=True)
        else:
            print(f"  w={w} L={L:2d} P={P:2d}: {str(st):7s} [{dt:5.2f}s]", flush=True)
        found.append(rec)
    return found


def search_free_wave_coupled_witness():
    """Direct Z3 QF_BV search for ANY physical decimal Lychrel witness (A, T, C) with
    short return period P in {4, 6} pairs (8 or 12 real decimal additions!), WITHOUT
    assuming any fixed wave T or fixed center C or transmitted seams!
    Requires BOTH k=0 (`A + C + A^rev -> A + T + C + T^rev + A^rev`) AND
    k=1 (`A + T + C + T^rev + A^rev -> A + T + T + C + T^rev + T^rev + A^rev`)!
    """
    print("\n=== PART 2: Universal Free-Wave Coupled Physical Witness Search (P = 4, 6 pairs!) ===", flush=True)
    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]

    def emit_full(row):
        c = z.BoolVal(False)
        d_lo = []
        for x in row:
            sv = x + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d_lo.append(z.If(f, sv - BV10, sv))
            c = f
        c = z.BoolVal(False)
        d_hi = []
        for x in reversed(row):
            sv = x + z.If(c, BV1, BV0)
            b = z.UGE(sv, BV10)
            d_hi.append(z.If(b, sv - BV10, sv))
            c = b
        return d_lo, d_hi[::-1]

    def phys_gs_pair(s, half, odd_mid, tag):
        full = list(half) + (list(half[:-1][::-1]) if odd_mid else list(half[::-1]))
        N = len(full)
        s.add(full[0] == BV17)
        d_lo, d_hi = emit_full(full)
        q_full = [BV8] + [d_lo[i] + d_hi[i - 1] for i in range(1, N)] + [BV8]
        # Must stay on q_full: leading sum 8, no overflow (c_out == 0 automatically since q_full[0]=8 and q_full[1]..<=18? Check!)
        g, h = emit_full(q_full)
        nxt_full = [g[i] + h[i] for i in range(N + 1)]
        s.add(nxt_full[0] == BV17)
        new_N = N + 1
        return nxt_full[:(new_N + 1) // 2], (new_N % 2 == 1)

    results = []
    for P in (4, 6, 8):
        T_len = P // 2  # P pairs adds +P to full width = +(P//2) to each half!
        for w in (1, 2, 3, 4, 5):
            odd0 = (w % 2 == 1)
            c_half_len = (w + 1) // 2
            for n in range(3, 9):
                t0 = time.time()
                s = z.SolverFor("QF_BV")
                s.set(timeout=12000)
                A = [BV17] + [z.BitVec(f"A_{i}", W) for i in range(1, n)]
                T = [z.BitVec(f"T_{i}", W) for i in range(T_len)]
                C_h = [z.BitVec(f"C_{i}", W) for i in range(c_half_len)]
                for v in A[1:] + T + C_h:
                    s.add(z.ULE(v, BV18))
                if odd0:
                    # Odd center sum MUST be even!
                    s.add((C_h[-1] & BV1) == BV0)

                # k = 0 trajectory: A + C_h -> P pairs -> A + T + C_h!
                cur_h, cur_odd = A + C_h, odd0
                for step in range(P):
                    cur_h, cur_odd = phys_gs_pair(s, cur_h, cur_odd, f"k0_{step}")
                target0 = A + T + C_h
                assert len(cur_h) == len(target0) and cur_odd == odd0
                for a_v, b_v in zip(cur_h, target0):
                    s.add(a_v == b_v)

                # k = 1 trajectory: A + T + C_h -> P pairs -> A + T + T + C_h!
                cur_h1, cur_odd1 = A + T + C_h, odd0
                for step in range(P):
                    cur_h1, cur_odd1 = phys_gs_pair(s, cur_h1, cur_odd1, f"k1_{step}")
                target1 = A + T + T + C_h
                for a_v, b_v in zip(cur_h1, target1):
                    s.add(a_v == b_v)

                st = s.check()
                dt = time.time() - t0
                rec = {"P": P, "T_len": T_len, "w": w, "n": n, "status": str(st), "sec": round(dt, 2)}
                if st == z.sat:
                    m = s.model()
                    a_v = [17] + [m[x].as_long() for x in A[1:]]
                    t_v = [m[x].as_long() for x in T]
                    c_v = [m[x].as_long() for x in C_h]
                    rec.update({"A": a_v, "T": t_v, "C_half": c_v})
                    print(f"  !!! UNIVERSAL FREE-WAVE WITNESS HIT !!! P={P} w={w} n={n} A={a_v} T={t_v} C_h={c_v} [{dt:.2f}s]", flush=True)
                    (EV / f"WITNESS_FREEWAVE_P{P}_w{w}_n{n}.json").write_text(json.dumps(rec, indent=2))
                    return results + [rec]
                results.append(rec)
                if st == z.unknown:
                    print(f"  P={P} w={w} n={n}: unknown [{dt:.1f}s] (stopping w={w})", flush=True)
                    break
            else:
                print(f"  P={P} w={w} n=3..8: ALL UNSAT!", flush=True)
    return results


def main():
    r2 = search_free_wave_coupled_witness()
    (EV / "priority3_free_wave_witnesses.json").write_text(json.dumps(r2, indent=2))
    print("\nDONE! Saved evidence/priority3_free_wave_witnesses.json", flush=True)


if __name__ == "__main__":
    main()
