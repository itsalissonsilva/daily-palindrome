"""20% Compute Allocation (§1 & §5.1): Shorter-Clock Exact Physical Returns for w2_C33 & w2_C1515!
For both w2_C33 (C0=[3,3], I0=[9,3,3,9,15,15]) and w2_C1515 (C0=[15,15], I0=[9,15,15,9,3,3]):
  - Center period = 1 frame, tile length = 6, minimal return clock F = 6 frames (12 pairs = 24 adds!).
  - Exact insertion identity: advancing 1 frame maps any length-n T^{6b} witness to length n + 1!
    Therefore an unrestricted UNSAT proof of T^{6b}(A) = A + I_0^b at length n rules out EVERY
    length 1..n at clock F = 6b!
  - Validates transition encoding against direct Python mixed-seam frame replay first!
  - Runs unrestricted T^6 exact physical return at n = 16, 18, 20, 22, 24 (and T^{12} at n = 16, 18)!
  - If ANY SAT hit is found, IMMEDIATELY verifies by ordinary big-integer decimal addition for
    k = 0 AND k = 1 inserted blocks and saves candidate_w2_{name}_n{n}_F{F}.json!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import digits, exposed, frame, internal
from research.self_similar_interior import complement, wrap

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"

W = 5
BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]


def emit_bv(s, row, lo_bool, tag):
    c = lo_bool
    d_o, c_o = [], []
    for j, y in enumerate(row):
        sv = y + z.If(c, BV1, BV0)
        f = z.Bool(f"{tag}_c_{j}")
        d = z.BitVec(f"{tag}_d_{j}", W)
        s.add(f == z.UGE(sv, BV10))
        s.add(d == z.If(f, sv - BV10, sv))
        d_o.append(d)
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_bv(s, row, hi_bool, tag):
    dr, cr = emit_bv(s, row[::-1], hi_bool, tag)
    return dr[::-1], cr[::-1]


def wave_spec(c0):
    q, b, z_c, nxt = frame(c0)
    assert nxt == list(c0), f"Expected period-1 center, got {nxt}"
    h = int(c0[0] < 9)
    target = 9 - (b[0] - 9 * int(b[0] > 9))
    bit = int(z_c[0] < 9)
    mid_hi = int(b[0] > 9)
    tile = [9] + list(c0) + [9] + complement(c0)
    return {"c0": list(c0), "h": h, "target": target, "bit": bit, "mid_hi": mid_hi, "tile": tile}


def cap_w2_py(a, spec):
    h, target, bit, mid_hi = spec["h"], spec["target"], spec["bit"], spec["mid_hi"]
    if a[0] != 17 or a[-1] == 9 or int(a[-1] > 9) != h:
        raise ValueError("edge or polarity")
    q = [8] + internal(a) + [exposed(a[-1])]
    b = stay(q, 0, h)[0]
    if b[0] != 17:
        raise ValueError("second growth edge")
    u, v, _ = codes(b, 0, mid_hi)
    if u[-1] != target:
        raise ValueError("central sum")
    z_row = [8] + [x + y for x, y in zip(u, v[1:])]
    if scan(z_row, 0)[-1] != bit:
        raise ValueError("mixed stay")
    nxt = stay(z_row, 0, 1 - bit)[0]
    if nxt[0] != 17:
        raise ValueError("closing edge")
    return nxt


def verify_w2_witness_decimal(pref, spec, frames):
    c0, tile = spec["c0"], spec["tile"]
    assert frames % 6 == 0
    copies = frames // 6
    seeds = []
    for extra in (0, 1):
        start = list(pref) + tile * extra
        full_row = wrap(start, [9] + c0 + [9])
        seed_str = digits(full_row)
        n_int = int(seed_str)
        cur_p = list(start)
        for r in range(frames):
            cur_p = cap_w2_py(cur_p, spec)
            for off in range(4):
                s_old = str(n_int)
                n_int = n_int + int(s_old[::-1])
                s_new = str(n_int)
                assert s_new != s_new[::-1], f"Palindrome at step {4*r+off+1}!"
                assert len(s_new) == len(s_old) + (1 if off % 2 == 0 else 0), "Width schedule fail!"
            assert [int(x) + int(y) for x, y in zip(s_new, s_new[::-1])] == wrap(cur_p, [9] + c0 + [9])
        goal = start + tile * copies
        assert cur_p == goal, "Exact return mismatch!"
        seeds.append(seed_str)
    return {"seed_k0": seeds[0], "seed_k1_len": len(seeds[1]), "verified": True}


def build_w2_return_solver(spec, n, frames, impose_return=True, timeout_ms=90000, fixed_A=None):
    h, target, bit, mid_hi, tile = spec["h"], spec["target"], spec["bit"], spec["mid_hi"], spec["tile"]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    if fixed_A is not None:
        A = [z.BitVecVal(v, W) for v in fixed_A]
    else:
        A = [BV17] + [z.BitVec(f"A_{j}", W) for j in range(1, n)]
        for j in range(1, n):
            s.add(z.ULE(A[j], BV18))
    X = [A]
    for r in range(frames):
        cur = X[r]
        L = len(cur)
        last = cur[L - 1]
        if h == 0:
            s.add(z.ULE(last, z.BitVecVal(8, W)))
            q_last = last + BV10
        else:
            s.add(z.UGE(last, BV10), z.ULE(last, BV18))
            q_last = last - BV10
        d_lo1, _ = emit_bv(s, cur, z.BoolVal(False), f"f{r}_g1l")
        d_hi1, _ = emit_rev_bv(s, cur, z.BoolVal(False), f"f{r}_g1r")
        q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L)] + [z.BitVec(f"q1_{r}_{L}", W)]
        for j in range(1, L):
            s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
        s.add(q1[L] == q_last)
        g1, _ = emit_bv(s, q1, z.BoolVal(False), f"f{r}_s1l")
        h1, _ = emit_rev_bv(s, q1, z.BoolVal(bool(h)), f"f{r}_s1r")
        b_row = [z.BitVec(f"b_{r}_{j}", W) for j in range(L + 1)]
        for j in range(L + 1):
            s.add(b_row[j] == g1[j] + h1[j])
        s.add(b_row[0] == BV17)
        d_lo2, f2 = emit_bv(s, b_row, z.BoolVal(False), f"f{r}_g2l")
        d_hi2, b2 = emit_rev_bv(s, b_row, z.BoolVal(bool(mid_hi)), f"f{r}_g2r")
        s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))
        z_row = [BV8] + [z.BitVec(f"z_{r}_{j}", W) for j in range(1, L + 1)]
        for j in range(1, L + 1):
            s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])
        g2, F2 = emit_bv(s, z_row, z.BoolVal(False), f"f{r}_s2l")
        s.add(F2[L] == z.BoolVal(bool(bit)))
        h2, _ = emit_rev_bv(s, z_row, z.BoolVal(bool(1 - bit)), f"f{r}_s2r")
        nxt = [z.BitVec(f"x_{r+1}_{j}", W) for j in range(L + 1)]
        for j in range(L + 1):
            s.add(nxt[j] == g2[j] + h2[j])
        s.add(nxt[0] == BV17)
        X.append(nxt)
    if impose_return:
        assert frames % 6 == 0
        for j in range(n):
            s.add(X[frames][j] == A[j])
        for k in range(frames):
            s.add(X[frames][n + k] == z.BitVecVal(tile[k % 6], W))
    return s, X


def main():
    specs = {
        "w2_C33": wave_spec([3, 3]),
        "w2_C1515": wave_spec([15, 15]),
    }
    # Validate encoding on a synthetic 6-frame non-return survivor from each wave!
    for name, sp in specs.items():
        # Positive validation: find ANY 6-frame survivor (impose_return=False) at n=14 and verify against cap_w2_py!
        sv, Xv = build_w2_return_solver(sp, 14, 6, impose_return=False, timeout_ms=30000)
        st_v = sv.check()
        assert st_v == z.sat, f"Validation failed on {name} (status={st_v}, spec={sp})!"
        mv = sv.model()
        a0 = [mv.eval(Xv[0][j], model_completion=True).as_long() for j in range(14)]
        cur = list(a0)
        for r in range(6):
            cur = cap_w2_py(cur, sp)
            got = [mv.eval(Xv[r + 1][j], model_completion=True).as_long() for j in range(14 + r + 1)]
            assert got == cur, f"Mismatch at {name} frame {r+1}!"
        print(f"Validated {name} 6-frame physical SMT encoding against Python cap_w2_py (a0={a0})!", flush=True)

    results = []
    # Run unrestricted T^6 at n = 16, 18, 20, 22, 24 and T^{12} at n = 16, 18!
    for name, sp in specs.items():
        print(f"\n=== SHORTER CLOCK UNRESTRICTED PHYSICAL RETURNS: {name} ===", flush=True)
        for frames, ns, to_ms in [
            (6, [16, 18, 20, 22, 24], 60000),
            (12, [16, 18], 90000),
        ]:
            for n in ns:
                s, X = build_w2_return_solver(sp, n, frames, impose_return=True, timeout_ms=to_ms)
                smt_name = f"unrestricted_{name}_F{frames}_n{n}.smt2"
                if n in (16, 20, 24):
                    (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")
                t0 = time.time()
                st = s.check()
                dt = time.time() - t0
                rec = {
                    "batch_id": f"unrestricted_{name}_F{frames}_n{n}",
                    "family": name, "phase": 0, "n": n, "frames": frames, "b": frames // 6,
                    "mode": "unrestricted_physical_return",
                    "status": str(st), "elapsed_sec": round(dt, 2),
                }
                if st == z.sat:
                    m = s.model()
                    pref = [m.eval(X[0][j], model_completion=True).as_long() for j in range(n)]
                    rec["prefix"] = pref
                    v = verify_w2_witness_decimal(pref, sp, frames)
                    rec["verified_decimal"] = v
                    (EV / f"WITNESS_{name}_F{frames}_n{n}.json").write_text(json.dumps(rec, indent=2), encoding="utf-8")
                    print(f"  *** VERIFIED WITNESS {name} F={frames} n={n}: pref={pref} seed={v['seed_k0']} ***", flush=True)
                else:
                    implication = f" (rules out ALL 1..{n} for {name} F={frames}!)" if st == z.unsat else ""
                    print(f"  {name:8s} F={frames:2d} n={n:2d}: {str(st):7s} [{dt:6.2f}s]{implication}", flush=True)
                results.append(rec)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(rec) + "\n")
                if st == z.unknown:
                    break

    (EV / "shorter_clocks_w2_returns.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/shorter_clocks_w2_returns.json!", flush=True)


if __name__ == "__main__":
    main()
