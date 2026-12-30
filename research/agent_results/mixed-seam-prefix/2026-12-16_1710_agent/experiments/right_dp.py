"""Fast O(1)-per-candidate DP for exact right-end suffix survival tree V[L][p].

Computes V[L][p] for p in {0, 1, 2, 3} (and p+4 by complement 18-x):
the exact set of length-L suffixes that can survive L-1 frames starting from
phase p and land in allowed_X((p+L-1)%8), under ALL possible left carries.

Because every length-L suffix of ANY 24b-frame witness (for ANY n >= max(2, L)
and ANY b >= 1) MUST belong to V[L][0], this gives a 100% sound, exponentially
tighter exact pruning filter!

Furthermore, we can ALSO enforce that `s` is compatible with the exact 2-letter
port_law(t) at every step (still 100% exact for all perpetual mixed-seam orbits!).
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import CYCLE, C0, cap, complement, exposed, requirement

I0 = [9] + C0 + [9] + complement(C0)

def allowed_X(t):
    flip = 1 if (t % 8) >= 4 else 0
    j = t % 4
    base = {0: (3, 7), 1: (0,), 2: (3, 7), 3: (5,)}[j]
    return {18 - x if flip else x for x in base}

def comp_tuple(t):
    return tuple(18 - x for x in t)

# Precompute requirement and mid_hi for phases 0..7
REQ = [requirement(t) for t in range(8)]
MID_HI = [int(CYCLE[t][2][0] > 9) for t in range(8)]

def suffix_frame_step_fast(s, p):
    """Exact set of next (m-1)-suffixes from length-m suffix s at phase p."""
    h, target, bit = REQ[p]
    if s[-1] == 9 or int(s[-1] > 9) != h:
        return ()
    mid_hi = MID_HI[p]
    m = len(s)
    exp_last = s[-1] + 10 if s[-1] < 9 else s[-1] - 10
    f_choices = (0, 1) if s[0] == 9 else (0,)
    out = set()

    # Inline scan/codes/stay for speed
    # Backward scan of s with hi=0
    b_arr = [0] * m
    cb = 0
    for i in range(m - 1, -1, -1):
        x = s[i]
        if x != 9:
            cb = 1 if x > 9 else 0
        b_arr[i] = cb

    for f_in in f_choices:
        # Forward scan of s with f_in
        u_arr = [0] * m
        v_arr = [0] * m
        cf = f_in
        for i in range(m):
            x = s[i]
            if x != 9:
                cf = 1 if x > 9 else 0
            cb = b_arr[i]
            u_arr[i] = x + cf - 10 * cb
            v_arr[i] = x + cb - 10 * cf

        # q_s of length m
        q_s = [u_arr[i] + v_arr[i + 1] for i in range(m - 1)]
        q_s.append(exp_last)

        # Backward stay scan of q_s with hi=h
        H_arr = [0] * m
        ch = h
        for i in range(m - 1, -1, -1):
            x = q_s[i]
            if x != 9:
                ch = 1 if x > 9 else 0
            H_arr[i] = ch

        for F_in in (0, 1):
            # Forward stay scan + emit b_s
            b_s = [0] * m
            cf_s = F_in
            for i in range(m):
                a_in = cf_s
                x = q_s[i]
                if x != 9:
                    cf_s = 1 if x > 9 else 0
                b_in = H_arr[i + 1] if i + 1 < m else h
                b_s[i] = 2 * x + a_in + b_in - 10 * (cf_s + H_arr[i])

            # Second growth backward scan on b_s with hi=mid_hi
            b2_arr = [0] * m
            cb2 = mid_hi
            for i in range(m - 1, -1, -1):
                x = b_s[i]
                if x != 9:
                    cb2 = 1 if x > 9 else 0
                b2_arr[i] = cb2

            f2_choices = (0, 1) if b_s[0] == 9 else (0,)
            for f2_in in f2_choices:
                u2_arr = [0] * m
                v2_arr = [0] * m
                cf2 = f2_in
                for i in range(m):
                    x = b_s[i]
                    if x != 9:
                        cf2 = 1 if x > 9 else 0
                    cb2 = b2_arr[i]
                    u2_arr[i] = x + cf2 - 10 * cb2
                    v2_arr[i] = x + cb2 - 10 * cf2

                if u2_arr[m - 1] != target:
                    continue

                # z_s of length m - 1
                z_s = [u2_arr[i] + v2_arr[i + 1] for i in range(m - 1)]
                m1 = m - 1

                # Backward stay scan of z_s with hi=1-bit
                hi2 = 1 - bit
                H2_arr = [0] * m1
                ch2 = hi2
                for i in range(m1 - 1, -1, -1):
                    x = z_s[i]
                    if x != 9:
                        ch2 = 1 if x > 9 else 0
                    H2_arr[i] = ch2

                for F2_in in (0, 1):
                    # Forward stay scan + emit nxt_s
                    nxt_s = [0] * m1
                    cf3 = F2_in
                    for i in range(m1):
                        a_in = cf3
                        x = z_s[i]
                        if x != 9:
                            cf3 = 1 if x > 9 else 0
                        b_in = H2_arr[i + 1] if i + 1 < m1 else hi2
                        nxt_s[i] = 2 * x + a_in + b_in - 10 * (cf3 + H2_arr[i])
                    if cf3 != bit:
                        continue
                    out.add(tuple(nxt_s))
    return out


def verify_fast_matches_reference():
    """Verify suffix_frame_step_fast matches slow reference suffix_frame_step."""
    from right_tree import suffix_frame_step
    import random
    rng = random.Random(42)
    for p in range(8):
        h = REQ[p][0]
        for m in (2, 3, 4, 5):
            for _ in range(80):
                last = rng.choice([x for x in range(19) if x != 9 and int(x > 9) == h])
                s = tuple(rng.randrange(19) for _ in range(m - 1)) + (last,)
                r1 = set(suffix_frame_step_fast(s, p))
                r2 = suffix_frame_step(s, p)
                assert r1 == r2, f"Mismatch at p={p}, s={s}: {r1} != {r2}"
    print("Fast step equivalence check: PASS (2560 random cases)")


def build_dp(max_L=11):
    # V[p] for p in 0..3; V[p+4] = complement of V[p]
    V = {p: {(x,) for x in allowed_X(p)} for p in range(4)}
    stats = {1: {"counts": [len(V[p]) for p in range(4)], "branch_factors": [len(V[p]) for p in range(4)], "elapsed_sec": 0.0}}
    print(f"L=1: counts={[len(V[p]) for p in range(4)]}", flush=True)

    for L in range(2, max_L + 1):
        t0 = time.time()
        # Full lookup tables for next phase (including p=4 as complement of p=0)
        V_full = {p: V[p] for p in range(4)}
        V_full[4] = {comp_tuple(x) for x in V[0]}
        V_next = {}
        for p in range(4):
            target_set = V_full[p + 1]
            cur = set()
            for s_prev in V[p]:
                for d in range(19):
                    s = (d,) + s_prev
                    nxts = suffix_frame_step_fast(s, p)
                    if nxts and not nxts.isdisjoint(target_set):
                        cur.add(s)
            V_next[p] = cur
        V = V_next
        dt = time.time() - t0
        counts = [len(V[p]) for p in range(4)]
        ratios = [round(counts[p] / stats[L - 1]["counts"][p], 3) for p in range(4)]
        # Verify the periodic wave suffix I0[-L:] is present in V[0]!
        wave_suf = tuple((I0 * 3)[-L:])
        assert wave_suf in V[0], f"BUG: wave suffix {wave_suf} missing at L={L}!"
        stats[L] = {"counts": counts, "branch_factors": ratios, "elapsed_sec": round(dt, 3)}
        print(
            f"L={L:2d}: |V[0..3]|={counts} branch={ratios} "
            f"frac0={counts[0]/(19**L):.3e} [{dt:.2f}s]",
            flush=True,
        )
    return stats, V


if __name__ == "__main__":
    verify_fast_matches_reference()
    max_L = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    stats, V = build_dp(max_L=max_L)
    out_dir = Path(__file__).resolve().parent.parent / "evidence"
    (out_dir / f"right_dp_L{max_L}.json").write_text(json.dumps(stats, indent=2), encoding="utf-8")
    # Also save V[0] if small enough for downstream search
    if len(V[0]) <= 200000:
        ckpt_dir = Path(__file__).resolve().parent.parent / "checkpoints"
        (ckpt_dir / f"V0_L{max_L}.json").write_text(
            json.dumps([list(x) for x in sorted(V[0])]), encoding="utf-8"
        )
        print(f"Saved V0_L{max_L}.json ({len(V[0])} suffixes)")
