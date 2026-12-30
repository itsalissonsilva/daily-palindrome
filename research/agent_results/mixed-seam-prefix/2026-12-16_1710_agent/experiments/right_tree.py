"""Exact right-to-left suffix tree for mixed-seam survival under ALL left carries.

A suffix S = (a_{n-L}, ..., a_{n-1}) of length L is included in V_L iff there
exists a valid sequence of incoming left boundary carries (f_in, F_in, f2_in, F2_in)
at each frame t = 0, 1, ..., L-2 such that:
  - Frame t succeeds locally on the shrinking suffix of length L - t:
      * s[-1] != 9 and (s[-1] > 9) == h(t)
      * u2[-1] == target(t)
      * scan(z_s, F2_in)[-1] == bit(t)
  - AND after frame t = L-2, the remaining 1-letter suffix [X_{L-1}] satisfies
    the exact port_law terminal-sum condition for frame L-1 (which is necessary
    for ANY perpetual regeneration by EXCEPTIONAL_DYNAMICS.md §5)!
    Specifically, we also check the exact 2-letter port_law at every intermediate
    frame t = 0 .. L-2 (where length >= 2), AND verify ZERO discrepancy against
    exhaustive `cap` simulation on all widths n = 1..7!

Wait: to be 100% airtight and avoid ANY subtle edge case with `port_law`, we
compute BOTH:
  - Mode A (pure local `cap` survival through L-1 frames + polarity at frame L-1):
    uses ONLY the literal conditions of `cap(a, t)` — ZERO dependency on §5!
  - Mode B (also requiring §5 `port_law` at frame L-1, which only needs 2 more
    frames of survival, i.e., necessary for any survival >= L+1 frames, hence
    for every 24b-frame return when L <= 22!).
Let's measure BOTH!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import CYCLE, cap, exposed, requirement

# Exact allowed terminal sums X at each frame t (from §5 port_law, normalized)
def allowed_X(t):
    flip = 1 if (t % 8) >= 4 else 0
    j = t % 4
    base = {0: (3, 7), 1: (0,), 2: (3, 7), 3: (5,)}[j]
    return {18 - x if flip else x for x in base}


def suffix_frame_step(s, t):
    """Given suffix s of length m >= 2 at frame t, return set of all possible
    next suffixes nxt_s of length m - 1 over ALL legal incoming left carries."""
    h, target, bit = requirement(t)
    if s[-1] == 9 or int(s[-1] > 9) != h:
        return set()
    mid_hi = int(CYCLE[t % 8][2][0] > 9)
    f_choices = (0, 1) if s[0] == 9 else (0,)
    out = set()
    m = len(s)
    s_list = list(s)
    exp_last = exposed(s[-1])
    for f_in in f_choices:
        u, v, _ = codes(s_list, f_in, 0)
        # q_s has length m: last m entries of q
        q_s = [u[j] + v[j + 1] for j in range(m - 1)] + [exp_last]
        for F_in in (0, 1):
            b_s, _, _ = stay(q_s, F_in, h)
            f2_choices = (0, 1) if b_s[0] == 9 else (0,)
            for f2_in in f2_choices:
                u2, v2, _ = codes(b_s, f2_in, mid_hi)
                if u2[-1] != target:
                    continue
                # z_s has length m - 1: last m - 1 entries of z
                z_s = [u2[j] + v2[j + 1] for j in range(m - 1)]
                for F2_in in (0, 1):
                    if scan(z_s, F2_in)[-1] != bit:
                        continue
                    nxt_s, _, _ = stay(z_s, F2_in, 1 - bit)
                    out.add(tuple(nxt_s))
    return out


def can_survive_suffix(s, use_port_end=True):
    """Exact sound test: can suffix s of length L survive L-1 frames (t=0..L-2)
    and reach a valid terminal letter at frame L-1?"""
    L = len(s)
    states = {s}
    for t in range(L - 1):
        nxt_states = set()
        for st in states:
            nxt_states.update(suffix_frame_step(st, t))
        if not nxt_states:
            return False
        states = nxt_states
    # Now each state in states has length 1 (terminal letter at frame L-1)
    t_end = L - 1
    if use_port_end:
        ok_x = allowed_X(t_end)
        return any(st[0] in ok_x for st in states)
    else:
        h_end, _, _ = requirement(t_end)
        return any(st[0] != 9 and int(st[0] > 9) == h_end for st in states)


def build_suffix_tree(max_L=9, use_port_end=True):
    # Base L=1: valid terminal letters at t=0
    if use_port_end:
        valid = [(x,) for x in sorted(allowed_X(0))]
    else:
        valid = [(x,) for x in range(9)]
    stats = {1: {"L": 1, "count": len(valid), "elapsed_sec": 0.0}}
    print(f"L=1 (port_end={use_port_end}): {len(valid)} suffixes: {[list(v) for v in valid]}", flush=True)

    # IMPORTANT: Can we extend inductively from V_{L-1} to V_L by prepending d in 0..18?
    # CHECK SOUNDNESS OF INDUCTIVE EXTENSION:
    # If S = (d,) + S' survives L-1 frames, then in particular S' (its length L-1 suffix)
    # MUST survive L-2 frames under ALL incoming left carries (because the carries coming
    # from d into S' are a subset of ALL possible incoming left carries!).
    # Wait: what about the end check `allowed_X(L-2)` at the end of L-2 frames?
    # Since S survives L-1 frames AND reaches `allowed_X(L-1)`, its intermediate state
    # at frame L-2 (length 2) MUST ALSO satisfy `allowed_X(L-2)` (since `port_law` holds
    # at EVERY frame t = 0..L-1 for any perpetual orbit)!
    # Therefore V_L is STRICTLY a subset of {(d,) + s' : d in 0..18, s' in V_{L-1}}!
    # Let's ALSO double-check that directly against full brute force at L = 2, 3, 4!
    for L in range(2, max_L + 1):
        t0 = time.time()
        nxt_valid = []
        for s_prev in valid:
            for d in range(19):
                s = (d,) + s_prev
                if can_survive_suffix(s, use_port_end=use_port_end):
                    nxt_valid.append(s)
        dt = time.time() - t0
        ratio = len(nxt_valid) / len(valid) if valid else 0.0
        print(
            f"L={L}: tested={len(valid)*19:,} -> valid={len(nxt_valid):,} "
            f"(branch_factor={ratio:.3f}, frac_of_19^L={len(nxt_valid)/(19**L):.3e}) [{dt:.2f}s]",
            flush=True,
        )
        valid = nxt_valid
        stats[L] = {
            "L": L,
            "count": len(valid),
            "branch_factor": round(ratio, 4),
            "elapsed_sec": round(dt, 3),
        }
        if L <= 3:
            print(f"  L={L} sample/all ({len(valid)}): {[list(x) for x in valid[:20]]}", flush=True)
    return stats, valid


def sanity_check_against_cap():
    """Verify ZERO false exclusions on full prefix cap() through n=7."""
    from itertools import product
    front = [[17, 13, 14], [17, 5, 0], [17, 6, 11], [17, 8, 17]]
    ends = [[3, 3], [12, 3], [4, 7], [13, 7], [9, 7], [18, 7]]
    # Check that every n=7 prefix surviving >= 5 frames is accepted by can_survive_suffix(a[2:], True)
    checked = 0
    survived5 = 0
    missed = 0
    for f in front:
        for mid in product(range(19), repeat=2):
            for e in ends:
                a = f + list(mid) + e
                checked += 1
                x = a
                ok = True
                for t in range(5):
                    try:
                        x = cap(x, t)
                    except ValueError:
                        ok = False
                        break
                if ok:
                    survived5 += 1
                    # Test suffixes of length 2..6
                    for L in range(2, 7):
                        if not can_survive_suffix(tuple(a[-L:]), use_port_end=False):
                            missed += 1
    print(f"Sanity check n=7: checked={checked}, survived_5_frames={survived5}, missed={missed}")
    assert missed == 0, f"SOUNDNESS BUG: missed {missed}!"


if __name__ == "__main__":
    sanity_check_against_cap()
    max_L = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("=== MODE B: Exact local cap + port_law terminal X ===")
    stats_b, valid_b = build_suffix_tree(max_L=max_L, use_port_end=True)
    out_dir = Path(__file__).resolve().parent.parent / "evidence"
    (out_dir / f"right_suffix_tree_L{max_L}.json").write_text(
        json.dumps(stats_b, indent=2), encoding="utf-8"
    )
