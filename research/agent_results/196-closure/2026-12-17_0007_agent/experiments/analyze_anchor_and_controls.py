"""First Concrete Test & Control Anatomy (§2–§3 of 196_CLOSURE_AGENT_BRIEF.md):
Inspect and compare the exact mirror-sum rows, growth codes u_j = p_j + f_j - 10*b_j,
exceptional symbols {-1, 10}, endpoint-test carry layers m, zero-run structure,
and ordered ancestry across:
  1. Real 196 anchor at t = 2115 (882 digits) -> 2118 -> 2121 ...
  2. Substitute 1 (spectral_twins.comparison): 882 digits, matches width/mod99/outer/S/Q at 2115,2116 -> Free at 2117
  3. Substitute 2 (spectral_twins.matching_prefix): 882 digits, matches (12,11,9,2) through 2118 -> Free at 2119
  4. Delayed control seed 1000206827388999999095750 at checkpoints 287 (passes) and 291 (fails at 292)
  5. Real 196 at t = 3460 (first sum >= 10 at index 16!) and t = 4022 (shares 15 checkpoint transitions)
"""
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.first_depth import step, row
from research.spectral_twins import comparison, matching_prefix
from research.width_return import block, carry_word, endpoint

EV = Path(__file__).resolve().parent.parent / "evidence"


def growth_code(x):
    """Return unshifted growth code u_0..u_{w-1} (units-first) for a growth input x."""
    p = row(x)
    w = len(p)
    c = [0] * (w + 1)
    for i in range(w):
        c[i + 1] = (p[i] + c[i]) // 10
    assert c[w] == 1, f"Not a growth input! outer={p[0]}"
    # u_i = p_i + c_{i+1} - 10 * c_{w - i}
    u = [p[i] + c[i + 1] - 10 * c[w - i] for i in range(w)]
    # Verify post-growth row formula q_j = u_{j-1} + tau(u_j) with u_{-1} = u_w = 0
    tau = lambda v: 10 if v == -1 else (-1 if v == 10 else v)
    q_chk = [0 + tau(u[0])] + [u[j - 1] + tau(u[j]) for j in range(1, w)] + [u[w - 1] + 0]
    q_real = list(row(step(x)))
    if q_chk != q_real:
        diffs = [(i, q_chk[i], q_real[i], u[i-1] if i > 0 else 0, u[i] if i < w else 0, p[i] if i < w else -1) for i in range(len(q_real)) if q_chk[i] != q_real[i]]
        raise AssertionError(f"Mismatch w={w}: first diffs={diffs[:5]}")
    return u, c


def analyze_checkpoint(label, x):
    p = row(x)
    w = len(p)
    u, c = growth_code(x)
    z, masks = block(x)
    k = len(masks)
    ok, m = endpoint(x, z, k)
    u_half = u[: (w + 1) // 2]
    p_half = p[: (w + 1) // 2]
    # Max run of zeros, max run of < 10, max run of 9s in p_half
    def max_run(seq, pred):
        best = cur = 0
        for v in seq:
            if pred(v):
                cur += 1
                if cur > best:
                    best = cur
            else:
                cur = 0
        return best

    # Also inspect post-growth row q and each stay row's carry counts & first carry index
    y = step(x)
    stay_info = []
    cur_y = y
    for i in range(k):
        ry = row(cur_y)
        ge10 = [idx for idx, v in enumerate(ry[: (len(ry) + 1) // 2]) if v >= 10]
        cw = carry_word(cur_y)
        stay_info.append({
            "stay_idx": i,
            "outer": ry[0],
            "max_sum": max(ry),
            "n_ge10_half": len(ge10),
            "first_ge10": ge10[0] if ge10 else None,
            "n_carries_total": str(cw).count("1"),
            "max_lt10_run_half": max_run(ry[: (len(ry) + 1) // 2], lambda v: v < 10),
        })
        cur_y = step(cur_y)

    # Check next checkpoint z growth code too!
    uz, _ = growth_code(z)
    z2, masks2 = block(z)
    ok2, _ = endpoint(z, z2, len(masks2))

    info = {
        "label": label,
        "width": w,
        "mod99": x % 99,
        "p_prefix16": p[:16],
        "u_prefix16": u[:16],
        "u_counts": dict(sorted(Counter(u).items())),
        "n_exceptional_u": sum(1 for v in u if v in (-1, 10)),
        "p_max_zero_run_half": max_run(p_half, lambda v: v == 0),
        "p_max_lt10_run_half": max_run(p_half, lambda v: v < 10),
        "p_n_ge10_half": sum(1 for v in p_half if v >= 10),
        "p_n_9_half": sum(1 for v in p_half if v == 9),
        "u_max_zero_run_half": max_run(u_half, lambda v: v == 0),
        "k_stays": k,
        "block_safe": ok,
        "next_outer": row(z)[0],
        "next_k_stays": len(masks2),
        "next_block_safe": ok2,
        "z_prefix16": row(z)[:16],
        "uz_prefix16": uz[:16],
        "uz_n_exceptional": sum(1 for v in uz if v in (-1, 10)),
        "stays": stay_info,
    }
    return info


def main():
    # Compute real 196 orbit up to 4025
    x = 196
    orb = {0: x}
    for t in range(1, 4030):
        x = step(x)
        if t in (2115, 2118, 2121, 3458, 3459, 3460, 4022):
            orb[t] = x
    # Delayed seed 1000206827388999999095750
    d = 1000206827388999999095750
    d_orb = {0: d}
    for t in range(1, 295):
        d = step(d)
        if t in (287, 291, 292, 293):
            d_orb[t] = d

    sub1 = comparison()
    sub2 = matching_prefix()

    # Check which step before 3460 is the pre-growth checkpoint
    # Find last growth before 3460
    x_tmp = 196
    last_g = None
    for t in range(1, 3461):
        nx = step(x_tmp)
        if len(str(nx)) > len(str(x_tmp)):
            last_g = (t - 1, x_tmp)
        x_tmp = nx
    print(f"Real 196 step 3460: width={len(str(orb[3460]))}, last checkpoint before 3460 is t={last_g[0]} (w={len(str(last_g[1]))})")

    cases = [
        ("196_t2115", orb[2115]),
        ("196_t2118", orb[2118]),
        ("sub1_spectral_twin", sub1),
        ("sub2_matching_prefix", sub2),
        ("sub2_at_2118", step(step(step(sub2)))),
        ("delayed_t287", d_orb[287]),
        ("delayed_t291_FAIL", d_orb[291]),
        (f"196_cp_before_3460_t{last_g[0]}", last_g[1]),
        ("196_t4022", orb[4022]),
    ]

    results = []
    for label, val in cases:
        res = analyze_checkpoint(label, val)
        results.append(res)
        print(f"\n=== {label} (w={res['width']}, mod99={res['mod99']}, k={res['k_stays']}, safe={res['block_safe']}, next_safe={res['next_block_safe']}) ===")
        print(f"  p[:12] = {res['p_prefix16'][:12]}")
        print(f"  u[:12] = {res['u_prefix16'][:12]} | exc(-1,10)={res['n_exceptional_u']} | ge10_half={res['p_n_ge10_half']} | max0={res['p_max_zero_run_half']} | max<10={res['p_max_lt10_run_half']}")
        print(f"  z[:12] = {res['z_prefix16'][:12]} | uz_exc={res['uz_n_exceptional']}")
        for st in res["stays"]:
            print(f"    stay {st['stay_idx']}: outer={st['outer']:2d}, max={st['max_sum']:2d}, ge10_half={st['n_ge10_half']:3d}, first_ge10={st['first_ge10']}, carries={st['n_carries_total']:3d}, max<10={st['max_lt10_run_half']}")

    # Inspect step 3460 specifically
    r3460 = row(orb[3460])
    ge10_3460 = [i for i, v in enumerate(r3460[: (len(r3460) + 1) // 2]) if v >= 10]
    print(f"\n=== Real 196 at t=3460 (w={len(r3460)}) ===")
    print(f"  r3460[:24] = {r3460[:24]}")
    print(f"  first ge10 = {ge10_3460[0]}, total ge10_half = {len(ge10_3460)}, max={max(r3460)}")

    # Check maximum run of <10 across ALL steps t = 2115..4025 of real 196!
    x_cur = orb[2115]
    worst_first_ge10 = (0, 2115)
    worst_min_carries = (10**9, 2115)
    worst_min_exc_u = (10**9, 2115)
    worst_max_lt10_run = (0, 2115)
    for t in range(2115, 4026):
        rt = row(x_cur)
        hl = (len(rt) + 1) // 2
        rh = rt[:hl]
        fge = next((i for i, v in enumerate(rh) if v >= 10), None)
        if fge is not None and fge > worst_first_ge10[0]:
            worst_first_ge10 = (fge, t)
        nc = str(carry_word(x_cur)).count("1")
        if nc < worst_min_carries[0]:
            worst_min_carries = (nc, t)
        cur_r = best_r = 0
        for v in rh:
            if v < 10:
                cur_r += 1
                if cur_r > best_r:
                    best_r = cur_r
            else:
                cur_r = 0
        if best_r > worst_max_lt10_run[0]:
            worst_max_lt10_run = (best_r, t)
        nx = step(x_cur)
        if len(str(nx)) > len(str(x_cur)):
            ut, _ = growth_code(x_cur)
            ne = sum(1 for v in ut if v in (-1, 10))
            if ne < worst_min_exc_u[0]:
                worst_min_exc_u = (ne, t)
        x_cur = nx

    print(f"\n=== Real 196 extremes on t=2115..4025 ===")
    print(f"  worst first_ge10 = {worst_first_ge10}")
    print(f"  min carries      = {worst_min_carries}")
    print(f"  min exc(-1,10) u = {worst_min_exc_u}")
    print(f"  max <10 run half = {worst_max_lt10_run}")

    out = {
        "cases": results,
        "real_196_t3460_prefix24": r3460[:24],
        "real_196_extremes_2115_4025": {
            "worst_first_ge10": worst_first_ge10,
            "min_carries": worst_min_carries,
            "min_exc_u": worst_min_exc_u,
            "max_lt10_run_half": worst_max_lt10_run,
        },
    }
    (EV / "anchor_and_controls_anatomy.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/anchor_and_controls_anatomy.json")


if __name__ == "__main__":
    main()
