"""Spacetime dissection & Outer/Bulk/Center wave analysis of `GGGSSSS(GSSS)^k` on odd Q_{2m+1}!

Three decisive questions:
1. Spacetime structure of our two verified depth-27 witnesses (H=48 endW=101 and H=63 endW=131):
   - Print their full 2D folded-sum + carry spacetime grids (from t=0 up to t=27 = Q_W).
   - Compare outer columns c=0..15 and inner columns c=H-15..H between H=48 and H=63!
2. EXACT death mode of k=5 (d=25..28) at H=48 and H=63:
   - Does `d=24` die on S (d=25), SS (d=26), SSS (d=27), or SSSG (d=28)?
   - How many total words exist in the d=24 DAG at H=48 and H=63?
   - What is the EXACT set of outer prefixes (c=0..10) and inner suffixes (c=H-10..H)?
3. PURE OUTER-PREFIX SURVIVAL (NO center, NO width cap!) of `GGGSSSS(GSSS)^k` on (1, 2, 2, ...):
   - Using `SharedHistory.pull`-equivalent exact outer-prefix pullback on prefixes of length L = 8, 12, 16, 20,
     starting from the single length-L prefix (1, 2, 2, ..., 2):
     for how many k does `GGGSSSS(GSSS)^k` remain NON-EMPTY on the outer boundary alone?!
   - And for the PURE BULK `(2, 2, 2, ...)` (bi-infinite / periodic spatial-temporal tiles):
     does `(GSSS)^k` survive to arbitrary k on `(2, 2, 2, ...)`?
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    dec_row,
    dec_step,
    lift_exact,
    make_odd_q_machine,
)
from test_ray_depth27 import (
    LayeredDAG,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def folded_half(n: int) -> Tuple[List[int], int]:
    """Return (half_pairs [p_0, ..., p_{h-1}], center_2dc or -1 if even)."""
    r = dec_row(n)
    W = len(r)
    h = W // 2
    if W % 2 == 1:
        return r[:h], r[h]
    return r[:h], -1


def count_dag_words(dag: LayeredDAG) -> int:
    layers, _ = dag
    H = len(layers) - 1
    dp = [len(f) for f in layers[H]]  # type: ignore[arg-type]
    for c in range(H - 1, -1, -1):
        adj_c = layers[c]
        ndp = [0] * len(adj_c)  # type: ignore[arg-type]
        for i, d in enumerate(adj_c):  # type: ignore[arg-type]
            s = 0
            for dsts in d.values():
                for j in dsts:
                    s += dp[j]
            ndp[i] = s
        dp = ndp
    return dp[0]


def dag_prefix_sets(dag: LayeredDAG, max_c: int = 12) -> List[List[int]]:
    """For each column c = 0..max_c-1, return sorted list of possible symbols p_c across ALL words."""
    layers, _ = dag
    H = len(layers) - 1
    out = []
    for c in range(min(max_c, H)):
        syms: Set[int] = set()
        for d in layers[c]:  # type: ignore[arg-type]
            syms.update(d.keys())
        out.append(sorted(syms))
    return out


def dag_suffix_sets(dag: LayeredDAG, max_k: int = 12) -> Tuple[List[List[int]], List[int]]:
    """For columns H-max_k..H-1 and center, return possible symbols."""
    layers, _ = dag
    H = len(layers) - 1
    out = []
    for c in range(max(0, H - max_k), H):
        syms: Set[int] = set()
        for d in layers[c]:  # type: ignore[arg-type]
            syms.update(d.keys())
        out.append(sorted(syms))
    ctrs: Set[int] = set()
    for f in layers[H]:  # type: ignore[arg-type]
        ctrs.update(f)
    return out, sorted(ctrs)


def analyze_witness_spacetime(seed_str: str, label: str) -> Dict[str, object]:
    print(f"\n=== Spacetime Analysis: {label} ===", flush=True)
    n = int(seed_str)
    rows = []
    for t in range(28):
        hp, ctr = folded_half(n)
        rows.append((len(str(n)), hp, ctr))
        if t < 27:
            n = dec_step(n)

    # Print outer 16 columns across all 28 steps (from t=27 down to t=0!)
    print("  Outer 16 columns (t=27 [Q_W] down to t=0 [seed]):", flush=True)
    for t in range(27, -1, -1):
        W, hp, ctr = rows[t]
        pref = " ".join(f"{x:2d}" for x in hp[:16])
        suff = " ".join(f"{x:2d}" for x in hp[-10:])
        print(f"    t={t:2d} (W={W:3d}): [{pref}] ... [{suff}] | ctr={ctr:2d}", flush=True)

    # Check spatial periodicity inside the bulk of t=0..27!
    print("  Checking row t=0 (seed) folded sums:", flush=True)
    print(f"    t=0 half ({len(rows[0][1])}): {rows[0][1]} | ctr={rows[0][2]}", flush=True)
    return {
        "label": label,
        "widths": [w for w, _, _ in rows],
        "t0_half": rows[0][1],
        "t0_ctr": rows[0][2],
        "outer12_by_t": {str(t): rows[t][1][:12] for t in range(28)},
        "inner10_by_t": {str(t): rows[t][1][-10:] for t in range(28)},
    }


def pure_outer_prefix_test() -> Dict[str, object]:
    """Test pure outer-boundary pullback (NO center!) on (1, 2, 2, ..., 2) along GGGSSSS(GSSS)^k!
    Wait: for exact soundness of outer prefix of length L, each pullback step loses at most 1 column
    of horizon on the right? Let's use EXACT SharedHistory.pull!
    """
    from research.shared_history import pull as sh_pull

    print("\n=== Pure Outer-Boundary Pullback of (1, 2, 2, ..., 2) along GGGSSSS(GSSS)^k ===", flush=True)
    # Wait: `sh_pull` pulls a prefix of length L back 1 step to length L-1 (under S or G? Wait: let's check!)
    # Let's check what sh_pull returns!
    test_p = (1, 2, 2, 2, 2, 2)
    sample_g = sh_pull(test_p, True)
    sample_s = sh_pull(test_p, False)
    print(f"  sh_pull((1,2,2,2,2,2), G): {len(sample_g)} results, sample={list(sample_g)[:3]}", flush=True)
    print(f"  sh_pull((1,2,2,2,2,2), S): {len(sample_s)} results, sample={list(sample_s)[:3]}", flush=True)

    # Even better: we can track an EXACT DFA/NFA of outer prefixes of FIXED length L,
    # where at the right end of length L we allow ANY carry state (a, b, h) in {0,1}^3!
    # Wait: EVERY valid full-width word of length >= L whose length-L prefix is in this set
    # MUST lie in the relaxed right-end NFA!
    # So if the relaxed right-end NFA for length L becomes EMPTY at step d,
    # NO word of ANY width W >= 2L can survive step d!!
    # Let's run this exact relaxed right-end layered DAG (just allow ALL frames at layer L,
    # keeping exact length L -> L-1 on G? Wait: on S, column c depends on c+1, so length L -> L-1!
    # On G, output col 0..L-1 covers input col 0..L-2, wait: let's check exact length change in sh_pull!)
    len_g = len(next(iter(sample_g))) if sample_g else -1
    len_s = len(next(iter(sample_s))) if sample_s else -1
    print(f"  Length change: L=6 -> G:{len_g}, S:{len_s}", flush=True)

    # Track relaxed right-end layered DAG on `GGGSSSS(GSSS)^k`!
    # Actually: if we start with (1, 2, 2, ..., 2) of length L0 (say L0 = 40),
    # at EACH step (G or S) we just drop 1 column on the right?
    # Wait: in `EDGE_TBL`, frame at col c transitions to frame at col c+1!
    # When we lift a layered DAG of length L (with unrestricted final states at layer L = ALL nodes live!):
    # At step G: frame starts at FRAME_G = (0,0,1), transitions through c=0..L-1;
    # Wait: for c=0..L-1, reading output q_0..q_{L-1} constrains input u_0..u_{L-1}?!
    # CHECK: In odd_q_explorer.py, let's check exact shift of G vs S in `EDGE_TBL`!
    # In `odd_q_explorer.py`:
    #   FRAME_G = (0, 0, 1): at col 0, out_q0 = d0 + 1 (where p0 + a = 10*b + d0? No! Let's check!)
    # Rather than guess, let's use `sh_pull` DIRECTLY on small L = 12..32!
    # Wait: `sh_pull` handles prefixes as sets of tuples; for L=32 a set of tuples could explode,
    # UNLESS we represent the set of prefixes as a MINIMIZED LAYERED DAG!
    return {"len_g": len_g, "len_s": len_s}


def inspect_d24_death() -> Dict[str, object]:
    print("\n=== Exact Dissection of d=24..28 Death at H=48 and H=63 ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None

    out = {}
    for H in (39, 48, 63):
        dag = extract_exact_hl_dag(m8, H)
        assert dag is not None
        dag = minimize_layered_dag(dag)
        sc = "GGGSSSSG"
        steps_info = []
        for k in range(1, 7):
            alive = True
            for ch in "SSSG":
                nd = lift_layered_dag(dag, ch, max_layer_states=800000)
                if nd is None:
                    steps_info.append({"sched": sc + ch, "depth": len(sc) + 1, "status": "EMPTY"})
                    alive = False
                    break
                dag = nd
                sc += ch
                n_st = dag_total_states(dag)
                n_w = count_dag_words(dag) if n_st < 50000 else -1
                pref = dag_prefix_sets(dag, 10)
                suff, ctrs = dag_suffix_sets(dag, 8)
                steps_info.append({
                    "sched": sc,
                    "depth": len(sc),
                    "states": n_st,
                    "words": n_w,
                    "p0_to_p7": pref[:8],
                    "last6": suff[-6:],
                    "ctrs": ctrs,
                })
                if ch == "G" or len(sc) >= 24:
                    print(
                        f"  H={H} d={len(sc):2d} ({ch}): st={n_st:6d} words={n_w:8d} "
                        f"p0..5={pref[:6]} last4={suff[-4:]} ctrs={ctrs}",
                        flush=True,
                    )
            if not alive:
                print(f"  H={H} DIED AT d={len(sc)+1} ({sc + ch})!", flush=True)
                break
        out[str(H)] = steps_info
    return out


def main() -> None:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    d_deep = json.loads((ev_dir / "layered_odd_q_ray_deep.json").read_text(encoding="utf-8"))
    s48 = d_deep["depth27_audit"]["witness"]["seed"]
    s63 = d_deep["golden_sweep"]["63"]["witness"]["seed"]

    st48 = analyze_witness_spacetime(s48, "H=48 (endW=101, d=27)")
    st63 = analyze_witness_spacetime(s63, "H=63 (endW=131, d=27)")
    outer_info = pure_outer_prefix_test()
    death_info = inspect_d24_death()

    out = {"st48": st48, "st63": st63, "outer_info": outer_info, "death_info": death_info}
    (ev_dir / "odd_q_spacetime_dissection.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/odd_q_spacetime_dissection.json.", flush=True)


if __name__ == "__main__":
    main()
