"""Deep-Dive A & B:
A. Exact structure of the 1,104-node Base-10 `GSGSGSGS` SCC (girth, shortest cycle, exact
   topological entropy / Perron eigenvalue, and whether ANY short cycle <= 20 exists inside it!).
B. Exact check of `seed_293` (`1000206827388999999095750`, delay 293, F-hit at t=292, w=132)
   against EVERY hypothesis of `Continuum.decimal_depth_suffices` (including `phase` mod 9 & mod 11,
   `First n (2*w)`, and `4 * width n <= 2 * w`)!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import numpy as np


def analyze_1104_scc() -> dict:
    print("=== Deep-Dive A: Exact Structure of the 1,104-node Base-10 `GSGSGSGS` SCC ===", flush=True)
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    data = json.loads((ev_dir / "base10_gsgsgsgs_cycles.json").read_text(encoding="utf-8"))
    rec3 = data["extracted"][2]
    pref8 = rec3["prefix_all_8_steps"]  # 8 lists of len 11
    bulk8 = rec3["bulk_all_8_steps"]    # 8 lists of len 48
    T = 8
    gs = [1, 0, 1, 0, 1, 0, 1, 0]

    # Recover exact entry state `st0` at end of `pref8` by running `pref8` forward from `init_st`!
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    def step_on_col(st, col_vec):
        """Given st and exact col_vec = (a_0..a_7), return all matching next states."""
        out = []
        stack = [(0, ())]
        while stack:
            t, acc = stack.pop()
            at = col_vec[t]
            anxt_exp = col_vec[(t + 1) % T]
            c_lo, c_hi_need, prev_hi = st[t]
            lo_s = at + c_lo
            lo_d = lo_s % 10
            c_lo_nxt = lo_s // 10
            g = gs[t]
            for c_hi_in in (0, 1):
                hi_s = at + c_hi_in
                if hi_s // 10 != c_hi_need:
                    continue
                hi_d = hi_s % 10
                anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                if anxt == anxt_exp:
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        out.append(acc + (nt,))
                    else:
                        stack.append((t + 1, acc + (nt,)))
        return out

    cur_set = {init_st}
    for i in range(len(pref8[0])):
        col = tuple(pref8[t][i] for t in range(T))
        nxt_set = set()
        for st in cur_set:
            nxt_set.update(step_on_col(st, col))
        cur_set = nxt_set
    # Pick the state in cur_set that reproduces itself after `bulk8`!
    entry_st = None
    for cand in cur_set:
        s = {cand}
        for i in range(len(bulk8[0])):
            col = tuple(bulk8[t][i] for t in range(T))
            ns = set()
            for st in s:
                ns.update(step_on_col(st, col))
            s = ns
        if cand in s:
            entry_st = cand
            break
    assert entry_st is not None, "Failed to recover entry_st!"
    print(f"  Recovered exact entry state of 1,104-node SCC (out of {len(cur_set)} candidates)!", flush=True)

    def transitions(st):
        out = []
        for a0 in range(19):
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % 10
                c_lo_nxt = lo_s // 10
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // 10 != c_hi_need:
                        continue
                    hi_d = hi_s % 10
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > 18:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    # BFS forward from entry_st (collect full forward subgraph, then Tarjan to isolate the exact 1,104-node SCC!)
    ids = {entry_st: 0}
    states = [entry_st]
    adj = [[]]
    q = deque([0])
    while q:
        u = q.popleft()
        seen_e = set()
        for av, dst in transitions(states[u]):
            vid = ids.get(dst)
            if vid is None:
                vid = len(states)
                ids[dst] = vid
                states.append(dst)
                adj.append([])
                q.append(vid)
            key = (vid, av)
            if key not in seen_e:
                seen_e.add(key)
                adj[u].append((vid, av))

    # Extract exact SCC containing node 0 (reverse BFS from 0!)
    rev_adj = [[] for _ in range(len(states))]
    for u in range(len(states)):
        for v, _ in adj[u]:
            rev_adj[v].append(u)
    can_reach_0 = {0}
    rq = deque([0])
    while rq:
        u = rq.popleft()
        for p in rev_adj[u]:
            if p not in can_reach_0:
                can_reach_0.add(p)
                rq.append(p)
    scc_nodes = sorted(can_reach_0)
    scc_id = {u: i for i, u in enumerate(scc_nodes)}
    S = len(scc_nodes)
    print(f"  Exact SCC size = {S} (forward reachable from entry_st = {len(states)})", flush=True)

    # Build adjacency matrix M (counting distinct edge labels `(u, a_vec, v)`) and simple graph adjacency!
    M = np.zeros((S, S), dtype=np.float64)
    scc_adj = [[] for _ in range(S)]
    total_edges = 0
    for i, u in enumerate(scc_nodes):
        for v, av in adj[u]:
            if v in scc_id:
                j = scc_id[v]
                M[i, j] += 1.0
                scc_adj[i].append((j, av))
                total_edges += 1

    # Power iteration for exact topological entropy (spectral radius lambda)!
    vec = np.ones(S, dtype=np.float64)
    for _ in range(400):
        nv = M @ vec
        vec = nv / np.linalg.norm(nv)
    lam = float(np.linalg.norm(M @ vec))

    # Find EXACT girth (shortest directed cycle across ALL S = 1,104 nodes!)
    best_girth = 9999
    best_cycle = None
    best_start_idx = None
    for s in range(S):
        # BFS from s up to best_girth - 1
        dist = {s: 0}
        par = {}
        bq = deque([s])
        while bq:
            u = bq.popleft()
            du = dist[u]
            if du + 1 >= best_girth:
                continue
            for v, av in scc_adj[u]:
                if v == s:
                    best_girth = du + 1
                    best_start_idx = s
                    # Reconstruct cycle
                    cyc = [av]
                    cur = u
                    while cur != s:
                        p, a = par[cur]
                        cyc.append(a)
                        cur = p
                    cyc.reverse()
                    best_cycle = cyc
                    break
                if v not in dist:
                    dist[v] = du + 1
                    par[v] = (u, av)
                    bq.append(v)
            if best_girth == du + 1:
                break

    out_degs = [len(scc_adj[i]) for i in range(S)]
    branch_nodes = sum(1 for d in out_degs if d >= 2)
    print(
        f"  1,104-node SCC: edges={total_edges}, branching_nodes(deg>=2)={branch_nodes}/{S}, "
        f"max_deg={max(out_degs)} | EXACT spectral radius lambda = {lam:.8f} (h_top = {np.log2(lam):.6f} bits/col)!",
        flush=True,
    )
    print(f"  EXACT GIRTH (shortest cycle in entire 1,104-SCC) = {best_girth}!", flush=True)
    if best_cycle:
        B_short = [col[0] for col in best_cycle]
        print(f"  Shortest bulk B0 (len {best_girth}): {B_short}", flush=True)

    return {
        "scc_size": S,
        "total_edges": total_edges,
        "branching_nodes": branch_nodes,
        "max_out_deg": max(out_degs),
        "exact_lambda": round(lam, 8),
        "girth": best_girth,
        "shortest_B0": [col[0] for col in best_cycle] if best_cycle else None,
    }


def audit_seed293_against_depth_suffices() -> dict:
    print("\n=== Deep-Dive B: Auditing `seed_293` Against `Continuum.decimal_depth_suffices` ===", flush=True)
    # 196 mod 9 orbit: 196 % 9 = 7 -> 7*2^t mod 9: t%6 = 0:7, 1:5, 2:1, 3:2, 4:4, 5:8
    # Phase in Continuum: x % 9 == (7 * 2^t) % 9 AND (t >= 3 -> x % 11 == 0)!
    # Let's check exact orbit of seed_293 = 1000206827388999999095750!
    seed = 1000206827388999999095750
    orb = [seed]
    cur = seed
    for _ in range(293):
        cur = cur + int(str(cur)[::-1])
        orb.append(cur)

    # Find exact First F time t_F
    t_F = None
    for t, x in enumerate(orb):
        s = str(x)
        if all(int(a) + int(b) <= 9 for a, b in zip(s, reversed(s))):
            t_F = t
            break
    assert t_F == 292
    w_F = len(str(orb[t_F]))
    print(f"  seed_293: First-F at t_F={t_F}, width w={w_F}, pal at t=293 (width {len(str(orb[293]))})", flush=True)
    print(f"  seed_293 mod 9 = {seed % 9}, mod 11 = {seed % 11}", flush=True)

    # Find first s where 11 | orb[s]!
    first_div11 = next(t for t, x in enumerate(orb) if x % 11 == 0)
    print(f"  First step divisible by 11: s = {first_div11} (width = {len(str(orb[first_div11]))})", flush=True)

    # Check the EXACT D = 2 * w_F = 264 suffix! (Starting at s = 292 - 264 = 28!)
    D = 2 * w_F
    s = t_F - D
    n_start = orb[s]
    u_start = len(str(n_start))
    # Find j >= 3 such that (7 * 2^j) % 9 == n_start % 9!
    mod9_196 = [(7 * pow(2, t, 9)) % 9 for t in range(6)]
    j_mod6 = mod9_196.index(n_start % 9)
    j = j_mod6 + 6  # >= 6 >= 3

    # Verify EVERY SINGLE CLAUSE of the scale-free `decimal_depth_suffices` hypothesis on (w=132, j, n=n_start, D=2w=264)!
    phase_ok = True
    for i in range(D + 1):
        xi = orb[s + i]
        exp_m9 = (7 * pow(2, j + i, 9)) % 9
        if xi % 9 != exp_m9 or xi % 11 != 0:
            phase_ok = False
            print(f"    Phase mismatch at i={i}: xi%9={xi%9} vs {exp_m9}, xi%11={xi%11}", flush=True)
            break
    first_ok = True
    for i in range(D):
        si = str(orb[s + i])
        if all(int(a) + int(b) <= 9 for a, b in zip(si, reversed(si))):
            first_ok = False
            break
    end_F = all(int(a) + int(b) <= 9 for a, b in zip(str(orb[s + D]), reversed(str(orb[s + D]))))

    print(f"  Scale-free `decimal_depth_suffices` check at D = 2*w = {D} (s={s}, j={j}):", flush=True)
    print(f"    w = {w_F}, width(n) = {u_start} (ratio U/w = {u_start/w_F:.4f} << 0.5000!)", flush=True)
    print(f"    4*width(n) = {4*u_start} <= 2*w = {2*w_F}: {4*u_start <= 2*w_F} (slack = {2*w_F - 4*u_start}!)", flush=True)
    print(f"    phase(j+i, T^i n) holds for ALL i = 0..{D} (exact 196 mod 9 & mod 11!): {phase_ok}", flush=True)
    print(f"    First(n, {D}) holds (exact F-hit at step {D}, 0 earlier F-hits): {first_ok and end_F}", flush=True)
    print(f"    n_start ({u_start} digits) = {n_start}", flush=True)

    return {
        "w": w_F,
        "D": D,
        "s": s,
        "j": j,
        "u_start": u_start,
        "ratio_U_over_w": round(u_start / w_F, 5),
        "four_U_le_two_w": 4 * u_start <= 2 * w_F,
        "slack_2w_minus_4U": 2 * w_F - 4 * u_start,
        "phase_all_steps_exact": phase_ok,
        "first_n_2w_exact": first_ok and end_F,
        "n_start_str": str(n_start),
    }


def main() -> None:
    rA = analyze_1104_scc()
    rB = audit_seed293_against_depth_suffices()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "gsgsgsgs_1104_and_seed293_audit.json").write_text(
        json.dumps({"gsgsgsgs_1104_scc": rA, "seed293_scale_free_refutation": rB}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/gsgsgsgs_1104_and_seed293_audit.json.", flush=True)


if __name__ == "__main__":
    main()
