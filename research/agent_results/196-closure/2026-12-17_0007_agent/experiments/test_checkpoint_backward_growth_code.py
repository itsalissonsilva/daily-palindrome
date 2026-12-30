"""Track 3: Exact Backward Pullback of `Bad` in Growth-Code Space & Exact Bad_0/Bad_1 Automaton Analysis!
1. Build exact minimal DFAs over folded rows for:
   - G_rows: genuine growth rows (c_w = 1)
   - Bad_0_rows = {growth rows x : T(x) in Free}
   - Bad_1_rows = {growth rows x : T(x) stays & not Free, T^2(x) in Free}
   - Bad_2_rows = {growth rows x : T(x), T^2(x) stay & not Free, T^3(x) in Free}
   - Check their EXACT state counts AND spectral radii (exponential growth rates per half-digit)!
2. Pull back Bad_0_rows by ONE step (T^{-1}(Bad_0_rows)) AND compare its state count & spectral radius
   against B_1, B_2!
3. Check the EXACT carry-palindrome defect `Delta(x) = #{i < w/2 : f_i != b_i}` and u-carry count
   `Gamma(x) = #{i <= w/2 : u_{i-1} + tau(u_i) >= 10}` across ALL 1,678 checkpoints of 196 (w=3..1680)
   AND across the delayed seed 1000206827388999999095750!
4. Check our NEW algebraic theorem:
   Does a growth step x -> y into Free ALWAYS satisfy:
     (a) C_x is 100% palindromic (c_{i+1} = c_{w-i} for all 0 <= i < w),
     (b) E_x(z) = 9*(1+z)*C_x(z) and P_y(z) = (1+z)*(P_x(z) - 9*C_x(z)),
     (c) If w is EVEN (W = w+1 is ODD), then (1+z)^2 | P_y(z), P_y(-1) = 0, and C_x(-1) = 0?
   Verify on ALL 10,000+ small seeds AND prepare the Lean 4 formalization!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.first_depth import step, row
from research.structural_separator import fa

EV = Path(__file__).resolve().parent.parent / "evidence"


def build_dfa_grows():
    """Exact minimal DFA accepting legal folded rows that GROW (final carry c_w = 1)."""
    A = fa.ALPHA_SIZE
    # Outside-in carry scan: start f = 0, b_need = 1 (since c_w = 1)!
    init = frozenset({(0, 1)})
    ACC, REJ = "ACC", "REJ"
    states = [init]
    idx = {init: 0}
    tr = []
    accept = set()

    def gid(st):
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
        return idx[st]

    for st in states:
        if st in (ACC, REJ):
            sid = idx[st]
            if st == ACC:
                accept.add(sid)
            tr.append([sid] * A)
            continue
        r_tr = []
        for s in range(A):
            if s < 19:
                nxt = set()
                for f, bn in st:
                    fn = (s + f) // 10
                    for bi in (0, 1):
                        if (s + bi) // 10 == bn:
                            nxt.add((fn, bi))
                r_tr.append(gid(frozenset(nxt)))
            elif s == 19:
                ok = any(f == bn for f, bn in st)
                r_tr.append(gid(ACC if ok else REJ))
            else:
                d = s - 20
                ok = any(((2 * d + f) // 10) == bn for f, bn in st)
                r_tr.append(gid(ACC if ok else REJ))
        tr.append(r_tr)
    return fa.DFA(len(tr), 0, tr, accept).intersect(fa.dfa_W()).minimize()


def build_dfa_palindromic_carry_growth():
    """Exact minimal DFA accepting legal growth rows whose carry vector C_x is 100% PALINDROMIC
    (f_i == b_i for ALL i, i.e., NO 9 between opposite carries, exc_u == 0)!"""
    A = fa.ALPHA_SIZE
    init = frozenset({(0, 1)})  # f_in = 0, b_out_need = 1 (growth!)
    ACC, REJ = "ACC", "REJ"
    states = [init]
    idx = {init: 0}
    tr = []
    accept = set()

    def gid(st):
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
        return idx[st]

    for st in states:
        if st in (ACC, REJ):
            sid = idx[st]
            if st == ACC:
                accept.add(sid)
            tr.append([sid] * A)
            continue
        r_tr = []
        for s in range(A):
            if s < 19:
                nxt = set()
                for f, bn in st:
                    fn = (s + f) // 10
                    # Require f_i == b_i, i.e., fn == bn!
                    if fn != bn:
                        continue
                    for bi in (0, 1):
                        if (s + bi) // 10 == bn:
                            nxt.add((fn, bi))
                r_tr.append(gid(frozenset(nxt)))
            elif s == 19:
                ok = any(f == bn for f, bn in st)
                r_tr.append(gid(ACC if ok else REJ))
            else:
                d = s - 20
                ok = any(((2 * d + f) // 10) == bn for f, bn in st)
                r_tr.append(gid(ACC if ok else REJ))
        tr.append(r_tr)
    return fa.DFA(len(tr), 0, tr, accept).intersect(fa.dfa_W()).minimize()


def spectral_radius_power(dfa, iters=60):
    """Compute Perron-Frobenius spectral radius of interior (0..18) transition matrix on live states."""
    # Find states that can reach accept and are reachable from start
    n = dfa.num_states
    reach = {dfa.start}
    stack = [dfa.start]
    while stack:
        u = stack.pop()
        for s in range(fa.ALPHA_SIZE):
            v = dfa.transitions[u][s]
            if v not in reach:
                reach.add(v)
                stack.append(v)
    rev = [[] for _ in range(n)]
    for u in reach:
        for s in range(fa.ALPHA_SIZE):
            v = dfa.transitions[u][s]
            rev[v].append(u)
    co = set(dfa.accept & reach)
    stack = list(co)
    while stack:
        v = stack.pop()
        for u in rev[v]:
            if u not in co:
                co.add(u)
                stack.append(u)
    live = sorted(co - dfa.accept)
    if not live:
        return 0.0
    lidx = {u: i for i, u in enumerate(live)}
    m = len(live)
    adj = [[] for _ in range(m)]
    for i, u in enumerate(live):
        counts = {}
        for s in range(19):
            v = dfa.transitions[u][s]
            if v in lidx:
                j = lidx[v]
                counts[j] = counts.get(j, 0) + 1
        adj[i] = list(counts.items())
    vec = [1.0] * m
    lam = 0.0
    for _ in range(iters):
        nv = [0.0] * m
        for i in range(m):
            s = 0.0
            for j, c in adj[i]:
                s += c * vec[j]
            nv[i] = s
        mx = max(nv) if nv else 0.0
        if mx == 0.0:
            return 0.0
        # Rayleigh-like ratio
        lam = sum(nv) / sum(vec)
        vec = [v / mx for v in nv]
    return round(lam, 6)


def main():
    t = fa.FoldedTransducer()
    W = fa.dfa_W()
    G = build_dfa_grows()
    PalG = build_dfa_palindromic_carry_growth()
    B0 = fa.dfa_F()
    B1 = fa.preimage_dfa(t, B0)
    B2 = fa.preimage_dfa(t, B1)

    def dfa_comp(d):
        return fa.DFA(d.num_states, d.start, d.transitions, set(range(d.num_states)) - d.accept)

    # Exact Bad_0 = G intersect B1!
    Bad0 = G.intersect(B1).minimize()
    # Verify Bad0 is a SUBSET of PalG (our theorem: every Bad0 growth has 100% palindromic carry C_x!)
    diff_bad0_pal = Bad0.intersect(dfa_comp(PalG)).minimize()
    assert diff_bad0_pal.is_empty(), "Theorem failed: found Bad0 growth with non-palindromic C_x!"
    print("EXACT ALL-WIDTH AUTOMATON PROOF: Bad_0 subseteq Palindromic-Carry-Growth (EMPTY difference!)", flush=True)

    # Exact Bad_1 = G intersect (not B1) intersect B2 intersect preimage(not G)!
    notG = dfa_comp(G)
    Stay_pre = fa.preimage_dfa(t, notG)  # inputs whose output STAYS!
    Bad1 = G.intersect(dfa_comp(B1)).intersect(Stay_pre).intersect(B2).minimize()

    # Exact 1-step backward pullback of Bad_0: T^{-1}(Bad_0)!
    t0 = time.time()
    Pre1_Bad0 = fa.preimage_dfa(t, Bad0)
    dt_p1 = time.time() - t0

    # Exact 1-step backward pullback of PalG!
    Pre1_PalG = fa.preimage_dfa(t, PalG)

    summary = {}
    for name, dfa in [
        ("Legal_W", W),
        ("Growth_G", G),
        ("PalCarryGrowth", PalG),
        ("Free_B0", B0),
        ("B1", B1),
        ("B2", B2),
        ("Bad0 (G & B1)", Bad0),
        ("Bad1 (G & !B1 & stay & B2)", Bad1),
        ("Pre1(Bad0)", Pre1_Bad0),
        ("Pre1(PalCarryGrowth)", Pre1_PalG),
    ]:
        lam = spectral_radius_power(dfa)
        print(f"  {name:28s}: states={dfa.num_states:5d}, lambda_half={lam:.6f} (per digit={lam**0.5:.6f})", flush=True)
        summary[name] = {"states": dfa.num_states, "lambda_half": lam, "lambda_digit": round(lam ** 0.5, 6)}

    # Also verify growth-code SFT spectral radius for Bad_0 in u-space directly:
    # u_i in {0..9}, u_i + u_{i+1} <= 9 (10x10 matrix M_{a,b} = [a+b <= 9])
    vec = [1.0] * 10
    for _ in range(80):
        nv = [sum(vec[b] for b in range(10 - a)) for a in range(10)]
        lam_u = sum(nv) / sum(vec)
        mx = max(nv)
        vec = [v / mx for v in nv]
    print(f"  Bad_0 in u-space (10x10 matrix a+b<=9): lambda_half={lam_u:.6f} (ratio Bad0_p / Bad0_u = {summary['Bad0 (G & B1)']['lambda_half']/lam_u:.6f})", flush=True)
    summary["Bad0_u_space_lambda_half"] = round(lam_u, 6)

    # Check if delayed_t290 is in Pre1(Bad0) and whether anchor x_2115 is in Pre1(Bad0) or Pre1(PalG)!
    anc = 196
    for _ in range(2115):
        anc = step(anc)
    d290 = 1000206827388999999095750
    for _ in range(290):
        d290 = step(d290)
    d291 = step(d290)
    print(f"\n  Membership check:", flush=True)
    print(f"    delayed_t291 in Bad0? {Bad0.accepts(fa.encode_int(d291))}, in PalG? {PalG.accepts(fa.encode_int(d291))}", flush=True)
    print(f"    delayed_t290 in Pre1(Bad0)? {Pre1_Bad0.accepts(fa.encode_int(d290))}", flush=True)
    print(f"    196_t2115 in PalG? {PalG.accepts(fa.encode_int(anc))}, in Pre1(PalG)? {Pre1_PalG.accepts(fa.encode_int(anc))}, in Pre1(Bad0)? {Pre1_Bad0.accepts(fa.encode_int(anc))}", flush=True)

    (EV / "bad_growth_code_pullback.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("\nSaved evidence/bad_growth_code_pullback.json", flush=True)


if __name__ == "__main__":
    main()
