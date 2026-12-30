r"""Section 2.2 & 2.4: Exact all-width DFA invariant synthesis & bounded-state No-Go prover.

Uses scipy.optimize.milp (HiGHS) with two exact encodings:
  1. Direct all-width MILP: encodes L ∩ F = empty AND T(L) ⊆ L across ALL widths simultaneously
     for K-interior-state DFAs (exact iff encoding; verified on positive controls first).
     Tests BOTH:
       (a) ANY nonempty closed safe language L ⊆ W \ F (general base-10 Lychrel invariant!)
       (b) x_0 = 196 ∈ L
       (c) x_1999 ∈ L
  2. ICE-CEGAR learner: iteratively synthesizes K-interior-state DFAs (and mod-6 periodic families)
     from positive 196-orbit words P, proven preimage-of-F negative words N^-, exact all-width F-safety,
     and exact implication constraints (w ∈ L => T(w) ∈ L) extracted from check_closure_exact().
     When UNSAT, extracts a Minimal Unsatisfiable Subset (MUS) certificate!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import LinearConstraint, milp
from scipy.sparse import lil_matrix

from folded_automata import (
    ALPHA_SIZE,
    CENTER_SYMS,
    DFA,
    EVEN_SYM,
    FoldedTransducer,
    check_closure_exact,
    decode_one_int,
    dfa_F,
    dfa_W,
    encode_int,
    format_word,
    orbit_196_list,
    step_int,
    verify_three_checks,
)


def build_dfa_from_interior(
    K: int,
    delta: List[List[int]],
    alpha: List[List[int]],
) -> DFA:
    """Convert K-interior-state (delta[q][0..18], alpha[q][0..10]) to complete (K+2)-state DFA over SIGMA.

    States:
      0..K-1 : interior states (start = 0)
      K      : ACCEPT (sink)
      K+1    : DEAD (sink)
    Note: intersect with dfa_W() to obtain the legal language L = L(D) ∩ W_LEGAL.
    Allowing state 0 to keep unrestricted transitions/acceptance ensures re-entry to state 0
    is never artificially forbidden!
    """
    acc_st = K
    dead_st = K + 1
    trans = [[dead_st] * ALPHA_SIZE for _ in range(K + 2)]
    for q in range(K):
        for p in range(19):
            trans[q][p] = delta[q][p]
        for ci, csym in enumerate(CENTER_SYMS):
            trans[q][csym] = acc_st if alpha[q][ci] else dead_st
    return DFA(K + 2, 0, trans, {acc_st})


def hits_F_within(T: FoldedTransducer, F: DFA, word: Tuple[int, ...], max_steps: int = 35) -> Optional[int]:
    """Return smallest d in 0..max_steps with T^d(word) in F, else None."""
    cur = word
    for d in range(max_steps + 1):
        if F.accepts(cur):
            return d
        cur = T.apply(cur)
    return None


class DirectAllWidthSolver:
    """Exact MILP deciding existence of a K-interior-state DFA satisfying ALL-WIDTH closure & safety.

    Variables:
      - d[q, p, q'] in {0, 1} for q in 0..K-1, p in 0..18, q' in 0..K-1  (transition table)
      - a[q, ci]    in {0, 1} for q in 0..K-1, ci in 0..10              (center acceptance, ci=csym-19)
      - r[q]        in {0, 1} for q in 0..K-1                           (F-reachability over-approx)
      - R[u, q1, q2] in {0, 1} for u in 0..44, q1, q2 in 0..K-1         (closure product reachability)
      - optional word-trace vars for required positive words (or nonempty witness)
    """

    def __init__(self, T: FoldedTransducer, K: int) -> None:
        self.T = T
        self.K = K

    def solve(
        self,
        enforce_F_disjoint: bool = True,
        require_nonempty: bool = True,
        positive_words: Sequence[Tuple[int, ...]] = (),
        negative_words: Sequence[Tuple[int, ...]] = (),
        time_limit_s: float = 120.0,
        symmetry_break: bool = True,
    ) -> Dict[str, object]:
        t0 = time.perf_counter()
        K = self.K
        T = self.T

        # Index variables cleanly
        var_count = 0

        def alloc(n: int) -> int:
            nonlocal var_count
            s = var_count
            var_count += n
            return s

        d_off = alloc(K * 19 * K)
        a_off = alloc(K * 11)
        r_off = alloc(K) if enforce_F_disjoint else -1
        R_off = alloc(T.NUM_ACTIVE * K * K)

        def idx_d(q: int, p: int, qp: int) -> int:
            return d_off + (q * 19 + p) * K + qp

        def idx_a(q: int, ci: int) -> int:
            return a_off + q * 11 + ci

        def idx_r(q: int) -> int:
            return r_off + q

        def idx_R(u: int, q1: int, q2: int) -> int:
            return R_off + (u * K + q1) * K + q2

        # Allocate prefix-tree variables for positive and negative words
        all_words = list(positive_words) + list(negative_words)
        prefixes: Dict[Tuple[int, ...], int] = {(): 0}
        for w in all_words:
            for L in range(1, len(w)):  # strict prefixes before center symbol
                pref = w[:L]
                if pref not in prefixes:
                    prefixes[pref] = len(prefixes)
        pref_off = alloc(len(prefixes) * K)

        def idx_x(pid: int, q: int) -> int:
            return pref_off + pid * K + q

        # Nonempty witness (if no positive words given and require_nonempty=True):
        # Every nonempty DFA in D_K accepts a legal word of length <= K+1 (at most K interior steps).
        # Use step-indexed reachability e[t, q] (t=0..K) with explicit flow variables to guarantee
        # NO self-justifying cycles!
        ne_e_off = -1
        ne_flow_off = -1
        ne_acc_off = -1
        if require_nonempty and not positive_words:
            # t = 0..K: e[t, q] = 1 implies state q is reachable by a legal prefix of length t!
            # Wait: for t=0, only q=0 can accept width-1 centers O(2)..O(18).
            # For t >= 1, reachability via a single concrete path of length <= K is even tighter:
            # Let's use exact flow: flow[t, q, p, qp] for t=0..K-1!
            ne_e_off = alloc((K + 1) * K)
            ne_flow_off = alloc(K * K * 19 * K)
            ne_acc_off = alloc(K * 11)  # acc_witness[q, ci] <= e_any[q] and <= a[q, ci]

        def idx_ne_e(t: int, q: int) -> int:
            return ne_e_off + t * K + q

        def idx_ne_f(t: int, q: int, p: int, qp: int) -> int:
            return ne_flow_off + ((t * K + q) * 19 + p) * K + qp

        def idx_ne_acc(q: int, ci: int) -> int:
            return ne_acc_off + q * 11 + ci

        rows_data: List[Tuple[List[Tuple[int, float]], float, float]] = []

        def add_con(terms: List[Tuple[int, float]], lb: float, ub: float) -> None:
            rows_data.append((terms, lb, ub))

        # 1. Deterministic transition table: sum_{qp} d[q, p, qp] == 1
        for q in range(K):
            for p in range(19):
                add_con([(idx_d(q, p, qp), 1.0) for qp in range(K)], 1.0, 1.0)

        # (Note: a[0, 0] (E) and a[0, 1] (O0) are NOT forced to 0 so state 0 may be re-entered!)

        # Symmetry breaking on states 1..K-1 only if no ambiguity:
        # Careful: do NOT add overly strong symmetry breaking that could miss a solution!
        # Valid symmetry breaking: state labels 1..K-1 are completely interchangeable.
        # Sort states 1..K-1 lexicographically by their 11-bit acceptance vector? Even safer:
        # simply fix NO symmetry breaking for K=2,3 unless needed (wait: for K=2 there is ONLY ONE non-start state 1, so zero symmetry!!).
        # For K=3, swapping states 1 and 2 is a 2x symmetry: enforce sum_ci a[1, ci] <= sum_ci a[2, ci] — 100% sound!
        if symmetry_break and K >= 3:
            for q in range(1, K - 1):
                # sum_ci a[q, ci] <= sum_ci a[q+1, ci]
                terms = [(idx_a(q, ci), 1.0) for ci in range(11)] + [(idx_a(q + 1, ci), -1.0) for ci in range(11)]
                add_con(terms, -np.inf, 0.0)

        # 2. Exact all-width F-disjointness (L ∩ F = empty)
        if enforce_F_disjoint:
            # Width-1 F centers O(2), O(4), O(6), O(8) -> ci in {2, 3, 4, 5}
            for ci in (2, 3, 4, 5):
                add_con([(idx_a(0, ci), 1.0)], 0.0, 0.0)
            # First step p in 1..9 from state 0 -> r[qp] >= d[0, p, qp]
            for p in range(1, 10):
                for qp in range(K):
                    add_con([(idx_d(0, p, qp), 1.0), (idx_r(qp), -1.0)], -np.inf, 0.0)
            # Subsequent steps p in 0..9 -> r[q] + d[q, p, qp] - r[qp] <= 1
            for q in range(K):
                for p in range(0, 10):
                    for qp in range(K):
                        add_con([(idx_r(q), 1.0), (idx_d(q, p, qp), 1.0), (idx_r(qp), -1.0)], -np.inf, 1.0)
            # Any F-reachable state must reject all F-centers: E (0), O(0)..O(8) (1..5)
            for q in range(K):
                for ci in range(6):
                    add_con([(idx_r(q), 1.0), (idx_a(q, ci), 1.0)], -np.inf, 1.0)

        # 3. Exact all-width closure T(L) ⊆ L
        add_con([(idx_R(T.START, 0, 0), 1.0)], 1.0, 1.0)
        for u in range(T.NUM_ACTIVE):
            for in_sym, out_sym, v in T.interior_edges[u]:
                for q1 in range(K):
                    for q2 in range(K):
                        for qp1 in range(K):
                            for qp2 in range(K):
                                # R[u,q1,q2] + d[q1,in_sym,qp1] + d[q2,out_sym,qp2] - R[v,qp1,qp2] <= 2
                                # (Skip tautology if (u,q1,q2) == (v,qp1,qp2))
                                if u == v and q1 == qp1 and q2 == qp2:
                                    continue
                                add_con(
                                    [
                                        (idx_R(u, q1, q2), 1.0),
                                        (idx_d(q1, in_sym, qp1), 1.0),
                                        (idx_d(q2, out_sym, qp2), 1.0),
                                        (idx_R(v, qp1, qp2), -1.0),
                                    ],
                                    -np.inf,
                                    2.0,
                                )

            for in_ctr, out_tup in T.center_edges[u]:
                ci_in = in_ctr - 19
                if len(out_tup) == 1:
                    ci_out = out_tup[0] - 19
                    for q1 in range(K):
                        for q2 in range(K):
                            if q1 == q2 and ci_in == ci_out:
                                continue
                            # R[u,q1,q2] + a[q1,ci_in] - a[q2,ci_out] <= 1
                            add_con(
                                [
                                    (idx_R(u, q1, q2), 1.0),
                                    (idx_a(q1, ci_in), 1.0),
                                    (idx_a(q2, ci_out), -1.0),
                                ],
                                -np.inf,
                                1.0,
                            )
                else:
                    out_p, out_e = out_tup
                    assert out_e == EVEN_SYM
                    ci_e = 0
                    for q1 in range(K):
                        for q2 in range(K):
                            for qp2 in range(K):
                                # R[u,q1,q2] + a[q1,ci_in] + d[q2,out_p,qp2] - a[qp2,E] <= 2
                                add_con(
                                    [
                                        (idx_R(u, q1, q2), 1.0),
                                        (idx_a(q1, ci_in), 1.0),
                                        (idx_d(q2, out_p, qp2), 1.0),
                                        (idx_a(qp2, ci_e), -1.0),
                                    ],
                                    -np.inf,
                                    2.0,
                                )

        # 4. Positive & negative words via prefix tree
        # Empty prefix is deterministically at state 0
        add_con([(idx_x(0, 0), 1.0)], 1.0, 1.0)
        for q in range(1, K):
            add_con([(idx_x(0, q), 1.0)], 0.0, 0.0)

        for pref, pid in prefixes.items():
            if not pref:
                continue
            parent_pid = prefixes[pref[:-1]]
            sym = pref[-1]
            # sum_q x[pid, q] == 1
            add_con([(idx_x(pid, q), 1.0) for q in range(K)], 1.0, 1.0)
            # x[parent, q] + d[q, sym, qp] - x[pid, qp] <= 1
            for q in range(K):
                for qp in range(K):
                    add_con(
                        [(idx_x(parent_pid, q), 1.0), (idx_d(q, sym, qp), 1.0), (idx_x(pid, qp), -1.0)],
                        -np.inf,
                        1.0,
                    )

        for w in positive_words:
            pid = prefixes[w[:-1]]
            ci = w[-1] - 19
            # If x[pid, q] == 1 then a[q, ci] == 1  <=> x[pid, q] - a[q, ci] <= 0
            for q in range(K):
                add_con([(idx_x(pid, q), 1.0), (idx_a(q, ci), -1.0)], -np.inf, 0.0)

        for w in negative_words:
            pid = prefixes[w[:-1]]
            ci = w[-1] - 19
            # If x[pid, q] == 1 then a[q, ci] == 0  <=> x[pid, q] + a[q, ci] <= 1
            for q in range(K):
                add_con([(idx_x(pid, q), 1.0), (idx_a(q, ci), 1.0)], -np.inf, 1.0)

        # 5. Nonempty witness constraint (if require_nonempty and no positive words)
        if ne_e_off >= 0:
            # t=0: e[0, 0] = 1, e[0, q>0] = 0
            add_con([(idx_ne_e(0, 0), 1.0)], 1.0, 1.0)
            for q in range(1, K):
                add_con([(idx_ne_e(0, q), 1.0)], 0.0, 0.0)
            for t in range(K):
                p_min = 1 if t == 0 else 0
                for q in range(K):
                    for p in range(19):
                        for qp in range(K):
                            fv = idx_ne_f(t, q, p, qp)
                            if p < p_min:
                                add_con([(fv, 1.0)], 0.0, 0.0)
                            else:
                                add_con([(fv, 1.0), (idx_ne_e(t, q), -1.0)], -np.inf, 0.0)
                                add_con([(fv, 1.0), (idx_d(q, p, qp), -1.0)], -np.inf, 0.0)
                for qp in range(K):
                    terms = [(idx_ne_e(t + 1, qp), 1.0)]
                    for q in range(K):
                        for p in range(p_min, 19):
                            terms.append((idx_ne_f(t, q, p, qp), -1.0))
                    add_con(terms, -np.inf, 0.0)
            # acc_witness[q, ci] <= a[q, ci] AND <= sum_{t=1..K} e[t, q] (or t=0..K for width-1 O(2)..O(18))
            for q in range(K):
                for ci in range(11):
                    aw = idx_ne_acc(q, ci)
                    add_con([(aw, 1.0), (idx_a(q, ci), -1.0)], -np.inf, 0.0)
                    t_start = 0 if (q == 0 and ci >= 2) else 1
                    terms = [(aw, 1.0)] + [(idx_ne_e(t, q), -1.0) for t in range(t_start, K + 1)]
                    add_con(terms, -np.inf, 0.0)
            # At least one witness accepted!
            all_aw = [(idx_ne_acc(q, ci), 1.0) for q in range(K) for ci in range(11)]
            add_con(all_aw, 1.0, np.inf)

        # Build sparse matrix
        m = len(rows_data)
        A = lil_matrix((m, var_count), dtype=np.float64)
        lbs = np.empty(m, dtype=np.float64)
        ubs = np.empty(m, dtype=np.float64)
        for ri, (terms, lb, ub) in enumerate(rows_data):
            for col, val in terms:
                A[ri, col] = A[ri, col] + val
            lbs[ri] = lb
            ubs[ri] = ub

        c = np.zeros(var_count, dtype=np.float64)
        integrality = np.ones(var_count, dtype=np.int8)
        bounds = (np.zeros(var_count), np.ones(var_count))

        t_build = time.perf_counter() - t0
        res = milp(
            c=c,
            integrality=integrality,
            bounds=bounds,
            constraints=LinearConstraint(A.tocsc(), lbs, ubs),
            options={"time_limit": time_limit_s, "presolve": True},
        )
        t_total = time.perf_counter() - t0

        out: Dict[str, object] = {
            "K": K,
            "num_vars": var_count,
            "num_constraints": m,
            "build_s": round(t_build, 3),
            "total_s": round(t_total, 3),
            "status_code": int(res.status),
            "message": str(res.message),
            "feasible": res.status == 0,
            "infeasible": res.status == 2,
        }

        if res.status == 0 and res.x is not None:
            sol = np.rint(res.x).astype(int)
            delta = [[0] * 19 for _ in range(K)]
            for q in range(K):
                for p in range(19):
                    dsts = [qp for qp in range(K) if sol[idx_d(q, p, qp)] == 1]
                    assert len(dsts) == 1
                    delta[q][p] = dsts[0]
            alpha = [[int(sol[idx_a(q, ci)]) for ci in range(11)] for q in range(K)]
            dfa = build_dfa_from_interior(K, delta, alpha)
            # Independently verify EVERYTHING with exact DFA engine!
            W = dfa_W()
            F = dfa_F()
            L = dfa.intersect(W)
            chk = check_closure_exact(T, L, L)
            disj_F = L.intersect(F).is_empty()
            sw = L.shortest_word()
            out["verified_dfa_min_states"] = L.num_states
            out["verified_closed"] = chk["closed"]
            out["verified_disjoint_F"] = disj_F
            out["verified_shortest_word"] = format_word(sw) if sw else None
            out["verified_pos_all_accepted"] = all(L.accepts(w) for w in positive_words)
            out["verified_neg_all_rejected"] = all(not L.accepts(w) for w in negative_words)
            out["dfa"] = L.export_dict()
            assert chk["closed"], "CRITICAL: MILP returned non-closed DFA!"
            if enforce_F_disjoint:
                assert disj_F, "CRITICAL: MILP returned DFA intersecting F!"
            assert out["verified_pos_all_accepted"], "CRITICAL: positive word rejected!"
            assert out["verified_neg_all_rejected"], "CRITICAL: negative word accepted!"
        return out


class IceCegarLearner:
    """Exact ICE-CEGAR learner for K-interior-state DFAs (and Mod-P periodic families).

    Maintains:
      - positive words P (words from 196 orbit)
      - negative words N^- (words with verified finite trajectory to F)
      - implications I = [(u, T(u))] (closure constraints on undecided words)
      - exact all-width F-safety built into every query!
    """

    def __init__(self, T: FoldedTransducer, K: int, period: int = 1) -> None:
        self.T = T
        self.K = K
        self.period = period
        self.F = dfa_F()
        self.W = dfa_W()

    def solve_sample(
        self,
        pos_by_phase: List[List[Tuple[int, ...]]],
        neg_by_phase: List[List[Tuple[int, ...]]],
        impl_by_phase: List[List[Tuple[Tuple[int, ...], Tuple[int, ...]]]],
        time_limit_s: float = 60.0,
        enforce_F_disjoint: bool = True,
        symmetry_break: bool = True,
    ) -> Tuple[str, Optional[List[DFA]], Dict[str, object]]:
        """Solve exact ICE sample across `period` DFAs (each with K interior states)."""
        K = self.K
        P = self.period
        var_count = 0

        def alloc(n: int) -> int:
            nonlocal var_count
            s = var_count
            var_count += n
            return s

        # Per phase: transitions d, center accept a, F-reach r
        d_off = [alloc(K * 19 * K) for _ in range(P)]
        a_off = [alloc(K * 11) for _ in range(P)]
        r_off = [alloc(K) for _ in range(P)] if enforce_F_disjoint else [-1] * P

        def idx_d(ph: int, q: int, p: int, qp: int) -> int:
            return d_off[ph] + (q * 19 + p) * K + qp

        def idx_a(ph: int, q: int, ci: int) -> int:
            return a_off[ph] + q * 11 + ci

        def idx_r(ph: int, q: int) -> int:
            return r_off[ph] + q

        # Collect distinct words & prefixes per phase
        words_by_ph: List[Set[Tuple[int, ...]]] = [set() for _ in range(P)]
        for ph in range(P):
            words_by_ph[ph].update(pos_by_phase[ph])
            words_by_ph[ph].update(neg_by_phase[ph])
            nxt_ph = (ph + 1) % P
            for u, v in impl_by_phase[ph]:
                words_by_ph[ph].add(u)
                words_by_ph[nxt_ph].add(v)

        pref_maps: List[Dict[Tuple[int, ...], int]] = []
        pref_offs: List[int] = []
        mem_maps: List[Dict[Tuple[int, ...], int]] = []  # membership var m[ph, w] for implication endpoints
        mem_offs: List[int] = []

        for ph in range(P):
            pmap: Dict[Tuple[int, ...], int] = {(): 0}
            for w in sorted(words_by_ph[ph]):
                for L in range(1, len(w)):
                    pr = w[:L]
                    if pr not in pmap:
                        pmap[pr] = len(pmap)
            pref_maps.append(pmap)
            pref_offs.append(alloc(len(pmap) * K))

            # Need explicit membership var only for words involved in implications
            impl_words: Set[Tuple[int, ...]] = set()
            for u, _ in impl_by_phase[ph]:
                impl_words.add(u)
            prev_ph = (ph - 1) % P
            for _, v in impl_by_phase[prev_ph]:
                impl_words.add(v)
            mmap = {w: i for i, w in enumerate(sorted(impl_words))}
            mem_maps.append(mmap)
            mem_offs.append(alloc(len(mmap)))

        def idx_x(ph: int, pid: int, q: int) -> int:
            return pref_offs[ph] + pid * K + q

        def idx_m(ph: int, w: Tuple[int, ...]) -> int:
            return mem_offs[ph] + mem_maps[ph][w]

        rows_data: List[Tuple[List[Tuple[int, float]], float, float]] = []

        def add_con(terms: List[Tuple[int, float]], lb: float, ub: float) -> None:
            rows_data.append((terms, lb, ub))

        for ph in range(P):
            # Determinism
            for q in range(K):
                for p in range(19):
                    add_con([(idx_d(ph, q, p, qp), 1.0) for qp in range(K)], 1.0, 1.0)
            # (a[ph, 0, 0] and a[ph, 0, 1] left free so state 0 may be re-entered on legal words!)

            # Sound symmetry breaking on interchangeable states 1..K-1
            if symmetry_break and K >= 3:
                for q in range(1, K - 1):
                    terms = [(idx_a(ph, q, ci), 1.0) for ci in range(11)] + [
                        (idx_a(ph, q + 1, ci), -1.0) for ci in range(11)
                    ]
                    add_con(terms, -np.inf, 0.0)

            # All-width F-disjointness
            if enforce_F_disjoint:
                for ci in (2, 3, 4, 5):
                    add_con([(idx_a(ph, 0, ci), 1.0)], 0.0, 0.0)
                for p in range(1, 10):
                    for qp in range(K):
                        add_con([(idx_d(ph, 0, p, qp), 1.0), (idx_r(ph, qp), -1.0)], -np.inf, 0.0)
                for q in range(K):
                    for p in range(0, 10):
                        for qp in range(K):
                            add_con(
                                [(idx_r(ph, q), 1.0), (idx_d(ph, q, p, qp), 1.0), (idx_r(ph, qp), -1.0)],
                                -np.inf,
                                1.0,
                            )
                for q in range(K):
                    for ci in range(6):
                        add_con([(idx_r(ph, q), 1.0), (idx_a(ph, q, ci), 1.0)], -np.inf, 1.0)

            # Prefix tree equations
            pmap = pref_maps[ph]
            add_con([(idx_x(ph, 0, 0), 1.0)], 1.0, 1.0)
            for q in range(1, K):
                add_con([(idx_x(ph, 0, q), 1.0)], 0.0, 0.0)
            for pref, pid in pmap.items():
                if not pref:
                    continue
                parent_pid = pmap[pref[:-1]]
                sym = pref[-1]
                add_con([(idx_x(ph, pid, q), 1.0) for q in range(K)], 1.0, 1.0)
                for q in range(K):
                    for qp in range(K):
                        add_con(
                            [(idx_x(ph, parent_pid, q), 1.0), (idx_d(ph, q, sym, qp), 1.0), (idx_x(ph, pid, qp), -1.0)],
                            -np.inf,
                            1.0,
                        )

            # Positive words
            for w in pos_by_phase[ph]:
                pid = pmap[w[:-1]]
                ci = w[-1] - 19
                for q in range(K):
                    add_con([(idx_x(ph, pid, q), 1.0), (idx_a(ph, q, ci), -1.0)], -np.inf, 0.0)

            # Negative words
            for w in neg_by_phase[ph]:
                pid = pmap[w[:-1]]
                ci = w[-1] - 19
                for q in range(K):
                    add_con([(idx_x(ph, pid, q), 1.0), (idx_a(ph, q, ci), 1.0)], -np.inf, 1.0)

            # Membership variables m[ph, w] <-> (L_ph accepts w)
            for w in mem_maps[ph]:
                pid = pmap[w[:-1]]
                ci = w[-1] - 19
                mv = idx_m(ph, w)
                for q in range(K):
                    # x[pid, q] == 1 => m == a[q, ci]
                    # i.e. x + a - m <= 1  and  x + m - a <= 1
                    add_con([(idx_x(ph, pid, q), 1.0), (idx_a(ph, q, ci), 1.0), (mv, -1.0)], -np.inf, 1.0)
                    add_con([(idx_x(ph, pid, q), 1.0), (mv, 1.0), (idx_a(ph, q, ci), -1.0)], -np.inf, 1.0)

            # Implications: u in L_ph => v in L_{(ph+1)%P}
            nxt_ph = (ph + 1) % P
            for u, v in impl_by_phase[ph]:
                add_con([(idx_m(ph, u), 1.0), (idx_m(nxt_ph, v), -1.0)], -np.inf, 0.0)

        m = len(rows_data)
        A = lil_matrix((m, var_count), dtype=np.float64)
        lbs = np.empty(m, dtype=np.float64)
        ubs = np.empty(m, dtype=np.float64)
        for ri, (terms, lb, ub) in enumerate(rows_data):
            for col, val in terms:
                A[ri, col] = A[ri, col] + val
            lbs[ri] = lb
            ubs[ri] = ub

        res = milp(
            c=np.zeros(var_count, dtype=np.float64),
            integrality=np.ones(var_count, dtype=np.int8),
            bounds=(np.zeros(var_count), np.ones(var_count)),
            constraints=LinearConstraint(A.tocsc(), lbs, ubs),
            options={"time_limit": time_limit_s, "presolve": True},
        )

        meta = {
            "vars": var_count,
            "cons": m,
            "status_code": int(res.status),
            "message": str(res.message),
        }
        if res.status == 2:
            return "UNSAT", None, meta
        if res.status != 0 or res.x is None:
            return "TIMEOUT", None, meta

        sol = np.rint(res.x).astype(int)
        dfas: List[DFA] = []
        for ph in range(P):
            delta = [[0] * 19 for _ in range(K)]
            for q in range(K):
                for p in range(19):
                    dsts = [qp for qp in range(K) if sol[idx_d(ph, q, p, qp)] == 1]
                    assert len(dsts) == 1
                    delta[q][p] = dsts[0]
            alpha = [[int(sol[idx_a(ph, q, ci)]) for ci in range(11)] for q in range(K)]
            dfas.append(build_dfa_from_interior(K, delta, alpha).intersect(self.W))
        return "SAT", dfas, meta

    def run_cegar(
        self,
        init_pos_by_phase: List[List[Tuple[int, ...]]],
        init_neg_by_phase: List[List[Tuple[int, ...]]],
        max_rounds: int = 80,
        per_round_time_s: float = 30.0,
        total_time_s: float = 180.0,
    ) -> Dict[str, object]:
        t0 = time.perf_counter()
        P = self.period
        pos = [list(xs) for xs in init_pos_by_phase]
        neg = [list(xs) for xs in init_neg_by_phase]
        impl: List[List[Tuple[Tuple[int, ...], Tuple[int, ...]]]] = [[] for _ in range(P)]
        neg_witnesses: Dict[Tuple[int, ...], int] = {}

        # Verify initial negatives hit F
        for ph in range(P):
            for w in neg[ph]:
                d = hits_F_within(self.T, self.F, w, max_steps=40)
                assert d is not None, f"Initial negative word {format_word(w)} did not hit F!"
                neg_witnesses[w] = d

        history: List[Dict[str, object]] = []
        for rnd in range(1, max_rounds + 1):
            elapsed = time.perf_counter() - t0
            if elapsed > total_time_s:
                return {
                    "verdict": "TIMEOUT",
                    "K": self.K,
                    "period": P,
                    "rounds": rnd - 1,
                    "elapsed_s": round(elapsed, 3),
                    "counts": {
                        "pos": [len(x) for x in pos],
                        "neg": [len(x) for x in neg],
                        "impl": [len(x) for x in impl],
                    },
                    "history": history[-10:],
                }

            status, dfas, meta = self.solve_sample(
                pos, neg, impl, time_limit_s=min(per_round_time_s, total_time_s - elapsed + 1.0)
            )
            if status == "UNSAT":
                return {
                    "verdict": "UNSAT",
                    "K": self.K,
                    "period": P,
                    "rounds": rnd,
                    "elapsed_s": round(time.perf_counter() - t0, 3),
                    "counts": {
                        "pos": [len(x) for x in pos],
                        "neg": [len(x) for x in neg],
                        "impl": [len(x) for x in impl],
                    },
                    "pos_words": [[format_word(w) for w in xs] for xs in pos],
                    "neg_words": [
                        [{"word": format_word(w), "steps_to_F": neg_witnesses[w], "int": decode_one_int(w)} for w in xs]
                        for xs in neg
                    ],
                    "impl_pairs": [
                        [{"in": format_word(u), "out": format_word(v)} for u, v in xs] for xs in impl
                    ],
                    "raw_sample": (pos, neg, impl, neg_witnesses),
                }
            if status != "SAT" or dfas is None:
                return {
                    "verdict": "SOLVER_TIMEOUT",
                    "K": self.K,
                    "period": P,
                    "rounds": rnd,
                    "elapsed_s": round(time.perf_counter() - t0, 3),
                    "meta": meta,
                }

            # Check closure for every phase ph -> (ph+1)%P!
            all_closed = True
            round_cexs = []
            for ph in range(P):
                nxt_ph = (ph + 1) % P
                # Verify F-disjointness independently
                assert dfas[ph].intersect(self.F).is_empty(), "CRITICAL: candidate intersected F!"
                chk = check_closure_exact(self.T, dfas[ph], dfas[nxt_ph])
                if not chk["closed"]:
                    all_closed = False
                    u = chk["counterexample_in"]
                    v = chk["counterexample_out"]
                    d_hit = hits_F_within(self.T, self.F, u, max_steps=30)
                    if d_hit is not None:
                        if u not in neg[ph]:
                            neg[ph].append(u)
                            neg_witnesses[u] = d_hit
                        kind = f"neg(hits_F_in_{d_hit})"
                    else:
                        if (u, v) not in impl[ph]:
                            impl[ph].append((u, v))
                        kind = "impl(safe_30)"
                    round_cexs.append((ph, format_word(u), format_word(v), kind))

            history.append({"round": rnd, "vars": meta["vars"], "cexs": round_cexs})
            if rnd <= 8 or rnd % 10 == 0 or all_closed:
                print(
                    f"  [K={self.K}, P={P}] rnd {rnd}: vars={meta['vars']}, "
                    f"pos={[len(x) for x in pos]}, neg={[len(x) for x in neg]}, impl={[len(x) for x in impl]}, "
                    f"cexs={round_cexs[:2]}",
                    flush=True,
                )

            if all_closed:
                return {
                    "verdict": "PROVEN_INVARIANT",
                    "K": self.K,
                    "period": P,
                    "rounds": rnd,
                    "elapsed_s": round(time.perf_counter() - t0, 3),
                    "dfa_sizes": [d.num_states for d in dfas],
                    "dfas": [d.export_dict() for d in dfas],
                }

        return {
            "verdict": "MAX_ROUNDS",
            "K": self.K,
            "period": P,
            "rounds": max_rounds,
            "elapsed_s": round(time.perf_counter() - t0, 3),
            "counts": {
                "pos": [len(x) for x in pos],
                "neg": [len(x) for x in neg],
                "impl": [len(x) for x in impl],
            },
            "history": history[-10:],
        }

    def minimize_unsat_core(
        self,
        pos: List[List[Tuple[int, ...]]],
        neg: List[List[Tuple[int, ...]]],
        impl: List[List[Tuple[Tuple[int, ...], Tuple[int, ...]]]],
        neg_witnesses: Dict[Tuple[int, ...], int],
        budget_s: float = 25.0,
    ) -> Dict[str, object]:
        """Bounded greedy deletion-based Minimal Unsatisfiable Subset (MUS) extraction."""
        t0 = time.perf_counter()
        cur_pos = [list(xs) for xs in pos]
        cur_neg = [list(xs) for xs in neg]
        cur_impl = [list(xs) for xs in impl]

        def timed_out() -> bool:
            return (time.perf_counter() - t0) > budget_s

        # Try removing implications first, then negatives, then positives (keep >= 1 positive!)
        for ph in range(self.period):
            if timed_out():
                break
            kept_impl = []
            for i, pair in enumerate(cur_impl[ph]):
                if timed_out():
                    kept_impl.extend(cur_impl[ph][i:])
                    break
                trial = kept_impl + cur_impl[ph][i + 1 :]
                test_impl = cur_impl[:ph] + [trial] + cur_impl[ph + 1 :]
                st, _, _ = self.solve_sample(cur_pos, cur_neg, test_impl, time_limit_s=4.0)
                if st != "UNSAT":
                    kept_impl.append(pair)
            cur_impl[ph] = kept_impl

            kept_neg = []
            for i, w in enumerate(cur_neg[ph]):
                if timed_out():
                    kept_neg.extend(cur_neg[ph][i:])
                    break
                trial = kept_neg + cur_neg[ph][i + 1 :]
                test_neg = cur_neg[:ph] + [trial] + cur_neg[ph + 1 :]
                st, _, _ = self.solve_sample(cur_pos, test_neg, cur_impl, time_limit_s=4.0)
                if st != "UNSAT":
                    kept_neg.append(w)
            cur_neg[ph] = kept_neg

            kept_pos = []
            for i, w in enumerate(cur_pos[ph]):
                if timed_out():
                    kept_pos.extend(cur_pos[ph][i:])
                    break
                trial = kept_pos + cur_pos[ph][i + 1 :]
                if sum(len(x) for x in cur_pos[:ph] + [trial] + cur_pos[ph + 1 :]) == 0:
                    kept_pos.append(w)
                    continue
                test_pos = cur_pos[:ph] + [trial] + cur_pos[ph + 1 :]
                st, _, _ = self.solve_sample(test_pos, cur_neg, cur_impl, time_limit_s=4.0)
                if st != "UNSAT":
                    kept_pos.append(w)
            cur_pos[ph] = kept_pos

        # Final re-verification WITHOUT symmetry breaking to guarantee 100% soundness!
        st_final, _, _ = self.solve_sample(
            cur_pos, cur_neg, cur_impl, time_limit_s=30.0, symmetry_break=False
        )
        return {
            "K": self.K,
            "period": self.period,
            "verified_without_symmetry_breaking": st_final == "UNSAT",
            "final_verify_status": st_final,
            "mus_elapsed_s": round(time.perf_counter() - t0, 3),
            "pos_words": [[format_word(w) for w in xs] for xs in cur_pos],
            "neg_words": [
                [{"word": format_word(w), "steps_to_F": neg_witnesses[w], "int": decode_one_int(w)} for w in xs]
                for xs in cur_neg
            ],
            "impl_pairs": [[{"in": format_word(u), "out": format_word(v)} for u, v in xs] for xs in cur_impl],
        }


def main() -> None:
    t_all = time.perf_counter()
    T = FoldedTransducer()
    xs = orbit_196_list(2020)
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)
    out_path = ev_dir / "ice_dfa_synthesis.json"

    results: Dict[str, object] = {"direct_all_width": {}, "ice_cegar": {}}

    def save_checkpoint() -> None:
        results["total_elapsed_s"] = round(time.perf_counter() - t_all, 3)
        out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("=== 0. Sanity Check: DirectAllWidthSolver WITHOUT F-disjointness (must find W!) ===")
    s2_ctrl = DirectAllWidthSolver(T, K=2).solve(
        enforce_F_disjoint=False, require_nonempty=True, positive_words=[encode_int(196)], time_limit_s=30.0
    )
    print("  Control K=2 (no F-disjoint):", {k: v for k, v in s2_ctrl.items() if k != "dfa"})
    assert s2_ctrl["feasible"] and s2_ctrl["verified_closed"]

    print("\n=== 1. Direct All-Width Query: ANY Nonempty Closed Safe L ⊆ W \\ F (ALL widths!) ===")
    for K, tlim in [(1, 30.0), (2, 120.0)]:
        print(f"  Solving direct all-width ANY nonempty L ⊆ W \\ F for K={K} interior states...", flush=True)
        res = DirectAllWidthSolver(T, K=K).solve(
            enforce_F_disjoint=True,
            require_nonempty=True,
            positive_words=(),
            time_limit_s=tlim,
            symmetry_break=False,  # 100% raw exact check!
        )
        print(f"  Result K={K} (ANY nonempty):", {k: v for k, v in res.items() if k != "dfa"}, flush=True)
        results["direct_all_width"][f"any_nonempty_K{K}"] = {k: v for k, v in res.items() if k != "dfa"}
        if res["feasible"]:
            (ev_dir / f"found_lychrel_dfa_K{K}.json").write_text(json.dumps(res["dfa"], indent=2), encoding="utf-8")
            print(f"  !!! FOUND CLOSED SAFE REGULAR INVARIANT AT K={K} !!!")
        save_checkpoint()

    print("\n=== 2. ICE-CEGAR Synthesis & Bounded-State No-Go Certificates (Single DFA, P=1) ===")
    pos_x0 = [encode_int(xs[t]) for t in range(25)]
    pos_x1999 = [encode_int(xs[1999]), encode_int(xs[2000]), encode_int(xs[2001])]

    for anchor_name, pos_words, K_list, tlim in [
        ("orbit_x0_24", pos_x0, [2, 3, 4, 5], 90.0),
        ("anchor_x1999", pos_x1999, [2, 3, 4], 90.0),
    ]:
        for K in K_list:
            print(f"\n--- ICE-CEGAR: {anchor_name}, K={K}, P=1 ---", flush=True)
            learner = IceCegarLearner(T, K=K, period=1)
            r = learner.run_cegar(
                [pos_words],
                [[]],
                max_rounds=70,
                per_round_time_s=20.0,
                total_time_s=tlim,
            )
            key = f"{anchor_name}_K{K}_P1"
            summary = {k: v for k, v in r.items() if k not in ("raw_sample", "dfas")}
            if r["verdict"] == "UNSAT":
                print(f"  UNSAT proved for {key}! Extracting bounded MUS (25s cap)...", flush=True)
                p_s, n_s, i_s, nw = r["raw_sample"]
                mus = learner.minimize_unsat_core(p_s, n_s, i_s, nw, budget_s=25.0)
                summary["mus"] = mus
                print(
                    f"  MUS ({key}): verified_no_sym={mus['verified_without_symmetry_breaking']}, "
                    f"|pos|={[len(x) for x in mus['pos_words']]}, "
                    f"|neg|={[len(x) for x in mus['neg_words']]}, |impl|={[len(x) for x in mus['impl_pairs']]}",
                    flush=True,
                )
            elif r["verdict"] == "PROVEN_INVARIANT":
                (ev_dir / f"invariant_{key}.json").write_text(json.dumps(r["dfas"], indent=2), encoding="utf-8")
                print(f"  !!! PROVEN ALL-WIDTH INVARIANT FOR {key} !!!", flush=True)
            else:
                print(f"  Verdict ({key}): {r['verdict']} in {r.get('elapsed_s')}s", flush=True)
            results["ice_cegar"][key] = summary
            save_checkpoint()

    print("\n=== 3. ICE-CEGAR Mod-6 Periodic Family Synthesis (P=6) ===")
    pos_mod6_x0: List[List[Tuple[int, ...]]] = [[] for _ in range(6)]
    for t in range(42):
        pos_mod6_x0[t % 6].append(encode_int(xs[t]))
    pos_mod6_1999: List[List[Tuple[int, ...]]] = [[] for _ in range(6)]
    for t in range(1999, 2005):
        pos_mod6_1999[t % 6].append(encode_int(xs[t]))

    for fam_label, pos_m6, K_list in [
        ("orbit_x0_41", pos_mod6_x0, [2, 3]),
        ("anchor_x1999_2004", pos_mod6_1999, [2]),
    ]:
        for K in K_list:
            print(f"\n--- ICE-CEGAR Mod-6: {fam_label}, K={K}, P=6 ---", flush=True)
            learner = IceCegarLearner(T, K=K, period=6)
            r = learner.run_cegar(
                pos_m6,
                [[] for _ in range(6)],
                max_rounds=50,
                per_round_time_s=20.0,
                total_time_s=100.0,
            )
            key = f"{fam_label}_K{K}_P6"
            summary = {k: v for k, v in r.items() if k not in ("raw_sample", "dfas")}
            if r["verdict"] == "UNSAT":
                print(f"  UNSAT proved for {key}! Extracting bounded MUS...", flush=True)
                p_s, n_s, i_s, nw = r["raw_sample"]
                mus = learner.minimize_unsat_core(p_s, n_s, i_s, nw, budget_s=25.0)
                summary["mus"] = mus
                print(
                    f"  MUS ({key}): verified_no_sym={mus['verified_without_symmetry_breaking']}, "
                    f"|pos|={[len(x) for x in mus['pos_words']]}, "
                    f"|neg|={[len(x) for x in mus['neg_words']]}, |impl|={[len(x) for x in mus['impl_pairs']]}",
                    flush=True,
                )
            elif r["verdict"] == "PROVEN_INVARIANT":
                (ev_dir / f"invariant_{key}.json").write_text(json.dumps(r["dfas"], indent=2), encoding="utf-8")
                print(f"  !!! PROVEN MOD-6 INVARIANT FOR {key} !!!", flush=True)
            else:
                print(f"  Verdict ({key}): {r['verdict']} in {r.get('elapsed_s')}s", flush=True)
            results["ice_cegar"][key] = summary
            save_checkpoint()

    print(f"\nSaved all synthesis & No-Go results to {out_path} in {results['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
