# Theorem 1: Unconditional All-Width, All-Clock Impossibility of the Width-1 Mixed-Seam Wave (`w1_C0`)

**Wave:** $C_0 = [0]$, complementary tile $I_0 = [9, 0, 9, 18]$ (length $4$, center period $P = 4$ frames, return clock $4b$ frames for any $b \ge 1$).\
**Verifier script:** [verify_w1_allwidth_proof.py](../../../../../research/agent_results/mixed-seam-prefix/2026-12-16_1710_agent/experiments/verify_w1_allwidth_proof.py) (exit code 0, zero axioms beyond standard arithmetic).

## Statement
No nonempty finite decimal prefix $A \in \{0,\dots,18\}^n$ ($n \ge 1$) with physical outer sum $A[0] = 17$ can regenerate the width-1 mixed-seam center $C_0 = [0]$ perpetually — in particular, **no witness exists for any width $n \ge 1$, any return clock $b \ge 1$, any starting phase $p \in \{0,1,2,3\}$, or even aperiodically**.

## Proof (Finite Automaton + Exact Converse Decoupling + Infinite Descent)
1. **Exact right-suffix survival DP ($V[L][p]$):**
   For each length $L \ge 1$ and phase $p \in \{0,1,2,3\}$, define $V[L][p]$ inductively from raw polarity at $L=1$ via `suffix_step_gen(s, p)`, which enumerates **all** legal incoming left-boundary carries $(f_{\mathrm{in}}, F_{\mathrm{in}}, f_{2,\mathrm{in}}, F_{2,\mathrm{in}}) \in \{0,1\}^4$ (with $f_{\mathrm{in}}$ branching when $s[0]=9$ and $f_{2,\mathrm{in}}$ when $b_s[0]=9$). By soundness of this over-approximation, any prefix $A$ of length $n \ge L$ that survives at least $L$ frames starting from phase $p$ must satisfy $A[-L:] \in V[L][p]$.
2. **Computed finite sets:**
   Exact enumeration (`verify_w1_allwidth_proof.py`) yields:
   - $|V[L][0]| \in \{4, 5\}$ for all $L = 2..7$:
     - $V[3][0] = \{(0,9,18),\,(4,9,18),\,(5,9,18),\,(9,9,18)\}$,
     - $V[5][0] = \{(9,9,0,9,18),\,(13,9,0,9,18),\,(14,9,0,9,18),\,(18,9,0,9,18)\}$,
     - $V[7][0] = \{(d,9,18,9,0,9,18) : d \in \{0,4,5,9\}\}$.
3. **Base cases ($n \le 7$):**
   - For $n = 1$: $A = [17]$ fails frame 0 immediately ($q = [8,7] \implies b = [17,14] \implies u_2[-1] = 5 \ne 8 = \text{target}(0)$).
   - For $2 \le n \le 7$: no element of $V[n][0]$ begins with $17$ (`has17 = []` for all $n \in \{2,\dots,7\}$). Hence no prefix of length $n \le 7$ can survive $7$ frames from phase 0.
4. **Exact converse decoupling & descent ($n \ge 8$):**
   Suppose $A$ (length $n \ge 8$, $A[0] = 17$) survives perpetually starting from phase 0 (note: any perpetual orbit starting at phase $p \in \{1,2,3\}$ reaches phase 0 after $(4-p)$ frames, so reducing to phase 0 covers all phases without loss of generality).
   - Since $A$ survives $\ge 7$ frames, $A[-7:] \in V[7][0]$, so $A = A' + [9,0,9,18]$ with $\operatorname{len}(A') = n - 4 \ge 4$, $A'[0] = 17$, and $A'[-3:] \in V[3][0]$ (in particular $A'[-1] = 18 > 9$).
   - Exhaustive check over all $s \in V[7][0]$ and all legal incoming left carries mapping into $V[6][1]$ (`good = 4, bad = 0`) proves that the cut between $A'$ and $[9,0,9,18]$ **necessarily** satisfies $q[n-4] = 8 = \operatorname{exposed}(18)$, $b[n-3] = 1 < 9$ (matching $\text{mid\_hi}(0) = 0$), $u_2(b(A'))[-1] = 8 = \text{target}(0)$, and $F_2(z(A'))[-1] = 1 = \text{bit}(0)$.
   - Consequently, `cap(A', 0)` succeeds and $\operatorname{cap}(A, 0) = \operatorname{cap}(A', 0) + I_1$. Furthermore, tracking $V[7][0]$ across two frames into $V[5][2]$ shows every image is the exact complement of $V[5][0]$, so the same decoupling repeats at every subsequent frame: $A'$ survives perpetually starting from phase 0.
   - By induction (infinite descent on $n \mapsto n - 4$), any perpetual prefix reduces to length $n \le 7$, contradicting Step 3. $\blacksquare$

## Independent Corroboration
- At period $P = 4$ pairs (2 frames), `tile = [9,0,9,18]` lies in the same 4-pair ring orbit as $D = [1,17,17,1]$, independently ruled out for all widths by `formal/Continuum/MixedInterior.lean` and reproduced by `strip_rigidity_turbo.py` (`UNSAT` in 0.12s at `free = 6`).
- Direct Z3 `QF_BV` 4-frame return sweep (`test_short_waves.py`) independently verified `UNSAT` for all $n = 2..13$.
