# Approach 1 — Inductive Invariants

**Status summary:** No all-time safe inductive invariant for 196 was found (**unresolved**). All local outer-window, arbitrary-modulus, finite-history ($m \le 6$), carry-count/digit-sum enriched, and fixed-width interior witness-block invariant schemes are **refuted** (with explicit paper proofs and verified finite witnesses). Furthermore, stress-testing the local Energy Persistence scalar invariant $G = Q - 9S$ against world-record delayed palindromes ($d = 261, 293$) demonstrates that $G > 0$ and one-step bounds $B(L), B(L+1) > 0$ can hold for 157–169 consecutive steps at width $L = 131$ before collapsing to a palindrome in 2 steps (**finite computation**).

> **Verification note:** Lean verification of the drafted file [`lean/Line1WindowObstructions.lean`](lean/Line1WindowObstructions.lean) was intentionally deferred per user instruction to prioritize exhaustive mathematical exploration. Consequently, all new claims below are labeled **paper proof**, **finite computation**, **refuted**, or **unresolved** — never *Lean-checked* (only pre-existing `formal/Continuum/*` theorems are Lean-checked).

---

## 1. Exact Claims and Quantifiers

### Claim 1.1 — Universal Closure-Based Obstruction Principle (**paper proof**, new)
Let $\pi : \mathbb{N} \to \alpha$ be any observation map, $m \ge 1$ a history length, $H_\pi^{(m)}(n) := [\pi(n), \pi(T(n)), \dots, \pi(T^{m-1}(n))]$, and $N \ge 0$ any start time on the 196 orbit.
If there exist $t \ge N$, $z \in \mathbb{N}$, and $d \ge m$ such that
$$H_\pi^{(m)}(z) = H_\pi^{(m)}(x_t) \quad\text{and}\quad \operatorname{IsPalindrome}_{10}(T^d(z)),$$
then **no** predicate $I : \alpha^m \to \mathrm{Prop}$ can simultaneously satisfy:
1. *(Seed)* $I(H_\pi^{(m)}(x_N))$,
2. *(Closure)* $\forall n,\, I(H_\pi^{(m)}(n)) \implies I(H_\pi^{(m)}(T(n)))$, and
3. *(Safety)* $\forall n,\, I(H_\pi^{(m)}(n)) \implies \neg \operatorname{IsPalindrome}_{10}(T^m(n))$.

*(Proof: Closure propagates $I$ from $x_N$ to $x_t$, transfers to $z$ by observation equality, and propagates $d - m$ steps from $z$ to $T^{d-m}(z)$, contradicting safety at $T^m(T^{d-m}(z)) = T^d(z)$.)*

### Claim 1.2 — Universal Arbitrary-Modulus Residue Filling (**paper proof**, new; generalizes `Continuum/Residues.lean` from $M = 99$ to all $\gcd(10, M) = 1$)
For every modulus $M > 0$ with $\gcd(10, M) = 1$, every $a, k \in \mathbb{N}$, and every target residue $r < M$, there exists $u < M$ such that
$$(a + 10^k \cdot u) \equiv r \pmod M.$$
**Consequence:** Any single-step window observation `(len, top_k, bot_k, mod M)` with $\gcd(10, M) = 1$ can be matched by a 1-step carry-free palindrome impostor $z$ at any orbit step $x_t$ whose width satisfies $L(x_t) \ge 2k + 2\lceil\log_{10} M\rceil + 2$. Verified computationally up to $M = 39{,}996{,}400{,}000{,}000$ at $t = 1429$ ($k = 14, L = 593$) (**finite computation**).

### Claim 1.3 — Refutation of Enriched 2-Step Observations (`carry_count` + `digit_sum`) (**finite computation**, **refuted**, new)
In the pre-existing `Continuum/Window.lean` collision at $t = 23$ (`900544455998` vs. `900502875998`), both integers agree on `(len=12, top4, bot4, mod 99, digit_sum=62, overflow=1, lo/hi_carries_4, non011_count=12)` and are separated by `carry_count` at obs 0 (`9` vs. `10`) and `digit_sum` at obs 1 (`43` vs. `34`).

We **refute** upgrading `Window.history4` with those separating features at $t = 29$ ($L = 15$):
- $x_{29} = 755127757721546$,
- $z = 755116865741546$.
Both share the exact tuple `(len=15, top4=[7,5,5,1], bot4=[6,4,5,1], mod 99, digit_sum=71, carry_count=11)` at step 0 **and** `(len=16, top4, bot4, mod 99, digit_sum=43)` at step 1, while $T^2(z)$ is a palindrome and $T^2(x_{29})$ is not. Thus no sound 2-step rule over `(obs_4, digit_sum, carry_count) × (obs_4, digit_sum)` can cover the 196 orbit.

### Claim 1.4 — Multi-Step Window History Obstructions ($m = 3$ direct, $m = 6$ via closure) (**finite computation**, **refuted**, new)
- **Direct $m = 3$ collision at $t = 67$ ($L = 33$):**
  $z = 159876100000000000000067009977805$ matches `observation(n, 4)` $= (\text{len}, \text{top}_4, \text{bot}_4, n \bmod 99)$ across **3 consecutive steps** $x_{67}, x_{68}, x_{69}$, and $T^3(z)$ is immediately palindromic.
- **Closure-based $m = 6$ collision at $t = 156$ ($L = 69$):**
  $z = 159430683405000000000000000000000000000000000000000000470959447504495$ matches `observation(n, 4)` across **6 consecutive steps** $x_{156}, \dots, x_{161}$, and reaches a palindrome at step $d = 10$. By Claim 1.1, **no** closed, safe inductive invariant over 6-step `(len, top4, bot4, mod 99)` histories can start at any $N \le 156$.
- Also found 93 two-step collisions with $k \ge 5$, reaching $k = 14$ at $t = 1428$.

### Claim 1.5 — Refutation of Candidate Positive Invariants & Stress-Test of Scalar Energy Persistence (**finite computation**, **refuted**, new)
1. **Simple global/carry hybrids fail:**
   - `11 | n ∧ 3 ∤ n`: fails safety at `110 → 121` ($d = 1$).
   - Exact 1-step safe set `{n : ¬Free(n) ∧ ¬Special(n)}`: fails closure at `5 → 10 → 11` ($d = 2$).
   - `11 | n ∧ 3 ∤ n ∧ Has(W × W)` ($W = \{6,7,8,16,17,18\}$): fails closure on `88` (`88 → 176 → ... → 44044` at $d = 6$) and drops off 196 at $t = 0 \to 1$.
2. **Stress-test of the local `ENERGY_PERSISTENCE` scalar invariant $G(n) = Q(n) - 9 S(n) = \sum p_i(p_i - 9)$:**
   - On `1186060307891929990` ($d = 261$, $L = 119$ palindrome), $G(x_t) > 0$ holds for **169 consecutive steps** ($t = 91..259$) and both `EnergyTransfer` bounds $B(L) > 0, B(L+1) > 0$ hold for **97 consecutive steps** right up to $t = 258$ ($L = 118$, $G = +1548$, $B(L) = +1780$, $B(L+1) = +214$), before crashing from $G = +1824$ ($t = 259$) to $G = -1684$ ($t = 260$) and hitting a palindrome at $t = 261$.
   - On `1000206827388999999095750` ($d = 293$, $L = 132$ palindrome — **wider than 196 at its $t = 261$ anchor $L = 116$**), $G > 0$ holds for **157 consecutive steps** ($t = 135..291$, peaking at $G = +5640, G/L = +43.05$ at $d - 4$) and both $B(L), B(L+1) > 0$ hold for **86 consecutive steps** up to $d - 3$ ($t = 290$), before crashing from $G = +2128$ to $G = -1896$ in one step via `p_i ∈ {0..4, 10..14}` alignment.
   - **Non-uniqueness of $Q - 9S$:** On 196 ($t = 0..400$), `Q - 9S` last dips $\le 0$ at $t = 260$ ($B \le 0$ at $t = 259$), whereas the simpler additive potential `Hinge(p) = max(0, p - 9)` (and `SharpW`) **never** dips $\le 0$ on $t \ge 0$, has $B(L), B(L+1) > 0$ for all $t \ge 15$, and still rules out both Case I (at $t$) and Case II (at $t + 1$, where all $p'_i \le 4 \implies \text{Hinge} = 0$).

---

## 2. Supporting Files & Distinction from Prior Art

- **Prior art replicated/audited:** Verified all 12 pre-existing `formal/Continuum/*` modules (no soundness bugs); reproduced `t = 23` collision from `Continuum/Window.lean` and `Continuum/Residues.lean`; reviewed `P196.Sprint.Agent03.EnrichedNoGain` (which addresses unguarded enrichment of the *forward* $k$-column prefix abstraction, distinct from our exact-integer multi-step/arbitrary-modulus/closure window obstructions) and `ENERGY_PERSISTENCE.md` / `LYC_011_018.md`.
- **New scripts & evidence in this run:**
  - `experiments/line1_invariants_probe.py` — $t = 23$ dissection, $t = 29$ enriched collision, arbitrary-$M$ testing, positive-invariant counterexamples.
  - `experiments/phase3_deep_dive.py` — $m = 3$ ($t = 67$) and $m = 6$ ($t = 156$) collision construction.
  - `experiments/explore_energy_and_unbounded_case2.py` (Part 2) — $G = Q - 9S$, $B(L), B(L+1)$ stress-tests on $d = 24, 55, 261, 293$ and potential comparison on 196.
  - `evidence/line1_witnesses.json` — exact JSON record of `t = 29`, `t = 67`, `t = 156` impostors.
  - `lean/Line1WindowObstructions.lean` — drafted Lean 4 formalization of Claims 1.1–1.4 (**not Lean-checked**; deferred at user's request).

---

## 3. Failed Alternatives & Smallest Remaining Proof Obligation

- **Failed alternatives:** Outer $k$-digit windows, residue classes $\bmod M$ ($\gcd(10, M)=1$), `digit_sum`, `carry_count`, $m$-step window histories ($m \le 6$), fixed-width interior block families ($w \le 3$, see `03-carries.md`), and one-step scalar energy bounds $B(L), B(L+1) > 0$ (which fail closure on real 131-digit orbits like `1000206827388999999095750`).
- **Smallest remaining proof obligation:** Construct a **genuinely global, self-reproducing invariant** $I(x_t)$ (not factoring through outer windows, finite histories, modular residues, or 1-step additive statistics) that is provably closed under $T$ on the actual 196 orbit and excludes both `Free` and `Special`. Our statistical audit of 196 ($t = 100..1499$, 234,639 half-columns; see `03-carries.md`) shows 196 follows the generic RAA stationary distribution with no obvious algebraic invariant beyond $11 \mid x_t$ ($t \ge 3$) and $x_t \equiv 196 \cdot 2^t \pmod 9$.
