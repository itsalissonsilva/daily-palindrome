# Energy persistence for the decimal 196 orbit

15 December 2026 · [Daily plan](LYCHREL_PLAN.md) · [Initial Fourier note](FOURIER_196_2026-12-15.md) · [Reproduction](energy_tail.py)

**Open claim.** Write x₀ = 196, xₜ₊₁ = T(xₜ) = xₜ + reverse(xₜ). Is Q(xₜ) > 9S(xₜ) for every t ≥ 261? A positive answer would solve the decimal 196 problem. A negative answer would refute this specific cutoff. Low energy alone does not imply a hit.

## What is proved

For a positive integer n of width L with digits dᵢ in units-first order, set pᵢ = dᵢ + d_{L−1−i}. Include all L positions, with a doubled center at odd width. Write S = Σpᵢ > 0, Q = Σpᵢ² and G = Q − 9S. The polynomial P(z) = Σpᵢ zⁱ has P(1) = S and its mean squared magnitude over the Lth roots of unity is Q. Expanding the square, only equal indices survive the average. All proofs and checks use exact integer sums.

### The exceptional case needs no additional conjecture

By the [decimal criterion](../formal/Continuum/Criterion.lean), if y = T(n) is palindromic, one of the following holds.

1. Every pᵢ ≤ 9. Summing pᵢ² ≤ 9pᵢ gives **Q(n) ≤ 9S(n)**.
2. Every pᵢ is 0 or 11. With incoming carry cᵢ in {0,1}, write pᵢ = 11bᵢ. Then the output digit is bᵢ + cᵢ and the outgoing carry is bᵢ. Even the appended digit is at most 1. Every digit of y is at most 2, so every mirrored sum of y is at most 4. Consequently **Q(y) ≤ 4S(y)**.

The second case requires Q(n) = 11S(n), but equality by itself does not force that case. For example x₁₀ = 18211171 has Q = 484 and S = 44. Its successor is 35322452.

[Energy.lean](../formal/Continuum/Energy.lean) proves `decimal_energy_dichotomy`, checks positive steps 1 through 261 by kernel reduction (`decimal_196_initial`), and proves the implication `decimal_energy_reduction`. For a putative hit at j ≥ 262 both j−1 and j are in the conjectured tail. The two alternatives contradict the proposed bound at those two indices respectively. The equality Q = 11S may recur arbitrarily often without invalidating this argument.

### A sufficient test for the next step

[EnergyTransfer.lean](../formal/Continuum/EnergyTransfer.lean) proves `decimal_energy_transfer`. It needs no incoming carry history beyond the previous column. For each i form a set Aᵢ of possible output digits.

* At i = 0 use p₀ mod 10.
* If pᵢ₋₁ < 9 the carry is zero. If pᵢ₋₁ > 9 the carry is one. At equality allow both. Add that bit to pᵢ and reduce modulo 10.
* For a candidate output width w = L+1 take A_L = {1}. For width L use only the original positions.

With f(u) = u(u−9), define

    B(w) = Σ_{i=0}^{w−1} min { f(a+b) : a ∈ Aᵢ, b ∈ A_{w−1−i} }.

At the real width, each actual pair is available, hence G(T(n)) ≥ B(w). Independent minimization is safe even when the choices cannot all coexist, including at the center. If both B(L) and B(L+1) are positive, the successor satisfies the required inequality. Only the bound for the real width is needed if the overflow is known.

The two proofs completed a 22-job Lean build. The explicit type checks passed. The three energy declarations and the finite prefix reported only propext, Classical.choice and Quot.sound. The scheduled pipeline retains its separate certification gate.

## Bounded results

The scan covers **inputs 0 through 100,000** with x₀ = 196. The last input has 41,490 digits. No ratio or transform is rounded when testing signs.

| Quantity | Observed indices or value |
| --- | --- |
| G ≤ 0 | 5, 11, 15, 19, 30, 35, 40, 93, 260 |
| Last failure | G(x₂₆₀) = 7952 − 9·884 = −4 |
| Minimum Q/S for 261 ≤ t ≤ 100,000 | 17220/1816 ≈ 9.48238 at 545 |
| Q = 11S | 10, 16131 and 24821. All three inputs have a pair outside {0,11}. |
| B(L) or B(L+1) ≤ 0 for 260 ≤ t < 100,000 | None |
| Smallest B(w)/L across both estimates | 608/236 at input 544 for w = 237 |

The cutoff was selected from the first 10,001 observations. The remaining 90,000 are a follow-up check for G, not an induction. The B tests were developed during this investigation.

## Three failed induction arguments

The [script](energy_tail.py) reconstructs all comparisons from the orbit and verifies the exact equalities. The comparisons concern positivity of G. None is a counterexample to the conjecture about the actual orbit.

1. **Single observation.** At t = 544, swap mirrored columns at the zero-based position pairs (43,79), (67,103) and (12,48). The new input has the same outer twelve digits at both ends, digit counts in each position class modulo 36, all 36 corresponding Fourier samples of the digit polynomial, and the same histogram of mirrored sums. Both have (S,Q) = (2060,23732). The successor gaps are +876 and −92. Thus no universally valid next-step guarantee using just those data can accept the real input here.
2. **Two consecutive observations.** Begin at 543 and swap equal-length blocks at both ends as recorded in `lifted_collision`. At 543 and 544 the two paths match the outer twelve digits, length, and the histograms of both digits and mirrored sums within every position class modulo 12. Both paths have gaps 5220 then 5192. The next gaps are +876 and −8. Requiring a genuine predecessor with those summaries still leaves an unsafe path for the energy inequality.
3. **Local frequencies and both bounds.** At 401, the comparison in `triple_collision` matches the outer fourteen digits, width, residue modulo 99, digit histogram, counts of every ordered consecutive block of one, two or three mirrored sums, and both scores (4412,2392). Its gap sequence is 1060, 4576, 4220, 3406, 2916, −28. The real sequence is 1060, 4576, 4220, 3446, 3284, 892. A predicate depending only on these matched data, accepting x₄₀₁ and closed under T on every accepted input, would have to accept the negative-gap state. Therefore it cannot entail G > 0. This excludes that specific kind of induction, even though the one-step estimate is valid.

## A restriction that removes these comparisons

The first comparison inputs in the three constructions have no positive predecessor. This is a finite calculation, separate from the Lean theorems. For a target y test input widths L = length(y) and L = length(y) − 1, the latter only when the leading digit is 1. Start with carries (0, growth). At mirrored positions i and j = L−1−i, given incoming low carry a and outgoing high carry b, try p in 0..18, excluding zero at the outside. Require (p+a) mod 10 to equal yᵢ. The next state is (⌊(p+a)/10⌋, yⱼ + 10b − p), with both components bits. Adjacent columns must share the intervening carry. A single center must use an even sum and consistent carries. Every actual predecessor survives this scan.

| Comparison start | First impossible column, same width | First impossible column, growth |
| --- | --- | --- |
| 544, one observation | 14 | Leading digit rules it out |
| 401, triples | 0 | 13 |
| 543, two observations | 0 | 63 |

Columns are zero-based. The real orbit controls all survive. The two-observation comparison has a genuine step from its 543 row to its 544 row, but the 543 row itself cannot be extended backward. A different earlier row producing the same 544 row is not excluded by this calculation. Check whole chains before drawing conclusions about a projected state.

## What remains

Prove a lower bound on G for the actual orbit at unbounded times, or find a failing index. The one-step estimates do not reproduce their own hypotheses. Search for replacements for the three comparisons that have consistent predecessor digits across several steps. Seek a restriction that is preserved when one more width change is allowed. Keep the prefix work as an independent route.

## Replay

From the repository root with the pinned Lean toolchain on PATH, run `lake build` in `formal/`, then `python -B -m unittest discover -s tests -q` from the root. The long scan uses NumPy and takes substantially longer than the standard tests.

```text
python -B research/energy_tail.py --through 100000
```

The main experiment uses an exact last-non-9 carry scan. It compares against integer reversal on the first 600 inputs and a scalar bound on the overlapping range. The standard tests use the Python standard library and require no NumPy. The companion `fourier_probe.py` reproduces the original 10,000-step pilot.
