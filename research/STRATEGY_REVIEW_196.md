# Strategy review for 196

16 December 2026 · [Working plan](LYCHREL_PLAN.md) · [Width induction](WIDTH_INDUCTION.md) · [Ordered ancestry](ORDERED_ANCESTRY.md) · [Control replay](checkpoint_controls.py)

**Recommendation. Keep one main proof objective.** Find a property of ordered mirror sums that contains a verified checkpoint of 196, rules out a failure before the next checkpoint and is preserved there. Work on closure first. The proof has to exclude a single isolated failure, however late.

The project has repeatedly moved from an exact reformulation to another before proving any such preservation statement. The project [identified this in the earlier review](REDIRECT_2026_12_15.md). I made the same mistake in recommending more overlap as the next objective. A longer description of the current integer does not imply any particular property of the next integer.

## The fixed proof obligation

Use decimal reverse-and-add T. A row consists of the ordered mirror sums, with an odd center counted twice. The first sum uses the units and leading digits. A checkpoint is the input immediately before the width grows. Let R take it to the next checkpoint. A block is one growth followed by zero to four stays. Call a checkpoint bad if any stay input in that block has all sums below 10. A growth input cannot have all sums below 10.

Take A to be the row of T^2115(196). Its width is 882, its outer sum is 12 and it is a checkpoint. The [finite base and first-failure reduction](../formal/Continuum/FirstDepth.lean) cover all earlier times and both kinds of palindrome hit. For the induction it is enough to exhibit a set I of legal checkpoint rows with

    A ∈ I                 base
    I ∩ Bad = ∅           safety through this width
    R(I) ⊆ I              closure through every width

The ordered row fixes the next integer and hence the entire block. Splitting it into individual starting digits gives no additional information about the future. Preserve the odd or even center. A proof may add time or other state if it explicitly initializes and updates it. The [existing Lean theorem](../formal/Continuum/WidthReturn.lean) starts at 887. To use the later anchor, apply its all_safe lemma after 2115 and the finite base before then, or include the earlier checkpoint chain in I.

Equivalently, for B the complement of I among legal checkpoints, prove Bad ⊆ B, R⁻¹(B) ⊆ B and A ∉ B. Forward induction and ordered backward ancestry are two ways of proving **one statement**. The backward version needs an overestimate of the bad set that excludes A. It does not require enumerating the exact set of all future failures or proving a maximum delay for unrelated seeds.

A set defined as the orbit of A makes closure automatic and leaves safety untouched. A set defined as the forever-safe checkpoints makes safety automatic and leaves membership of A untouched. Neither counts as a solution.

## Why the latest overlap proposal is insufficient by itself

[Eleven complete carry layers](../formal/Continuum/CarryLift.lean) determine the present row at widths at least two. The next carry word is then deterministic. Once a proposed window is known to come from a genuine history, shifting by one and insisting on ten layers of overlap is just one ordinary update.

More generally, suppose a set of genuine histories is closed under shifting and avoids failure. Project it onto its final rows. For any projected row choose a witnessing history. Its shifted history witnesses membership of the unique next row. The projection is therefore closed and safe. Conversely a row invariant gives a history invariant by testing the final row. This argument concerns fixed, autonomous full histories. For a time-dependent rule include the time label in the projection. History can make a property easier to express, but the extra coordinates alone do not supply closure.

## Which results change the decision?

| Direction | Evidence | Role |
|---|---|---|
| Width induction with ordered backward tests | Exact block decomposition covers all five cases. [Parent reconstruction](../formal/Continuum/OrderedInverse.lean) identifies where parity choices remain. | Main proof. Test a proposed I against every legal transition. |
| Exact backward enumeration | The [independent automata audit](agent_results/2026-12-15_1752_one-carry/HANDOFF.md) reports a rise from 4 to 43,923 states by depth four. This is evidence about specific exact languages, not a lower bound on a safe invariant. | Use to generate counterexamples to I. Avoid constructing the whole predecessor hierarchy. |
| Uniform age or depth bound | The [independent depth study](agent_results/2026-12-15_2207_settle-196/proofs/depth_suffices_phase_transition.md) exhibits a failure of a reduced version. The actual large-width [sufficient condition](../formal/Continuum/DepthGate.lean) remains open. Heuristics do not refute it. | Pause. It asks for exclusions well beyond the seed we need. |
| Fourier energy and exterior credit | The proposed quadratic estimate [failed at step 406](LYC_022_025.md). Energy positivity is stronger than having one carry. | Use only if an estimate proves one of the three obligations. |
| Prefixes, fixed periodic residues, isolated patterns and density | [Substitutions](WIDTH_INDUCTION.md) defeat the specified modular summaries. The seven-width gap permits isolated hits. Other [prefix work](https://github.com/taco-jpg/p196-algorithm) also has incomplete coverage. | Tests or necessary conditions. No percentage of classes excluded measures proximity to a proof. |
| Explicit construction for another seed | The separate brief identifies the center compatibility problem. | Keep separate. A successful construction settles decimal existence. It needs a proved link to settle 196. |

## A fresh control for any proposed rule

Run `python -B -m research.checkpoint_controls` from the root. Compare the genuine checkpoint at step 291 of seed 1000206827388999999095750 with three genuine checkpoints of 196. The control hits its first carry-free row at 292 and a palindrome at 293. Each comparison ends with the growth out of the indicated checkpoint. Each corresponding 196 block passes the exact safety test.

| 196 checkpoint | Width | Consecutive matching transitions | Observations matched on each transition |
|---:|---:|---:|---|
| 4,022 | 1,679 | 15 | Growth flag, input residue modulo 99, outer sum, width parity |
| 7,232 | 3,014 | 28 | Growth flag and input residue modulo 99 |
| 8,322 | 3,468 | 43 | Growth flag |

At 4,022 and 291 the two outer sums are 17 and the residues are 55. Both then have outer sum 8 and residue 11. Only the control has lost every carry. These matches concern the listed summaries. They do not match absolute width, the full ordered carry words, or ancestry from 196. The control is only 131 digits at step 291, so a lower width cutoff can distinguish it. Also test the same-width substitutes at step 3,514. The controls are diagnostic. Passing them proves no invariant.

### First closure test, already falsified

Take I₀ to mean that the present block passes. Direct replay with [block and endpoint](width_return.py) gives the following exact transitions.

| Seed | Checkpoint time | Stays | Current block | Following block |
|---|---:|---:|---|---|
| 196 | 2,115 | 2 | passes | passes at 2,118 |
| Control above | 287 | 3 | passes | fails at 291, with one stay |

Thus I₀ has the base and safety properties, but fails closure. The control's block from 287 is a required rejection for an all-width closed safe set. An invariant restricted to large widths would need a different witness in its own domain. One cannot infer that the 196 block fails from the control.

## What the next investigation must deliver

1. **Use one exact checker.** Reuse the [folded-word transducer](agent_results/2026-12-15_1752_one-carry/experiments/folded_automata.py). Validate positivity, both centers, reflection, and every intervening stay. For a proposed regular I, search for an accepted bad block or an accepted checkpoint with a rejected successor, separately for each k. Fixed finite compositions can be checked as products of the transducer and recognizer with the center shifts retained. An empty finite sample is insufficient. Ensure the checker returns a genuine arithmetic witness on failure.
2. **Start with the weakest possible candidate.** Accept every checkpoint that passes its current block. It contains A and excludes Bad by construction. Its closure must fail on a path with a safe block immediately before a bad one. Make that failure a positive test of the checker. Then seek a rule that excludes the whole family of incoming failures, using the ordered inverse to explain which parent choices force rejection. Iterating “safe for one more block” only increases a cutoff.
3. **Require the refinement to generalize.** For a failed transition x → z, record the implication x ∈ I ⇒ z ∈ I. If z has a concrete path to Bad, x must be excluded. If x is reached from A, z must be included. Otherwise retain the implication without guessing a label. Seek a single structural rule covering the family, and test it on the other four block lengths and both parities. The principle is related to [learning inductive invariants](https://arxiv.org/abs/1709.07139). No termination guarantee for this orbit is assumed.
4. **Use a decision point.** For the next three daily dives stay with these obligations. Report a verified inclusion, a counterexample that refutes a precisely stated rule, or a proved obstruction to the proposed representation. If the only result is a larger recognizer or a longer safe prefix, stop expanding that representation and reassess it. No evidence currently guarantees that a small regular invariant exists. Keep the same proof objective if the representation changes.

The decisive positive result would be a finite, independently checkable closure proof for a nonempty safe family. Even if it missed A, an explicit legal member would already settle decimal existence. A proof for 196 additionally requires the base or a verified bridge into the family.
