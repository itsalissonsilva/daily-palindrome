# The Daily Palindrome · Phase VII working plan

The [proof map](ghi/README.md) separates research priorities from daily verification. Use the block IDs to record which premise a new result supplies.

The [research blocks](RESEARCH_BLOCKS.md) connect the daily results to decimal existence, universal termination and the decision for 196. The [Lean reductions](../formal/Continuum/Settlement.lean) give the precise proof obligations for each branch.

## 23 December 2026 · LYC-051 certified in cycle 93

**Acceptance criterion and evidence.** For every positive decimal input whose reverse-and-add step grows in width, verify a twelve-symbol code with reflected exceptional symbols and exact recovery of each output mirror sum. Separately check the four integer growth graphs and their path-count inequalities, without treating those finite graph checks as a proof about the 196 orbit. The Python suite passed 263 tests, the pinned Lean build passed 111 jobs, and the empirical gate checked 965 reachable groups with no counterexample. The exact declaration `Continuum.decimal_growth_code` passed with certificate `336c09e3781df5297e96e8ac158407cf2376d695729757a794b25cd39e5181c2`. Its axiom report contained only `propext`, `Classical.choice` and `Quot.sound`, with no sorry or unexpected axiom. Cycle 93 published [Volume 93](../dispatches/volume_93_2026-12-23.md) and advanced the state to cycle 94. Site version 86 deployed to the existing public audience at `https://dailypalindrome.net`.

**Remaining gap and next target.** The code reconstructs mirror sums after one growth, while the path-count bound applies to a relaxed family of histories and cannot exclude a specific future state of 196. LYC-052 is ready behind LYC-051. Audit the all-width necessity of nonnegative alternating remainders, the constructive converse and the width-one exception before the next daily cycle.

## 22 December 2026 · LYC-050 certified in cycle 92

**Acceptance criterion and evidence.** Verify that one fixed deterministic folded-word classifier with at most three interior states cannot keep a productive leading state for every even row of any positive decimal orbit while rejecting the specified short routes to a carry-free row. Check the 18 one-letter cases, the 190 leading and final letter cases, and the 413-position two-row control under its separate hypotheses. The Python suite passed 263 tests, the pinned Lean build passed 111 jobs, and the empirical gate checked 190 cases with no counterexample. The exact declaration `Continuum.decimal_three_state_all_seeds` passed with certificate `fa96b51ff4ba410713d44ccf2606eb240930f69707e9ebc65aef4c70b0fa0ba1`. Its axiom report contained only `propext`, `Classical.choice` and `Quot.sound`, with no sorry or unexpected axiom. Cycle 92 published [Volume 92](../dispatches/volume_92_2026-12-22.md) and advanced the state to cycle 93. Site version 85 deployed to the existing public audience at `https://dailypalindrome.net`.

**Remaining gap and next target.** The finite rejection tables support the Lean theorem, while the 413-position cover excludes a distinct local entry rule and does not extend the three-state bound to larger automata. This result does not decide whether the actual 196 orbit reaches a palindrome. LYC-051 is ready behind LYC-050. Audit its twelve-symbol growth code, reflected reconstruction and separate integer path bounds before the next daily cycle.

## 21 December 2026 · LYC-049 certified in cycle 91

**Acceptance criterion and evidence.** Verify that two substitutions at the exact step-2000 anchor preserve the complete ordered carry signature, predecessor residues and the precise positions of pair sums 0, 1, 5, 9, 13 and 17, while two genuine additions from the substituted rows reach a carry-free row. Replay the independent step-2033 control with its own predecessor width. The Python suite passed 263 tests, the pinned Lean build passed 109 jobs, and the empirical gate checked four substitutions with no counterexample. The exact declaration `Continuum.decimal_marked_chain` passed with certificate `ce370b0b7311154642dd1bcd9e48d6f9ae683077f6b4849bd4930285ad67a14d`. Its axiom report contained only `propext`, `Classical.choice` and `Quot.sound`, with no sorry. Cycle 91 published [Volume 91](../dispatches/volume_91_2026-12-21.md) and advanced the state to cycle 92.

**Remaining gap and next target.** The step-2033 replay is finite evidence, while the Lean theorem refutes the specified invariant through the step-2000 anchor. Neither substitution is a step on the actual 196 orbit, so the existence of a palindrome on that orbit remains open. LYC-050 is ready behind LYC-049. Audit the all-seed three-state theorem, its finite rejection tables and the distinct 413-position control before the next daily cycle.

## 20 December 2026 · Decimal existence

[Review, new route constraints and proof plan](EXISTENCE_REVIEW.md) · [Reproducible check](return_joins.cjs)

I would first test whether a nonempty family of finite symmetric middles is closed under the exact return for signal `0001`. In the ten-column graph, each block of nine consecutive routes must include route 3 or 13, or both 8 and 12. This condition applies to an eventual tail and leaves the reflected center unresolved. The independent alternative is to test whether one physical exterior can supply a growing GSSS center for a repeating 12-round schedule. The daily verification order stays unchanged.

## 20 December 2026 · LYC-048 certified in cycle 90

**Acceptance criterion and evidence.** The exact step-2000 anchor supports two substitutions with matching complete ordered carry signatures and predecessor residues. Two genuine additions from the substituted rows reach a carry-free row, but the substitutions are not steps on the 196 orbit. The empirical gate replayed two substitutions with no counterexample. The full Python suite passed 263 tests, the pinned Lean build passed 109 jobs, and the exact declaration `Continuum.decimal_alias_chain` passed with certificate `32fe5db00cefe52e2a35d01e893179e4a089f16a1b9743f965de8f6fb2e47080`. Its axiom report contained only `propext`, `Classical.choice` and `Quot.sound`, with no sorry. Cycle 90 published the Sunday outlook before Volume 90 and advanced the state to cycle 91.

**Remaining gap and next target.** This theorem excludes one proposed invariant for 196 and does not settle whether the actual 196 orbit reaches a palindrome. LYC-049 is now ready. Audit its six marked pair sums, the step-2033 control and the reconstruction scope, then keep LYC-050 queued behind it. The deferred energy branch remains separate.

18 December 2026 · Daily milestones · [Energy investigation](ENERGY_PERSISTENCE.md) · [Literature review](LYCHREL_LITERATURE.md) · [Reproducible pilot](lychrel_probe.py)

## 18 December 2026 · LYC-048 verification and cycle 89 timeout

**Acceptance criterion.** Starting from the exact step-2000 row of 196, verify two substitutions at fixed time labels that preserve the complete ordered carry signature and predecessor residues, then check that two genuine additions reach a carry-free row. Keep the substitutions separate from additions on the 196 orbit. The existing [integer replay](persistence_review.py) and [Lean theorem](../formal/Continuum/AliasChain.lean) address this criterion, while LYC-049 adds six exact pair-sum markers as the immediate successor.

**Evidence and publication state.** The full Python suite passed 263 tests and the pinned Lean build passed 109 jobs. Cycle 89 checked two empirical substitutions with no counterexample, but its exact declaration probe timed out at the former 60-second limit. It recorded LYC-048 as retryable and withheld Volume 89. I raised the probe limit to 300 seconds, then directly checked `Continuum.decimal_alias_chain`. The exact declaration passed with certificate `32fe5db00cefe52e2a35d01e893179e4a089f16a1b9743f965de8f6fb2e47080`, no sorry, and only `propext`, `Classical.choice` and `Quot.sound`. This direct check did not repair the recorded cycle or publish a volume. I requeued LYC-048 for cycle 90, with LYC-049 still behind it. No public site artifact changed on 18 December. The substitution chain limits one class of invariants, while the existence of a palindrome on the 196 orbit remains open.

## Alternative direction · 17 December 2026 · Universal termination

[Working proofs](UNIVERSAL_TERMINATION.md) · [Decimal controls](termination.py) · [Tests](../tests/test_termination.py) · [Earlier construction search](MULTI_PAIR_RETURN.md)

**Open problem.** Does every finite positive decimal seed eventually reach a palindrome after at least one addition? Restarting at any later integer would force infinitely many hits on every orbit. By the [palindrome criterion](../formal/Continuum/Criterion.lean), this is equivalent to infinitely many additions with no carries on every orbit. One seed with only finitely many carry-free additions would refute it, even if that seed had already visited a palindrome.

**What changed on 17 December.** I obtained a family of genuine palindrome hits followed by arbitrarily long delays, a proof excluding strict descent by a sum of single-column costs plus a finite correction, and a uniform bound on how often six successive additions can have few carries. At the first free row of the delayed control the surrounding counts are 69, 0 and 72. The missing step is to force the carries in all columns to disappear at the same time. These working proofs await independent review.

**Research decision.** Pursue termination on complete ordered rows. First test whether adjacent sums can support a decreasing quantity. Keep the converse in view. Eventual occupancy of every time class by carries on one finite orbit suffices for existence. The two-pair computation excludes phase-zero returns of the chosen five-position center at lengths 18 through 22 for all positive clocks under the stated table assumptions. A general escaping orbit need not have any such return. Leave the independent construction run separate.

**Ordered interactions and checkpoints, 17 December.** [Working proofs and arithmetic controls](ORDERED_DESCENT.md) address the questions scheduled for 19 and 20 December. A sum of arbitrary ordered adjacent costs on the full mirror row, with a finite-range correction, cannot strictly decrease on every safe return. This includes comparing only growths followed by a stay. On 196 the step-1 row reappears centrally at step 475, but the next inner update changes. Ordinary context closure would therefore give a spurious infinite derivation.

**Ramsey and size change, 17 December.** The [new proofs and checks](RAMSEY_TERMINATION.md) bound each constant carry bit at cut \(i\) by \(5i(i+1)/2+40i\) steps. If the first two cuts never clear together after some time, the first three sums at growth must eventually cycle through \((17,5,0),(17,6,11),(17,8,17),(17,13,14)\). The aligned comparison including both incoming bits on 9 admits an infinite clique forced by the safe segment from time 4285 to 5713 on 196. Retire that comparison and its coarsenings.

**Current proof obligation.** Track the first carry at returns to growth and through intervening stays. For eventual coverage by the first two cuts, require the forced cycle and a physical extension through the center. For a larger fixed bound, prove descent across changes of the responsible cut. If the first carry can move arbitrarily far inside, prove simultaneous clearance through the current center. The single-cut bound does not give this synchronization.

**Case I, reduced prefixes, 17 December.** [I-01 through I-03](REDUCED_PREFIX.md) give an exact tile count for any finite path and a conditional return theorem for the five-position center. On a surviving path without return, the total backward movement of the last differing code in pair phases 4 through 7 has lower average at least \(1/3581\) per pair. Test whether a common earlier history can sustain these retreats. For construction, check repeated seven-code records at the specified visits and verify the raw return. Existence and universal termination remain open.

### Daily research commitments

| Day | Proof objective | Evidence and decision |
| :- | :- | :- |
| 17 Dec | Reverse the quantifier, test descent and separate carry frequency from simultaneous disappearance | Working proofs and five focused tests completed. Check the 293-step example and the overflow example before using the new claims |
| 18 Dec | Audit the proof that columns separated by a zero interval produce two moving extremes. Check the six-step carry inequality against the ordered polynomial theorem | Derive the growth and stay boundary cases directly from digits, including the center. Verify the fourth-moment induction and the fixed-budget recurrence independently |
| 19 Dec | Independently audit the adjacent-cost obstruction | Check the two marked exterior choices, the minimum-cost argument and the finite-correction hypothesis. Isolate what fails for a rank on a single oriented half |
| 20 Dec | Test a checkpoint comparison that retains the boundary carries | Verify the two-copy criterion and the transfer timing equation. Test whether a return of the boundary data can force a strict decrease in an ordered interval. Require a proved next visit. Keep Sunday review and publication separate |
| 21 Dec | Study simultaneous loss of carries after a long genuine history | For a proposed first free row keep both directional carry bits and a common time for every interval. Derive a necessary condition on the preceding occupied regions. It must permit the isolated-hit family and the step-292 free row |
| 22 Dec | Test whether finite initial support makes the condition inevitable | Require a uniform argument for each fixed seed across unbounded widths, or a finite seed with a proved tail of nonzero carries. If both remain open, identify exactly where the proof needs more than separated positions or single-time costs |

These dates govern research. The next queued verification is LYC-048 after the 17 December verification of LYC-047. Preserve the existing verification order and publication checks below. A new research result needs its own verification before publication. The dated construction objectives below are historical.

## Previous direction · 16 December 2026

[Decimal construction and proof](DECIMAL_CONSTRUCTION.md) · [Center maps](alternating_center.py) · [Lean implication](../formal/Continuum/AlternatingGrowth.lean)

[Binary comparison](BINARY_RELAY.md) · [Exact repeat criterion](REPEAT_REGENERATION.md) · [Regeneration on actual images](REGENERATION_ANCESTRY.md)

[Carry absorption](CARRY_ABSORPTION.md) gives a fixed finite prefix and two compatible insertions. At width \(35+24k\), all \(2^k\) choices merge into the same integer after eight additions. A pair of blocks can change a transmitted seam, but section 4 shows that the preceding standard boundary data prevent this throughout an arbitrarily long strip under the stated hypotheses. The prefix itself changes from 12 to 13 at index 6. Look for a coupled change at the earlier cut, including a possible birth from 4 or 14, and require the exterior to reproduce it. The 373-digit control still differs at 71 prefix codes after 24 frames.

**Return criterion.** [Exceptional dynamics](EXCEPTIONAL_DYNAMICS.md) gives an exact birth law for 9s, a complementary 12-position wave and a five-position center that regenerates over eight moving frames. [The linear inverse](seam_linear.py) recovers this wave from signed carries. The two mixed cuts require the endpoint table in section 5 together with the outer 17. A sufficient certificate is a return after 24 frames with two new 12-letter blocks per side, or a multiple of this return. Use [the insertion identity](mixed_seam.py) to prove renewal. Avoid scans over patterns or widths.

The 373-digit control reproduces the center through 344 additions and then misses the polarity requirement. The finite family supports arbitrary prescribed durations by consuming copies. No autonomous renewal has been shown.

**Earlier three-position route.** [Three-position boundary dynamics](THREE_BOUNDARY.md) gives the forced outer triples, a ternary carry quantity with a nine-pair clock, and an exact inverse from the stay carries. Any periodic bridge to that tile needs at least two columns whose individual signed traces have period divisible by nine. At the last high stay carry on the low-tile side, a nearby growth 9 must transmit opposite bits. The residue equations have an explicit solution which fails the carry inequalities. The period-nine restriction is specific to this tile.

The [driven family](three_driven.py) needs a correction at just one mirror sum in 34 of 36 pairs. [Separate local tests](three_extension.py) exclude preserving either prescribed side for a single pass, even allowing the added columns to end in arbitrary states. Change both histories. The autonomous 36-pair return is also excluded for ten boundary columns. No width or period bound is assumed in the structural results.

**Constructive criterion.** [Section 7](THREE_BOUNDARY.md#7-reconstructing-the-decimal-boundary-from-the-signed-current) recovers the boundary from the ternary current and bits at adjacent zero residues. The parity between known forward carries removes one bit per nonempty interval. The [decoder](three_certificate.py) recovered a known 34-column exterior over four pairs with three auxiliary bits. The next target is a current satisfying both the affine clock and these parity equations by construction. Require exact autonomous replay through the closing pair before accepting any witness.

[Self-similar interiors](SELF_SIMILAR_INTERIORS.md) reduces the binary carry law to four exact interior updates. A fixed join to the mixed four-position tile is impossible on the eight-addition clock at every width. For a bounded margin around an interior with uniformly low stay carries, only the repeating sums 4,10,10 can work. Complementation gives 14,8,8 in the high case. A boundary return must take a multiple of nine blocks. Keep longer mixed clocks open. Avoid a scan of widths.

For a phase-0 center with growth code beginning 7,4,6 and fourth bit t, the required inward carries at cuts 4, 9 and 14 are 0, 1 and t. Then the carry at cut 19 becomes the next fourth bit and one whole layer is restored every eight additions. These equalities are necessary for perpetual preservation of this prefix. The known 29-position example loses them at block seven and misses repayment at block nine. The empty reduced center has no two-pair predecessor.

The binary construction works through opposite carries transmitted by complementary runs. Decimal admits a nine-step internal center return whose clock is incompatible with the exterior. Permanent transmission with at most four active center positions is excluded. The 20-column construction instead has an exact growth-code prefix and one inward carry condition for recovering any number of complete repeats. A 29-position phase-0 center gives a complete repeat on each side and leaves the empty center. That one return does not close an orbit.

**Primary goal · construct one positive decimal Lychrel number.** Both existence and the specific case 196 remain open. Perpetual alternating growth from width at least two suffices by the new Lean theorem. The explicit 48-column family guarantees 80k additions for k repeats on each side, with an arbitrary legal center. It consumes one repeat per 80 additions. It establishes arbitrarily long alternation with a varying seed.

**Unresolved construction.** Use the two-phase center rule in §4 of the proof. Each GS application adds 11 center positions before whole repeats are stripped. One periodic point of this reduced map would give a self-reproducing decimal family. The period must be divisible by 40 GS pairs. A growing center could also work via the exact length identity in §3. Prove regeneration on actual images. A single large reduction can be caused by a change erased immediately at growth.

No exhaustive pattern or transition enumeration. Keep the [arithmetic framework](ARITHMETIC_DYNAMICS.md), [complement symmetry](COMPLEMENT_TRANSPORT.md) and the following 196 results as background. The daily verification queue is unchanged.

### Ordered ancestry baseline

[Ordered ancestry results](ORDERED_ANCESTRY.md) · [Exact carry calculation](ordered_ancestry.py) · [Lean reduction](../formal/Continuum/CarryLift.lean)

**196 is open.** At any depth the endpoint minus its ordered carry correction must be divisible by 2 for each stay and by 1+X for each growth, with multiplicities. Five stays suffice to recover the whole endpoint modulo 32. Eleven recent additions guarantee those five stays from width two onward. The remaining obligation is a witness at some position in every such window on 196. At step 3,460 the first witness is at position 16. Long zero blocks force older 9 blocks, but a candidate need not have long zero blocks.

Sharing ten layers between successive windows expresses the actual dynamics. It does not establish a preserved property. Retain the exact center and use the seed with first F at step 292 as a control.

### Width induction baseline

[Width induction and the seven-width gap](WIDTH_INDUCTION.md) · [Conditional theorem](../formal/Continuum/WidthReturn.lean) · [Modular obstruction](periodic_collision.py)

For 196 the checkpoint argument still requires a preserved condition starting at (1,887). Matching fixed periodic modular data alone cannot supply it. A proof for a different seed would need a separate bridge to imply anything about 196.

### Results awaiting daily verification

Keep the existing publication order. These are verification items, separate from open research. The last two have different scopes.

| Item | Result to audit |
|---|---|
| LYC-058 | Reversed decimal addition and the exact cost of each carry |
| LYC-059 | Digit packing and the exact endpoint test through four stays |
| LYC-060 | Return to the next checkpoint within five additions |
| LYC-061 | Recovery of the elapsed time from the residues of genuine adjacent checkpoints on 196 |
| LYC-062 | Conditional induction from 887. Preserve the base and closure assumptions. Replay the modular collision |
| LYC-063 | Every seven consecutive widths starting at seven or above contain a width without a positive-time palindrome. Audit the finite exclusion and six-width example separately |

### Earlier construction milestones · superseded on 17 December

| Day | Proof objective | Decision at the end of the dive |
|---|---|---|
| 16 Dec | Establish alternation sufficiency and derive a construction on center words | Lean implication, finite-duration family, commuting insertion and two-phase center formula completed. No infinite seed |
| 17 Dec | Pull the exact repeat criterion through a preceding application of the two-phase map. Preserve the inward carry as well as the growth code | Identify which complete returns can reproduce the same condition later on actual images. The empty center alone does not give the 40-pair cycle |
| 18 Dec | Use the phase shift to derive a symbolic return for the reduced center | Seek a periodic point or a bounded invariant family. A 40-pair return must strip 11 whole layers in total |
| 19 Dec | Account for a moving center under that same rule | Prove that the excess center length over four positions per eight additions stays bounded above for one explicit start, or identify the exact obstruction to that argument |
| 20 Dec | Audit any proposed construction by the independent digit equations and the Lean implication | Require one explicit finite seed and a proof for every subsequent addition. Separate any unresolved hypothesis |

The independent brief describes the separate handoff location. Continue the daily dive independently. The older milestones below are historical.

## Previous direction · 15 December 2026

[Shared histories and exact centers](SHARED_HISTORY.md) · [Lean](../formal/Continuum/SharedHistory.lean) · [Exact inverse calculation](odd_history.py)

**Persistence remains open.** A shared schedule is now necessary at every depth. All block tests can still pass at a provably impossible depth, as Q₈ demonstrates. The center must be retained. For odd Q whose last eleven steps read `GSSSGGSSGSG` newest first, an exact inverse calculation gives a sharp bound of fourteen steps, with first visits at unbounded widths and matching age and residue labels. These examples have no predecessor. The bound applies only to this branch.

**Next proof question.** Can the other schedules to odd Q, especially those starting GGG, be reduced to finitely many short prefix exclusions after enforcing the center? A complete answer still leaves general carry-free rows. Keep the scheduled verification queue unchanged.

### Previous last-growth investigation

[LYC-055 through LYC-057 · Last growth and shared timing](LYC_055_057.md) · [Even-width proof](../formal/Continuum/EvenFlat.lean) · [All-time result for 196](../formal/Continuum/CommonTiming.lean) · [Replay](flat_depth.py)

**Persistence is still open.** The target Q is a row of mirror sums (1,2,…,2,1). At even widths every history to Q has at most four additions. Lean excludes Q at every even width of the 196 orbit. At odd widths a repeating family gives first failures at depth seven with matching age and residue labels, yet its starting rows have no predecessor. The restricted potential 2W+H(outer) fails on a four-step segment of this family. Retire that form as a stepwise bound.

Every block of an old carry-free row must permit the same time of last growth. To extend this backward, keep one actual intermediate word for all blocks, including the two possible center types. The proof still needs to bound total time over arbitrarily many width changes. The all-width theorem for even Q gives no such estimate for the other rows.

### Earlier depth cut

[Global backward depth · LYC-051 through LYC-054](LYC_051_054.md) · [Formal reduction](../formal/Continuum/DepthGate.lean) · [Family exclusion](../formal/Continuum/DepthFamily.lean) · [Replay](first_depth.py)

**The goal is to exclude a first carry-free row on the orbit of 196.** A first failure at time t and width W requires 2W+348 ≤ t ≤ 4W−1412. It would contain an exact suffix of D=2W+348 additions with an initial width U satisfying 4U+344 ≤ 2W. The missing theorem excludes such suffixes with the necessary residues and no earlier carry-free row. The relaxed exclusion might be stronger than needed. A counterexample from another seed would require a return to the ancestry of 196.

LYC-054 bounds depth by four for histories passing through a specific intermediate family two steps before failure. It leaves other histories to the same endpoint possible. LYC-056 covers all histories to even-width Q.

### Context from the previous review

[LYC-048 through LYC-050 and independent replay](LYC_048_050.md) · [Previous strategic review](REDIRECT_2026_12_15.md) · [Exact target](OneCarry.lean)

**One-carry persistence remains open.** The strongest new result closes the three-state question in the [completed handoff](agent_results/2026-12-15_1752_one-carry/HANDOFF.md). [Lean proves](../formal/Continuum/AllSeedThree.lean) that a single deterministic folded-word machine with at most three interior states cannot certify safety for any positive decimal seed. The [late-anchor proof](../formal/Continuum/ThreeStates.lean) also excludes three states at the 1999 entry phase of a periodic or block proof with intermediate safety. Larger machines remain open.

Lean rules out the step-2000 ordered signature even with six exact markers and real predecessors. Two substitutions lead to F. No genuine path from 196 to F was found. Separate checks cover every one of 413 five-pair windows with a real path to a palindrome. Retire those two representations.

**What survives.** The [alternating residue theorem](../formal/Continuum/Alternating.lean) recovers the emitted integer exactly from the carry trace and two linked ordered rows modulo 4 and 5 in either order. It blocks the artificial substitutions. Exact recovery alone leaves the induction problem intact. The independent [prefix evidence](agent_results/2026-12-15_1752_one-carry/evidence/deep_obstructions.json) gives a verified lower bound of 33 states for a single full-orbit deterministic separator. Do not transfer this number to an automaton starting at a later checkpoint.

**Daily order.** LYC-046 is next. Prepared reviews through LYC-057 are queued. LYC-008 and LYC-010 remain deferred with their dependencies. The 1121 result belongs to the growth review. The scheduled job and publication safeguards are unchanged. Historical forecasts below are superseded.

| São Paulo date | Target | Acceptance test |
| --- | --- | --- |
| Dec 16 | LYC-046 · Carry trace | Audit the general replacement rule and the 834-digit comparison. Distinguish the general result from the residue example. |
| Dec 17 | LYC-047 · One predecessor | Verify the 60 sets, both possible predecessor widths and the closure failure at 156574. |
| Dec 18 | LYC-048 · Signature obstruction | Check the two replacements from the exact 2000 anchor. Verify predecessor residues, column ordering and time labels. No substitution is an actual 196 step. |
| Dec 19 | LYC-049 · Marked signature and recovery | Verify the six-marker chain and fresh 2033 control. Audit the two moduli, both growth cases and the scope of the reconstruction theorem. |
| Dec 20 | Sunday review and LYC-050 · Three-state obstruction | Verify the short-word table, common final letter and transition at a new even width. Keep the single-machine theorem separate from the late-anchor bound. Recheck the 413 windows and the scope of their coverage. |
| Dec 21 | LYC-051 · Growth code | Verify the reflected symbols −1 and 10, reconstruct the folded image and check the separate integer bounds on the four graphs. |
| Dec 22 | LYC-052 · Last growth | Prove that a free growth image has a nonnegative alternating remainder everywhere. Check 1121, the constructive inverse and all 14,998 small rows, including the width-two exception. |
| Dec 23 | LYC-053 · Exact depth cut | Audit the step-2115 anchor, both age bounds, the cut to D, the shared phase and the exceptional hit reduction. Identify the unproved exclusion in the conditional theorem. |
| Dec 24 | LYC-054 · Sharp family bound | Check the three starting sets, four-five recurrence, extinction, matching phases and sharp seed 132937738230. Distinguish exclusion of a history from exclusion of its endpoint. |
| Dec 25 | LYC-055 · Flat parents | Audit the constant polynomial quotient, the outside sum 10 and all 75,447 small inputs. Verify the hand converse with an odd center. |
| Dec 26 | LYC-056 · Even-width exclusion | Check all 96 states, both consecutive growths and the three possible positive delays. Verify sharpness at 13294938230. Separately replay the odd family and the failed potential. |
| Dec 27 | Sunday review · LYC-057 | Verify the shared timing quantifier, four sharp internal exclusions, two incompatible blocks and the all-time exclusion of even Q on 196. Reconcile the timing test with the open upper bound. |
| Dec 28 | LYC-058 · Odd-width Q | Resolve the two remaining large-width branches with zero or three stays before the final parent. Track the same flags across the previous growth. Test the odd repeating family against any proposed rank. Require an all-width exclusion or a realizable surviving family with a specified ancestry. |
| Dec 29 | LYC-059 · Successive returns | At two successive increases, charge four-step returns from outer 10 to 10 to earlier or later faster growth. Derive a bound valid on every surviving route to a first failure, or exhibit a linked violation. |
| Dec 30 | LYC-060 · Coverage decision | Check that any new bound covers nonconstant quotients and all four last-growth timings. Compare it with D at unbounded widths. If the accounting cannot close, document the surviving return pattern before choosing a new approach. |

The last three dates are investigations. Forward and backward transitions must share the exact intermediate word. Use the 293-addition comparison, the four timing witnesses, the sharp even family and the seven-step odd construction as controls. A larger state budget, a solver timeout or a smaller surviving fraction does not establish a uniform depth bound.

Restart energy renewal only with an inherited mechanism earning credit on an unboundedly growing set of positions. Improving the bound at 2155 alone leaves that obligation unchanged.

## Daily milestone log · historical forecasts superseded

### 2026-12-15 · Certificate renewal · LYC-041 through LYC-045

[Research report and replay](LYC_041_045.md) · [Formal base](../formal/Continuum/BoxWindow.lean) · [Limit of interval propagation](../formal/Continuum/NoHull.lean) · [Conditional closure](../formal/Continuum/BoxRenewal.lean)

**Persistence for 196 remains open.** Lean excludes hits through step 2115. Keeping intervals for unknown sums resolves 2073 without taking any new observations. Lean also proves that propagating or widening a single sequence of symmetric intervals with any uncertainty must eventually lose the strict credit bound if every width decision stays settled. A proof needs a way to recover information.

The hand argument and executable checks extend protection through 2154. Two shared additions force a surplus of at least 12 at 2116. Separate sets of eight possible outer and central words give 428 there. Both methods fall short at 2155. Neither failure is an orbit counterexample.

Keep LYC-010 next after certified LYC-009, LYC-008 deferred and the existing daily order through January 15. LYC-041–045 are prepared for review. January 21–25 are research targets. Check the independent [one-carry results](agent_results/README.md) for a new handoff before duplicating work.

| São Paulo date, 2027 | Target | Acceptance test |
| --- | --- | --- |
| Jan 16 | LYC-041 · Uniform window | Audit all 115 width decisions and 116 energy bounds from one masked step-2000 observation. Verify the link to 196, including step 2073. |
| Jan 17 | LYC-042 · Several bands | Verify arbitrary masks and both consecutive windows at each of the seven early deficits. Check the reflected positions and any merging of uncertain regions. |
| Jan 18 | LYC-043 · Layered exclusion | Replay all five grafts at the start of the claimed histories. Check all growth patterns, oldest width and whether any state limit was hit. |
| Jan 19 | LYC-044 · Eventual failure | Check the diameter inequalities and the subsequence of no-growth steps. Identify exactly which hypothesis a proposed improvement overcomes. |
| Jan 20 | LYC-045 · Closure | Review all-completion quantifiers and the jump by k+r+1. Audit the 2116 repair and the eight-word replay. Require a preserved family before claiming persistence. |
| Jan 21 | LYC-046 · Formal repair | Link the step-2114 bounds and carry equations to the checked 96-case lemma. Kernel-check the continuation through 2154. |
| Jan 22 | LYC-047 · Deficit at 2155 | Combine ordered words and local ancestry in one minimum-cost calculation. Recover at least 581 units over the 4096-word bound or produce a compatible low-credit history with its precise starting constraints. |
| Jan 23 | LYC-048 · Information recovery | Seek a transfer that restores credit in the unobserved region. Prove it for every compatible input and both outgoing widths, or isolate a realizable obstruction. |
| Jan 24 | LYC-049 · Scalable family | Specify rules valid at unbounded widths. Check that the number of paying columns can grow with width. Test closure at the weakest successor of each rule. |
| Jan 25 | LYC-050 · Persistence decision | Supply initial membership and an all-width preservation proof for the renewal theorem, or isolate the first missing implication and record which alternative certificates it leaves open. |

Earlier entries describe the state of the work on their respective passes.

### 2026-12-15 · Shared ancestry and interior credit · LYC-036 through LYC-040

[Research report and reproduction](LYC_036_040.md) · [Checked window](../formal/Continuum/WindowSound.lean) · [Remaining implication](../formal/Continuum/SharedTail.lean)

**The unbounded proof is open.** Lean now excludes palindrome hits at steps 1–2024. At step 2000 a single certificate protects the next 24 additions even if 84 digit slots vary arbitrarily. From step 2025, an endpoint with weak exterior credit would still be safe if a compatible earlier row pays for it using separated outer and central regions. This cover has no proof for all times. The combined numerical test passed at 2000–100000. The smallest surplus was 1992 at 2089.

Retain normal daily review through January 10. LYC-010 stays next after certified LYC-009 and LYC-008 stays deferred. Prepared LYC-036–040 are queued for January 11–15. January 16–20 are research targets. Keep the independent one-carry handoff separate and inspect any new results in [the index](agent_results/README.md) before repeating work.

| São Paulo date, 2027 | Target | Acceptance test |
| --- | --- | --- |
| Jan 11 | LYC-036 · Three-layer exclusion | Audit the eight initial growth histories, the folded two-parent lift and the kernel exclusion of the 15-column prefix. Check the width ≥ 15 assumption on the oldest input. |
| Jan 12 | LYC-037 · Placement | Verify the three interior examples at offset one and independently check all 44³ entrance states. Separate boundary counts from complete lifts. |
| Jan 13 | LYC-038 · Shared ancestry | Verify both reset positions and width equality for arbitrary delays. Replay the five grafted comparisons through the first energy loss, including the 115-step match. |
| Jan 14 | LYC-039 · Center funding | Check the middle credit at both parities and score bound. Reproduce the 1288 rescue and the proof for the earlier 45% counterexample family, distinguishing the hand induction. |
| Jan 15 | LYC-040 · Closure decision | Verify the link to the step-2000 row, all 24 transitions and 84 free slots. Check the extended base and conditional tail. The infinite cover is still required. |


The next proof question is whether knowing enough digits to pay for one window also forces enough information to certify the next. The comparison starting at 8000 rules out relying on its thin end and center observations alone. It leaves the wider quarter and 30% split open.

### 2026-12-15 · Carry payments, pairing and shared ancestry · LYC-031 through LYC-035

[Proofs and replay](LYC_031_035.md) · [Two families outside the anchor](JOINT_WINDOW.md)

**196 remains open.** Lean checks the switch correction, the exact residue remainder, the effect of pairing digits across a width change, the variable-length payment test and the conditional conclusion. The 62-job build and 134 tests passed. The arithmetic estimates for the joint control are checked separately from the digit induction. Numerical evidence through 100000 gives no uniform tail proof.

Keep LYC-010 next after certified LYC-009, with LYC-008 deferred. Keep all review slots through January 5. The five new items are prepared and queued for review. The next five are investigations. No extra daily cycle or publication is needed for this batch.

| São Paulo date, 2027 | Target | Acceptance test |
| --- | --- | --- |
| Jan 6 | LYC-031 · Switch payments | Verify the two switch refunds including a rise emitting zero. Split by outgoing growth. Check the 96 shortfalls of 18A and the least adjusted margin 682. |
| Jan 7 | LYC-032 · Residue compensation | Check all 19 match sums and strict inequality at equality. Reproduce the rescue at 306 and the first late carry shortfall at 2011. |
| Jan 8 | LYC-033 · Two additions | Audit the moving cutoffs and the comparison at 2609. Check the opposite terminal signs and the family that also fixes both emitted histograms. |
| Jan 9 | LYC-034 · Adaptive projection | Verify the exact payment equivalence including collapse. Reproduce the three spare columns at 1288 and the 68 at 2245. |
| Jan 10 | LYC-035 · Closure review | Check the conditional theorem and the proof that one unrooted endpoint can charge every eligible start. Keep the all-time cover open. |


The priority is to explain which **ordered** patterns an actual history from 196 can sustain. The folded control has two predecessors but its first 15 sums admit no third layer. This excludes one control only. The separate full-window construction shows why even a positive history of length R(t) and correct phase do not suffice to fund the exterior.

### 2026-12-15 · Retention, exterior credit and closure · LYC-026 through LYC-030

Read the [proofs, controls and replay instructions](LYC_026_030.md). **The infinite estimates and persistence remain open.** Lean now checks G > 0 for 261 ≤ t < 2000 and excludes all palindrome hits for 0 < t < 2000. The direct route needs only one further inequality. At every t ≥ 2000 show that the first floor(0.38 W) mirror sums contribute more than 10 W credit on one side. The stronger 10.4 W bound still suffices. Retention is needed for the earlier interval argument but is optional for direct persistence.

LYC-010 stays next after the certified LYC-009. LYC-008 remains deferred. The existing review dates through Dec 31 stand. The following entries replace the exploratory Jan 1–5 slots. Prepared results through 030 await normal daily review. Keep the direct finite energy proof distinct from the numerical failure count. No additional daily volume was triggered here.

| São Paulo date | Target | Acceptance test |
| --- | --- | --- |
| Jan 1 | LYC-026 · Carry reset | Audit the last non-nine formula and both boundary cases. Check the high carry against an actual step. |
| Jan 2 | LYC-027 · Retention | Verify the sum of discarded nines, including saturation at length zero. Replay the failure at 1236 and the full-window controls. The all-time bound is open. |
| Jan 3 | LYC-028 · Exterior credit | Verify the modulo-nine identity and the score from excess and two residue counts. Reproduce the margins at 2245. Test the excess-only failure at 7763. |
| Jan 4 | LYC-029 · Exceptions | Audit the exact union and conservative upper count. Check starts shared by several endpoints and the final lookahead. Keep the budget conditional. |
| Jan 5 | LYC-030 · Closure | Verify the 80 linked blocks, no hit through 1999 and the one-hypothesis theorem. Check all three tail variants and name their remaining premise. |


For a target width W write A = Σ max(p−9,0) over the selected exterior, N₀ for the number of sums congruent to 0 modulo 9, and N₁ for those congruent to ±1. A sufficient target is 9(A+N₀)+6N₁ > 5W. A failure of this simplified target calls for checking the full credit before declaring the exterior argument exhausted.

### 2026-12-15 · Exact ancestry and simultaneous deficits · LYC-022 to LYC-025

[Proofs, counterexample and replay](LYC_022_025.md). The 40-job Lean build, axiom audit and 126 tests passed. LYC-022 through 024 have local proofs. LYC-025 proves a conditional reduction. **The all-time failure bound and persistence remain open.** The 196 row at step 406 refutes the proposed strict quadratic estimate. Do not pursue that estimate for every endpoint. The actual-width inequality survives numerically but cannot outperform the one-step test. The two estimates below replace the original upper-bound target.

Preserve the daily queue with LYC-010 next, LYC-008 deferred and results prepared through LYC-025. These review slots supersede the Dec 28–31 exploratory entries below. No additional numbered cycle was started in this investigation.

| São Paulo date | Target | Acceptance test |
| --- | --- | --- |
| Dec 28 | LYC-022 · Inheritance | Check both carry restrictions, monotonicity of the retained prefix and coverage inherited by a later start. Test all three-column words and all-nine prefixes. |
| Dec 29 | LYC-023 · Simultaneous deficits | Check the signed quadratic bound and the kernel replay at 406. Reproduce the 28 versus 15 obstruction and the 22-credit surplus using actual width. |
| Dec 30 | LYC-024 · Exact ancestry | Audit the step-261 root, phase and deterministic emission. Verify the two terminal mismatches at columns 7 and 18 and why they exclude all anchored histories at those depths. |
| Dec 31 | LYC-025 · Failure bound | Verify the conditional theorem, the simulated prefix through 2000 and the two separate estimates through 100,000. Keep the infinite premises explicit. |
| Jan 1 | LYC-026 · Exact loss of columns | Prove the last-non-nine length formula in Lean, including growth and the empty prefix. Express extra loss as a sum along the actual path while the prefix survives. |
| Jan 2 | LYC-027 · Retention | Try to prove twice the extra loss is at most R(t) for every t from 2000. Analyze consecutive runs of nines along one moving boundary. Test the earlier failure at 1236. |
| Jan 3 | LYC-028 · Exterior credit | Bound credit on the first 38% of the exact folded row. Test the failure at 1288 and the positive histories with a zero exterior. Require an argument specific to the anchor. |
| Jan 4 | LYC-029 · Exceptions | If either estimate fails, use the exact intervals of failed starts. Prove a bound on their union without counting overlapping starts twice. |
| Jan 5 | LYC-030 · Closure review | Verify the finite base in Lean and combine it only with proved uniform estimates or an effective exception bound. Record any surviving obstruction. |

### 2026-12-15 · Cycle 86 · LYC-009 certified

Acceptance: prove in Lean that if every 196 orbit state from step 261 onward satisfies Q > 9S, then no positive step is palindromic; kernel-check steps 1 through 261. `Continuum.decimal_energy_reduction` does so using the exact one-step dichotomy: a hit forces Q ≤ 9S before the addition or Q ≤ 4S after it, including overflow. Equality Q = 11S needs no extra exclusion. The 122-test Python suite and 33-job Lean build passed. The cycle's empirical gate scanned 100,000 states with zero counterexamples, and its exact declaration check reported only `propext`, `Classical.choice`, and `Quot.sound`, with no sorry. Volume 86 was generated, synced to the public index, and deployed as Sites version 80 at https://dailypalindrome.net. These finite checks and the conditional theorem do **not** prove Q > 9S for all later steps, so decimal 196 remains open. LYC-010 is the sole ready successor; audit its local successor bounds next. The independent Antigravity handoff remains pending formal review; its paper proofs and finite prefix counts are not adopted as certified results.

### 2026-12-15 · Linked predecessors and renewal · LYC-019 through LYC-021 attempted

Read the [proofs, experiments and limitations](LYC_019_021.md). LYC-019 closes the two empty inverse frontiers. LYC-020 proves the necessary linked history and credit condition. LYC-021 proves a conditional renewal theorem and an unconditional bound on the deficit at a hypothetical first loss. **Unbounded persistence is still open.** No proof bounds the number of failed probes on 196 for every time. Do not mark that premise as proved or treat a comparison path as reachable from 196.

The project state now marks LYC-009 certified. Daily review continues with 010–021. LYC-008 remains deferred. The Dec 21–24 slots below stand. The following entries replace the exploratory Dec 25–27 tasks with verification gates and set the next research priorities. No extra cycle or publication is required.

| São Paulo date | Milestone | Acceptance test |
| --- | --- | --- |
| Dec 25 | LYC-019 · Shared inverse scan | Check the center with and without growth and the path inclusion proof. Verify the two- and four-step exclusions by kernel reduction. Distinguish the Lean layer scan from the optimized simultaneous scan. |
| Dec 26 | LYC-020 · Linked credit history | Check terminal credit, the age of each earlier row and mandatory positive credit. Compare the dominance search to exhaustive arithmetic below 10,000. Replay both long controls. |
| Dec 27 | LYC-021 · Sunday review and sparse renewal | Audit the 88 and 89 denominators, the strict inequality and the conditional implication to no hit. Reproduce six misses through 100,000, the 1,125 threshold at that endpoint and the comparison thresholds 308 and 457. Keep the unbounded premise explicit. |
| Dec 28 | LYC-022 · Local failure intervals | Apply the local rescue criterion to runs of R(t) failures. Prove that a longer retained exterior can only help the two-carry projection, or exhibit a counterexample. Verify the inheritance of proofs in overlapping batches. |
| Dec 29 | LYC-023 · Cost of a first loss | Use the linear shortfall theorem at all delays up to R(t). Sum the forced deficits and derive an explicit quadratic lower bound. Separate failure at an early offset from the deficit at the proposed terminal offset. |
| Dec 30 | LYC-024 · Condition on the actual anchor | Extend the inverse scan to require the correct phase and the actual step-261 folded row. Search for a width-uniform inequality on the total deficit. Confirm the mismatches at zero-based columns 14 and 47, then test whether any other history survives for those terminal rows. |
| Dec 31 | LYC-025 · Unbounded review | Seek an effective uniform bound for the actual ancestry. Check remaining finite endpoints separately if a threshold is obtained. Otherwise retain the explicit open inequality and the strongest surviving family. |

Here H(j) = floor((j+199)/88) and R(t) = min(t−260, floor((t+199)/89)). A loss at t requires every one of the last R(t) starts to fail. The strongest current target is to exclude this whole run on one shared ancestry. Counting isolated failures can be unnecessarily restrictive. A larger finite sample by itself does not discharge this task.

### 2026-12-15 · Backward credit search · LYC-015 through LYC-018 prepared

The [report and replication commands](LYC_015_018.md) give the proof scopes, counterexamples and the [242-checkpoint ledger](credit_blocks.json). The 29-job Lean build and trusted axiom checks passed. These are local results prepared ahead of daily review. The live queue has LYC-009 ready and LYC-010 through LYC-018 behind it. Preserve the prior daily slots and the one-volume rule. No cycle, publication or deployment was initiated here.

**Unresolved obligation.** Cover unbounded time starting at x₂₆₀. The finite certificates end at x₁₀₀₀₀₀. The time band is necessary and the exterior rule is sufficient. Neither guarantees the next checkpoint. A first nonpositive row of width W in the tail needs at least 2(W−116) actual additions from x₂₆₁, with strictly positive intervening gaps. A valid ancestry must have the correct anchor and consistent middle columns.

| São Paulo date | Target | Acceptance test |
| --- | --- | --- |
| Dec 21 | LYC-015 · Width and time | Verify both growth potentials, the step-261 anchor, and 2W+29 ≤ t ≤ 4W−199. |
| Dec 22 | LYC-016 · Backward exclusion over time intervals | Audit the terminal credit limit, trimming and both carries. Reproduce the ledger. State the unbounded checkpoint premise explicitly. |
| Dec 23 | LYC-017 · Constraints on a first loss | Verify the time band, phase, earlier positivity, credit budget and survival at every earlier exterior. Review the complete small-width inverse search separately. |
| Dec 24 | LYC-018 · Anchor counterexample | Check the exact moments and two-end agreement, the loss after 188 additions, and the difference between rejecting one number and excluding every split of its mirror sums. |
| Dec 25 | LYC-019 · Shared inverse columns | Prove soundness of the simultaneous reverse scans including the shifted center. Certify the two- and four-level empty frontiers. Keep the actual x₂₆₀ and the 100-step comparison as positive controls. |
| Dec 26 | LYC-020 · Reachability with a credit budget | Add prior positive energy and the age constraint to the same scan. Prove a sound dominance or rank lemma for merging states. Require a replayable surviving chain if closure fails. |
| Dec 27 | Sunday review and LYC-021 · Renewal | Try to show that each certified block forces enough new exterior information to certify another block. Test on both genuine long comparisons. If a proposed rule fails, record the first incompatible interior and test a different rule. |

**Tests for Dec 26–27.** The width-10 control 9878 has 12 positive steps before a nonpositive gap. Reject a universal depth bound of W for the relaxed search. Recheck the [two-sided bound on the minimum gap](LYC_015_018.md#how-close-is-the-exterior-test-to-the-best-possible-one) and run `python -B -m research.credit_completion`. If the constructive upper bound is nonpositive, a proof from those starting observations alone must fail. Identify exactly which ancestry or earlier positivity condition rules out the constructed completion. The bound currently has a hand proof.

The 1121 projected control reproduced layer sizes 1, 2, 3, 5, 5, 1, 1, 0. Keep LYC-008 deferred until explicitly selected for the full orbit theorem. The backward credit direction now has priority. A larger cutoff alone does not close the renewal obligation.

### 2026-12-15 · Immediate attempts at LYC-011 through LYC-014

Read the [full investigation](LYC_011_014.md) and [replay](energy_backward.py). All four target declarations compiled locally. The 25-job Lean build and 111 Python tests passed. These are prepared results awaiting the ordinary daily checks. No numbered cycle was run. LYC-009 remains the only ready item, with 010–014 queued in review order. The dates below are planned review slots.

* **011** proves the 401 obstruction to induction on the specified observation classes.
* **012** excludes positive predecessors of the three named comparison seeds by forced carry equations. A passing scan alone does not certify a preimage.
* **013** verifies a linked guard failure in Lean. In the larger experiment a trajectory agrees with the real width, phase and 276 digits at each end for 1,785 rows, then finishes with negative energy gap while 196 remains positive. The runs can be enlarged to arbitrary widths with the same finite duration. Those enlargements do not retain the width match to 196.
* **014** proves a sufficient condition from partial exterior columns for both possible incoming carries. It holds in the scan over 260 ≤ t < 100,000 with k = ⌊9L/20⌋. Proving it or the weaker positivity condition for every t remains open.

**Follow-up after 014.** The backward investigation above uses 1121 as a control. A failure of the sufficient exterior bound need not be an energy loss or a palindrome.

### 2026-12-15 · Fourier energy now leads the daily investigation

Start at **LYC-009**. The live queue and the default curriculum defer LYC-008 without changing its original claim. The [proof and experiments](ENERGY_PERSISTENCE.md) supersede the separate Q ≠ 11S target in the initial Fourier note. Lean verifies that a hit at step t+1 forces Q ≤ 9S at t or Q ≤ 4S at t+1, and excludes steps 1 through 261. The remaining conjecture is **Q(t) > 9S(t) for every t ≥ 261**. No all-time proof yet. This research session does not consume cycle 86 or publish a volume.

| São Paulo date | Work in priority order | Acceptance test |
| --- | --- | --- |
| Dec 15 | LYC-009 · Conditional energy reduction | Check the exact implication in Energy.lean, including both widths and the kernel proof through step 261. Explain why equality at 11 is harmless under the tail hypothesis. |
| Dec 16 | LYC-010 · Local lower bounds | Prove that the scores for unchanged width and growth bound the real successor in its branch. Check unknown carries after 9, both endpoints and odd centers. |
| Dec 17 | LYC-011 · Obstruction to induction on local statistics | Audit the exact observation, five-step divergence and quantified closure assumptions. Retain 544 as the one-step Fourier control. |
| Dec 18 | LYC-012 · Restrict to states with genuine predecessors | Audit the three predecessor rejections, the two width branches and the real positive controls. |
| Dec 19 | LYC-013 · Test a strengthened invariant | Audit the seven guarded inputs in Lean. Distinguish the short proof, long finite comparisons and the hand argument varying width. |
| Dec 20 | Weekly review and LYC-014 | Verify the exterior reduction, its carry projections and hidden-column budget. State the unsolved hypothesis and assess the next backward search. |

Dates are research targets. Carry unfinished proof obligations forward and retain one ready item. A counterexample to the proposed cutoff is a reason to revise the conjecture. It would take an actual palindrome to answer the 196 question positively. Keep the original LYC recap in the next verified dispatch.

### 2026-12-14 · LYC-002 through LYC-007 · Certified

The [research report and independent review brief](LYC_001_007.md) detail the results, assumptions, controls and evidence. All seven named declarations passed the exact Lean and trusted-axiom checks, including rechecking LYC-001. The full Lean build passed 20 jobs and all 103 Python tests passed. We verified the one-step palindrome criterion, two-observation obstruction, residues, backward projection and a stricter consistency check. Lean excludes ten specific path fragments including the nine shared across the 14 reported cycles. Any palindrome on the 196 orbit beginning 11de must have d ≤ e+1. This eliminates 36 prefixes including 1120. The general 112 and 196 questions remain open.

The work ran outside the publication cycle after Volume 85. Deferred **LYC-008** would build a reusable finite-rank checker for the 1121 branch, covering both width changes and short inputs. The four-column backward search from [1,1,2,1] suggests at most six edges before the final addition. Prove the bound or document a counterexample. Consider transferring the checker to the computational 112995418 and 112995419 exclusions and to the remaining branches in the report.

### 2026-12-14 · LYC-001 · Certified

[Lean theorem](../formal/Continuum/ReverseAdd.lean) `Continuum.decimal_hits_below_196` proves that for every positive decimal seed below 196 a palindrome occurs at a positive step no later than 24. The bound is sharp. Starting at 89 gives no hit through step 23 and reaches 8,813,200,023,188 at step 24. The proof relates a bounded Boolean search to the project's IsPalindrome predicate, then checks all 195 inputs in the kernel.

Two Python implementations agreed on every first-hit time and value across 457 additions. Both 89 and 98 take 24 steps in this check. They merge at 187. The formal sharpness witness is 89. This is a local verification of known finite behavior (see [review §1](LYCHREL_LITERATURE.md)). It leaves the entire question of 196's eventual hit open.

All 99 tests and the 10-job Lean build passed. A typed probe checked the expanded positive-time statement. Only propext, Classical.choice and Quot.sound were reported. Certificate `8ff2ca448fd564d7e4a20c75708ddadb795c452434a0431864e5c5df9174cd32` is recorded in project state. This milestone was completed after Volume 85, outside the numbered cycle. Next up is LYC-002, column addition with carries and overflow.

## The mathematical target

Let R(n) reverse the ordinary decimal expansion as a number, so R(120) = 21 and R(0) = 0. Set T(n) = n + R(n), x₀ = 196 and xₜ₊₁ = T(xₜ). **Decide whether there exists t ≥ 1 with IsPalindrome 10 xₜ.** A positive answer needs one verified hit. A negative answer needs a proof for every positive time. Use the same positive-time convention for all other seeds.

Prioritize 196 directly. A separate decimal seed with a verified infinite palindrome-free orbit would establish existence and deserves its own result. To transfer it to 196, prove a meeting of orbits and check every preceding step. A finite check below 196 settles only the lower-seed part of minimality.

The proposed attack combines **forward restrictions on 196** with **backward restrictions on the possible first palindrome**. Work on a complete class of targets or a proof method with an explicit failure test each week. Bundle arithmetic corollaries, examples and decimal specializations into the result that uses them.

## Project review

| Area | Finding at cycle 86 | Decision |
| --- | --- | --- |
| Research output | State marks 85 items certified, 76 in Enumeration and none queued. Volumes 81–85 used five issues to reach a decimal lower bound of 100 for seven-digit palindromes. | End the length-by-length series. Retain prior work as a library. No enumeration item is a prerequisite for starting dynamics. |
| Lean | [Common](../formal/Continuum/Common.lean) defines least-significant-first digits and IsPalindrome. The fuel is n+1. ParityDivisibility covers selected widths. Powers and Additive do not supply a trajectory. | Add Continuum.ReverseAdd to the [root imports](../formal/Continuum.lean). Prove compatibility before optimizing digit extraction. Benchmark reduction on the 24-step control. No Mathlib migration is needed to start. |
| Python | [Experimenter](../agents/experimenter.py) extracts low digit first and evaluates high digit first. These compose directly to reverse. | Put dynamics in a small module. Cross-check arithmetic against an independent string oracle, including trailing zeros and carries. Track seeds, transitions and distinct states separately. |
| Selection | [Manager](../agents/pm.py) loads existing state independently of defaults. [Orchestrator](../main.py) takes every ready item and withholds the volume if any fails. | Keep one coherent ready target. Update live state and default curriculum together. Queue the immediate dependent result behind it. Keep speculative parallel ideas in these notes until implemented. |
| Verification | 78 of 85 state entries store a certificate ID. The older seven have legacy records. [Formalizer](../agents/formalizer.py) checks the name and axiom report, but a missing regex match becomes an empty list. The strategist selects a target by configuration. | For each new result check the full expected proposition via a typed Lean example, including seed, time and bounds. Require explicit recognized axiom output, including the axiom-free case. Test malformed reports. Keep a separate backlog for replay of older entries. |
| Publication | [Main](../main.py) embeds the entire certified module, and the [Chronicler](../agents/chronicler.py) summarizes counts. One long source listing can hide the new contribution. The Sunday review lists the full history. | Show the new statement, a small example, a proof sketch, what remains and a source comparison. Give counts their actual units. Add weekly changes and unresolved cases before the historical list. Keep the public state allowlist. |
| Operations | The current scheduler reads the README daily at 08:00 São Paulo time. The driver records failed attempts and advances the cycle. Date deduplication relies on the caller. | Continue the existing schedule. Check the date, cycle ledger and dispatches before any run. Add an idempotency test before unattended changes to the driver. Keep CI's tests, build and certificate audit. |

The review table describes the baseline before LYC-001. The dated log records implementation progress.

## First sequence of daily dives

Set one concrete milestone each day. The next eligible run is **15 December, cycle 86, LYC-009**, subject to the normal duplicate check. Use the project state for certification status. For work spanning multiple days, identify the strongest dependency that can be verified today and record any unresolved obligation.

| ID and dependencies | Deliverable and acceptance criterion |
| --- | --- |
| **LYC-001** ← DEF-001 | Define decimal reversal, step, iteration, and positive hit. Prove in Lean that every seed 1..195 has a hit in 1..24 steps, with the sharp witness 89 having its first hit at 24. Record an explicit hit-time table or a bounded Boolean checker with a soundness proof. Use the existing IsPalindrome. |
| **LYC-002** ← LYC-001 | Prove that the mirrored column recurrence computes T, including the overflow digit. A useful bundled corollary is that equal ordered mirror sums imply equal successors. Validate 196 and 295 merging at 887, 120 → 141, 29 → 121 and 196 → 887 → 1675 → 7436. |
| **LYC-003** ← LYC-002 | Prove the complete decimal one-step palindrome criterion from [review §6](LYCHREL_LITERATURE.md). Include both directions, width changes and center cases. If either direction fails, save the smallest failing input, identify the missing hypothesis and revise the target. |
| **LYC-004** ← LYC-003 | Prove the window obstruction below, including a bound on the information any such inductive proof would need. Include xₜ ≡ 196·2ᵗ mod 9 and 11 ∣ xₜ for t ≥ 3 as supporting facts. Verify the two-observation witness in Lean. |
| **LYC-005** ← LYC-004 | Prove a sound backward transition on folded digit pairs with the exact length change. Check a complete bounded slice against brute-force predecessors. Reproduce a known positive control such as the 620 bound and its sharp example, or document a scope discrepancy. |
| **LYC-006** ← LYC-005 | Apply the refinement below to prefix 112. Certify an exclusion, a strict reduction of the previous abstraction, or an explicit obstruction to that refinement. Include an interpretable surviving path if unresolved. |
| **LYC-007** ← LYC-006 | Generalize the certificate or the obstruction to a family of prefixes. Select a second surviving class as a holdout. Prove that the family statement actually covers the claimed set of targets. |
| **LYC-008** ← LYC-007 | Deferred. Certify a uniform ancestry bound for the 1121 branch and the finite initial check on 196. |
| **LYC-009** ← LYC-003 | Prove the conditional reduction with cutoff 261 and verify its finite prefix. |
| **LYC-010** ← LYC-009 | Prove the lower bound using adjacent columns for unchanged width and overflow. |
| **LYC-011** ← LYC-010 | Certify the multiset collision and failure of the proposed induction. |
| **LYC-012** ← LYC-011 | Exclude the three comparison seeds as outputs of positive inputs. |
| **LYC-013** ← LYC-012 | Certify a trajectory with guarded history, failed estimate and later negative gap. |
| **LYC-014** ← LYC-013 | Prove the sufficient condition using both projections of a partial exterior, including the 196 tail implication. |
| **LYC-015** ← LYC-014 | Bound the time of any actual tail state in terms of its width. |
| **LYC-016** ← LYC-015 | Certify a backward exclusion calculus and the conditional implication from a covering sequence of checkpoints. |
| **LYC-017** ← LYC-016 | Constrain the first nonpositive gap at all possible backward depths. |
| **LYC-018** ← LYC-017 | Show why the summaries at steps 260 and 261 cannot replace the true anchor. |

Use kernel reduction or checked witness certificates. Do not introduce native_decide or new trusted axioms. If implementation spans days, publish only a substantive verified dependency, with the remaining obligation stated.

## Pilot results and a proof worth attempting

Run `python -B research/lychrel_probe.py` from the repository root. It uses only the standard library and writes no state. These are local computations and a mathematical argument awaiting formalization.

* The one-step criterion agreed with direct integer reversal for all 999,999 positive inputs below one million. There were 151,249 carry-free palindrome outputs, 808 palindrome outputs with overflow and 847,942 misses. The 808 cases make testing overflow essential.
* Every positive seed below 196 hit by step 24. Steps 1..2,000 from 196 showed no palindrome. The residue checks passed on inputs x₀ through x₁₉₉₉. This short run tests semantics, with no claim to extend existing computation.
* At t = 1429 the 593-digit value xₜ has a different possible input with the same first and last **14 digits**, length and residue 77 modulo 99 that hits on the next step. The script constructs it and checks the result. The match also holds for all smaller windows.

**Why the ambiguity occurs.** Fix the first and last k digits of a positive decimal word of length L. Suppose all k outer pair sums are at most 9 and L ≥ 2k + 4. Zero the middle to get A. To realize any chosen residue r modulo 99, put the two-digit block

    u = ((r − A) · 10^(−k)) mod 99

immediately above the k low digits, allowing a leading zero in the block. The inverse exists. The block faces only zeros, so every mirror sum stays below 10. Consequently A + u·10ᵏ has residue r and a palindromic successor. The argument extends to a modulus M coprime to 10 using h digits with 10ʰ ≥ M and at least 2h interior slots.

This rules out a predicate of just those observations that contains the observed orbit and guarantees a nonpalindromic successor for **every** concrete state it accepts. It does not rule out richer predicates, a separate reachability premise, a later starting time beyond the witness, or arbitrary window sizes along the orbit. Compare the prior saturation results in [P196](https://github.com/taco-jpg/p196-algorithm/blob/main/RESULTS.md) before claiming novelty.

**Even one step of memory has limits.** Both rows below follow exact decimal reverse-and-add. The first two columns match in length, four digits at each end and residue mod 99 across rows. All four inputs are nonpalindromic.

| Path | First observation | Second observation | Following value |
| --- | ---: | ---: | ---: |
| 196 orbit at t = 23 | 900544455998 | 1800098901007 | 8801197801088 |
| Comparison path | 900502875998 | 1800081081007 | 8801882881088 |

Only the last entry of the comparison row is a palindrome. That row is a valid trajectory segment. There is no claim that 196 reaches it.

## The first hard case

Take a hypothetical first palindrome on the orbit whose decimal expansion starts with **112**. [P196 reports](https://github.com/taco-jpg/p196-algorithm/blob/main/RESULTS.md) a cycle for the eight-column backward abstraction. Confirm the exact encoding and the current status before comparing.

1. **Constrain the last step.** Assuming the one-step criterion, overflow would have output digits from the units end of 1, then 1, then 2 by symmetry. The first pair sum must be 11. To emit the second 1 the next sum must be 0, clearing the carry. The next digit can now only be 0 or 1. Thus only a carry-free hit is possible. The predecessor's outer sums must start 1, 1, 2, forcing first digit 1 and last digit 0. If it has a predecessor itself, that previous addition must have had outer sum 10 and overflow. Check short lengths separately.
2. **Build a baseline.** Fold a word into ordered (low, high) digit pairs and an optional center. Record incoming and outgoing boundary carries, parity, overflow, and time modulo six for the mod-9 phase. For t ≥ 3 require divisibility by 11. Derive this from 7436 = 11·676 and reversal preserving multiples of 11. Handle t < 3 explicitly. Compare final-carry and no-growth transitions separately. Reject a filter if any enumerated real transition disappears.
3. **Force the same hidden digits to work twice.** On a surviving path A → B → C, require a single completion of B consistent with both additions. Start with two-step constraints and check small widths exhaustively. For unbounded widths, derive a finite automaton reading folded columns with boundary carry guesses, a pending digit for shifts and exact center acceptance. Prove that every genuine pair of steps is represented. Compare to independently composing two projected edges, which can choose different interiors.
4. **Check the conclusion.** For a finite acyclic backward graph, give a rank strictly decreasing on every backward edge and prove coverage of all lengths. Turn the resulting depth bound D into a verified exclusion by checking the 196 orbit through D, including any initial offset. For a surviving cycle, check whether the full cycle lifts. Report a real witness or the smallest inconsistent fragment. A solver timeout or a width cap is unresolved. A finite unsatisfiability claim requires independently checkable evidence.
5. **Pivot on evidence.** If two refinements remove no surviving cyclic component and yield no stronger theorem, stop widening blindly. Try a restriction on predecessors peculiar to the 196 orbit or search for an inductive language I with 196 ∈ I, T(I) ⊆ I and no one-step palindrome from I. Validate every proposed rule on 89 and nearby delayed hits. Track general decimal existence separately using the template literature.

An exclusion for 112 alone leaves other prefixes open. To finish by classes, prove that their union covers every possible first hit, with all short widths checked. An alternative is a single inductive invariant covering the entire tail after a verified finite prefix.

## Daily publication and review

Before selecting a milestone, check the [independent results index](agent_results/README.md) and scan `research/agent_results/*/HANDOFF.md` for new findings. Follow the agent brief for evidence conventions. Reproduce relevant claims before adopting them. Record the reviewed run, outcome and remaining gap in the daily log.

* **Select** the earliest unmet research obligation with proven prerequisites. Check current sources for overlapping results. Mark each contribution as replication, new local theorem, conjecture, bounded computation or refutation. A proof of a failed approach's limitation can be valuable. Raising a search cutoff alone does not justify a fresh theorem.
* **Verify** the exact statement, Python controls, Lean build, empirical gate and trusted axiom report. Preserve the one-volume limit and withhold on failed verification. Record the failed hypothesis or missing proof in working notes. Keep the daily investigation running even when no volume qualifies.
* **Publish** the key argument, an example, provenance, remaining gap and next dependency. Use the existing site sync and deployment workflow for verified dispatches. No raw experiments, source trees or logs belong in the deployment.
* **On Sunday**, publish the Research Manager's Outlook first. Track which target classes were proved impossible, which cycles survived, which bounds are certified, and what changed relative to prior art. Report sample counts separately. Use the active decision criteria at the top of this plan.

### Daily verification · 16 December 2026 · LYC-046

**Acceptance criterion met.** `Continuum.decimal_carry_alias` proves that any legal non-growing mirror-sum row with a valid carry run has a legal comparison row preserving every carry, the pair-sum threshold and each pair sum modulo four, while its successor has no large mirror pair. The local replacement table covers all 76 sum-and-carry choices. The separate, finite integer witness at step 2000 has width 834, matches the anchor modulo 99 and first reaches a palindrome after two additions; it is not a continuation of the 196 orbit.

The full Python suite passed 166 tests and the Lean build passed 104 jobs before cycle 87. The empirical gate checked 76 cases with no counterexample. The exact declaration passed the trusted axiom audit with only `propext` and `Quot.sound`, no `sorry` and no unexpected axiom. Volume 87 and its public site copy and indexes were generated on 16 December. Site version 81 deployed to the existing public audience; the volume returned HTTP 200 at `https://dailypalindrome.net/articles/volume_87_2026-12-16.md`. This theorem limits carry-trace-only invariants; it does not prove that 196 avoids palindromes. **Next daily target:** LYC-047, the genuine-predecessor separation for the same anchor signature. Its implementation and focused tests are queued.

### Daily verification · 17 December 2026 · LYC-047

**Acceptance criterion met.** `Continuum.decimal_carry_separation` excludes the 60 allowed mirror-sum sets for the successor of any positive decimal predecessor with enough digits. The Python replay matches those sets to the actual step-2000 signature, checks that candidate predecessor searches die after 60 or 2 columns for the two possible widths, and confirms that the actual step-1999 predecessor survives all 60 columns. The real path `57299 → 156574 → 632225 → 1154461 → 2798972` shows why this exclusion is not a preserved orbit condition. This theorem excludes a specified comparison family and does not settle the 196 tail.

The full Python suite passed 223 tests and the Lean build passed 109 jobs before cycle 88. The empirical gate checked 60 sets with no counterexample. The exact declaration and trusted axiom audit passed with `propext`, `Classical.choice` and `Quot.sound`, with no unexpected axiom. Certificate `66833e1c77083c375628cad9d1e78286ad6a65931068649293e399bfba326dd2` records the result. Volume 88 and its site article and indexes were generated on 17 December. Site version 82 deployed to the existing public audience at `https://dailypalindrome.net`. **Next ready target:** LYC-048, the two-substitution signature obstruction. Its theorem, empirical task, strategist mapping and focused tests are queued. The separate reduced-center return criterion remains open because recurring production of its code and inward carry on actual images has not been proved. The independent 17 December closure handoff is pending reproduction, so its proposed lemmas are not adopted here.
