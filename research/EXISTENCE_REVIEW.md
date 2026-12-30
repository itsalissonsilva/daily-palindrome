# Decimal Lychrel existence · Review and research plan

20 December 2026 · [Working plan](LYCHREL_PLAN.md) · [First returns](RETURN_0001.md) · [Route checker](return_joins.cjs)

**I would try to prove closure for one family of finite decimal words.** The best place to start is the alternating construction with carry signal `0001`, because a single observation at each return checks the exterior and leaves the entire middle available for induction. Below I give a new restriction on those returns and a test for any proposed family. I have no proof of existence or of universal termination.

## What would settle the conjecture

Write \(T(n)=n+\operatorname{rev}_{10}(n)\). I want one positive integer \(n\) such that \(T^t(n)\) is nonpalindromic for every \(t\ge1\). For a number of width \(w\) write \(p_i=d_i+d_{w-1-i}\) in units-first order. A row is free if every \(p_i\le9\).

The [Lean criterion](../formal/Continuum/Criterion.lean) gives two ways to hit a palindrome. The input is free or all its sums belong to \(\{0,11\}\). In the second case the output is free. Thus **one orbit with only finitely many free rows suffices**. Start beyond the last one and either kind of hit is impossible. Conversely, a seed avoiding every positive-time hit has no free row. A negative resolution has to force a free row from every finite seed, which by restarting would force infinitely many.

For the positive direction, let G denote an addition that increases width and S one that preserves it. [Lean proves](../formal/Continuum/AlternatingGrowth.lean) that perpetual GS from width at least two suffices. The outer sums then alternate between 17 and 8. A proof for an arbitrary seed would still leave 196 open unless we can connect the orbits and check the earlier steps.

## Where the approaches stand

| Approach | Result and limitation | Decision |
| --- | --- | --- |
| [196, energy](LYC_041_045.md) and [carry signatures](LYC_048_050.md) | Lean excludes hits through step 2,115. Propagating the specified independent intervals eventually loses the energy certificate. The substitutions in LYC-048 preserve the proposed signature while changing the future. | Keep the publication queue separate. A further prefix or another refuted signature leaves the existence proof where it was. |
| [Width checkpoints](196_CLOSURE_REVIEW.md) and [ordered ancestry](ORDERED_ANCESTRY.md) | Full ordered growth codes determine the next block. A candidate still has to protect the last stay and preserve membership at the next checkpoint. | Reuse the exact transitions and center check. Return to the 196 anchor when there is a predicate to test. |
| [Universal termination](UNIVERSAL_TERMINATION.md), [ordered descent](ORDERED_DESCENT.md) and [Ramsey comparisons](RAMSEY_TERMINATION.md) | Working arguments obstruct the proposed sums of single or adjacent costs with finite corrections. Bounding a constant bit at each fixed cut does not force all cuts to clear together as width grows. | For a negative proof, study how the first carry changes position in a single history. Test any synchronization claim against the delayed hits and the [control with its first free row at step 292](UNIVERSAL_TERMINATION.md). |
| [Growing exteriors](DECIMAL_CONSTRUCTION.md) and [reduced centers](REDUCED_PREFIX.md) | One family guarantees \(80k\) safe additions by consuming \(k\) repeats. Its initial width grows with \(k\). The [completed handoff](agent_results/canonical-29/2026-12-18_0016_agent/HANDOFF.md) reports exclusion of the last 29 representatives for the exact 48-pair five-position wave. | Retire that specific return pending independent audit. Longer periods and different centers remain open. |
| [GSSS](GSSS_REACH.md) | Three finite centers grow by adding 9s. The known three-round exterior supplies incompatible carries. The first common period still open for those centers is 12 rounds, or 48 additions. | Keep this as the independent construction to try next. The five-position GS search used 48 **pairs**. |
| [Temporal carries](CARRY_HISTORY.md) and [first returns](RETURN_0001.md) | For eventual period at most seven GS pairs of the reverse stay carry at column 9, the surviving signals are `0`, `1` and `0001`. The last admits a return test without imposing a period on the deeper columns. | Start here. Eliminating all three would still leave longer or aperiodic signals and other growth schedules. |

For comparison, the [external self-similar search](https://github.com/dew-web/lychrel-self-similar#readme) reports exclusions for decimal two-run families through period 23 and leaves the alternating pattern at period 24. Its December notes also describe checking a symbolic repetition parameter in other bases. I would borrow that check if a repeating interior appears here. The template restrictions do not cover arbitrary finite middles.

## A new restriction on successive returns

In case `0001`, sample the full symmetric middle at phase D, after removing the ten known sums at each end. One block consists of four GS pairs in D,A,B,C order. The first sum at successive D samples must eventually return to 6 along one of

\[
66,\quad 646,\quad 656,\quad 696,\quad 6456.
\]

Consecutive words share the final 6. An actual middle emitting allowed words forever is sufficient. The two [finite examples](RETURN_0001.md#5-finite-constructions-and-checks) last 51 and 102 pairs respectively. In the second example the D samples begin with (6,13), (5,6), (6,15), (9,1) six times. After 96 pairs the next sample starts with (6,12). The first sum has returned to 6 even though the second has already changed. Leaving the prescribed exterior need not produce a palindrome.

I tested how much freedom remains when two successive routes share the same **ten** middle sums. At D mark \(F=(6,15)\) and \(I=(6,18)\) in the first two positions. A route runs from one mark to the next and can include several returns to 6. I use zero-based indices in [the list of 14 routes](return_0001.json).

| Route | Successive two-sum observations at D |
| --- | --- |
| 0 | F, (6,13), (4,9), F |
| 3 | F, (9,1), (6,13), (5,6), F |
| 8 | F, (9,1), I |
| 12 | I, F |
| 13 | I, I |

**Of 130 ordered pairs matching at a mark, 42 occur in the ten-column graph.** Chaining those pairs permits 153 triples, of which 104 occur. For example, both \((0,3)\) and \((3,3)\) occur, but \((0,3,3)\) is impossible there. In fact route 0 forces the next two routes to be 3 and 8.

**Every nine consecutive routes on an eventual surviving path contain 3 or 13, or contain both 8 and 12.** The bound of nine is sharp in this projection. This is a necessary condition on the tail of a hypothetical infinite `0001` trajectory. A finite transient can violate it.

### Computation and proof of the bound

The [checker](return_joins.cjs) rebuilds the recurrent graph from the four cut records using the existing column arithmetic. It checks the vertex counts at depths six through ten, ending with 1,485,962 vertices. At a given depth an infinite path in a finite graph eventually stays in one strongly connected component, so the pruning is sound for a tail. The [earlier mark argument](RETURN_0001.md#2-why-every-infinite-trajectory-must-return) guarantees repeated visits to F or I.

I start with all 283,690 marked vertices. To follow a route, advance four edges at a time, split the endpoints by their two observed sums and stop each path at its first mark. For the next route keep exactly those endpoints. This gives the pair and triple counts above.

For a forbidden set of routes, replace the current set of vertices by the union of its endpoints along all permitted routes. Induction gives exactly the endpoints after each number of permitted routes. These sets decrease because the initial set includes every mark and the operation preserves inclusion.

| Routes omitted | Endpoint counts starting at zero routes |
| --- | --- |
| 3, 8, 13 | 283690, 23993, 4040, 2951, 1864, 1572, 1225, 466, 455, 0 |
| 3, 12, 13 | 283690, 22234, 7517, 3525, 2937, 2590, 1831, 1499, 1044, 0 |
| 3, 13 | 283690, 37117, 24572, 18164, 15869, 15556, 15416, then constant |

The first two rows prove the claim. The third leaves a nonempty finite graph with a cycle avoiding both 3 and 13. Thus a proof based on those two routes alone would miss a possible switching history. Every calculation here leaves the reverse inputs beyond the cut free. No surviving cycle establishes a decimal seed.

## Next proof attempts, in order

1. **Check one return on the complete middle.** Encode one half from the outside inward, with an end symbol for the empty center or a doubled central digit. Build the relation for one GS pair by tracking both carry directions, the pending digit from growth and the phase. At the center require the two scans to agree after the shift. Compose four pairs, then stop on the first return to 6 in one to three blocks. Check equality with `firstReturn` in [the direct implementation](return_0001.cjs) on short legal middles of both parities and replay the two long controls. Prove the arithmetic correspondence for arbitrary length before accepting a certificate.
2. **Test closure with an explicit counterexample when it fails.** Start with repeated route 3, the 16-pair cycle seen in the first 96 pairs of the second example. Require the return to follow the prescribed part of the cycle, with a phase label distinguishing the two occurrences of 6. Allow the deeper sums to vary. Try a regular language of folded middles with phase, adjacent sums and center restrictions. For each proposed language \(L\), produce a concrete member and check emptiness of both \(L\setminus\operatorname{dom}R\) and \(R(L)\setminus L\), where \(R\) is the exact first return. On failure extract a shortest rejected input or escaping image and replay it arithmetically. A failure of one language excludes only that language.
3. **Keep mixed histories if the fixed itinerary fails.** Use the nine-route bound to sample at 3, 8 or 13 and retain the shared middle at every join. Test the forced continuation \(0,3,8\) and the forbidden \(0,3,3\) on the recurrent projection. A proposed invariant that admits arbitrary interiors after ten sums already fails the [constant continuation tests](RETURN_0001.md#4-what-a-closed-family-must-exclude). If refinements only push the failing position inward, switch to an explicit repeating interior with a proved update of its repetition count. Do not infer impossibility from a size limit.
4. **Run the independent GSSS test if closure stalls.** Join the physical forward graph to the backward demands of A, B and C over 12 rounds. Require a closed walk returning to its own starting vertex with all carry choices consistent. Reconstruct the exterior of any match, check all 48 additions, then prove the padding law for arbitrary repetition count. An exclusion at every width requires exhaustion or a proved repeating set of demands with no physical contact. A cutoff leaves this case open.
5. **Finish with an integer and an induction.** Split the initial sums into decimal digit pairs, verify the leading digit and the center, and prove that each accepted return produces the next complete row. For variable return lengths, include the intervening D rows and apply [the fixed four-pair family theorem](../formal/Continuum/AlternatingGrowth.lean). A negative resolution instead requires a proof for every growth schedule, including trajectories whose first carry moves arbitrarily far inward.

## Verification scope

I reran the following checks. The route result uses the existing transition table and component routine. It is a computer-assisted deduction outside Lean. I did not recompute the separate 29-case handoff, the full GSSS searches or the full constant-tail census.

~~~powershell
node research/outer_carry.cjs
node research/carry_history.cjs --replay
node research/return_0001.cjs --replay
node research/return_joins.cjs
node research/gsss_reach.cjs verify
Set-Location formal
lake env lean Continuum/Return0001.lean
lake env lean Continuum/CarryHistory.lean
lake env lean Continuum/AlternatingGrowth.lean
~~~

Lean checked the local observation theorem without axioms, the three four-pair carry tests with `propext`, and the two alternation implications with the standard trust set. The local checks assume the specified inputs. The remaining proof must show that one finite decimal middle supplies them at every return.
