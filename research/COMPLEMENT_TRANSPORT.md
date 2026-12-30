# What a first failure would force on complementary parts of 196

16 December 2026 · [Research plan](LYCHREL_PLAN.md) · [Integer replay](complement_transport.py) · [Tests](../tests/test_complement_transport.py)

**196 is open.** I would stop enlarging the transition graph. The useful distinction is between a measurement that detects a carry and a mechanism that transmits one. Here is a symmetry of decimal addition that transmits information between distant intervals. It also gives a precise description of how the transmission can fail. The final section proves an obstruction to a broad class of algebraic measurements.

## What survives the review

Write T(n) = n + rev(n). The full word p consists of the sums of opposite decimal digits, including a doubled center. Write F if all sums are at most 9. By the [palindrome criterion](../formal/Continuum/Criterion.lean), an ordinary hit is preceded by F and an exceptional overflow hit is itself F. Any F produces a palindrome on the next addition. It therefore suffices to exclude F. The [verified base](../formal/Continuum/FirstDepth.lean) allows us to work from step 2115.

* [Fourier energy](ENERGY_PERSISTENCE.md) gives a valid sufficient inequality Q > 9S. It asks for more than one carry. [Two consecutive observations](STRUCTURAL_PROOF.md) can match the real energy, width and residue and still lead to a hit. The inequality on the actual orbit remains open. The obstruction below has different hypotheses.
* [Width induction](WIDTH_INDUCTION.md) supplies the right quantifier, every width including all intermediate steps. [Ordered ancestry](ORDERED_ANCESTRY.md) reconstructs rows from carries. Reconstructing a row leaves the question of its survival intact.
* The [independent work](agent_results/2026-12-15_2207_settle-196/HANDOFF.md) proves strong restrictions on possible endpoints. Even a zero-density set can contain the one endpoint that matters. The delayed failure below has a genuine history with the center included. Restricting its starting row to 196 is essential.
* The [prior review](STRATEGY_REVIEW_196.md) explains the logical closure requirement. A finite classifier is one possible proof format. Searching for every arrow in classifiers of increasing size is unnecessary for the argument here.

## Complement symmetry

Call two intervals complementary if they read A and 18−A entry by entry in the full word. They may be far apart. Require that the first and last letters of A differ from 9. Internal runs of 9 are allowed. Call a value above 9 high and one below 9 low.

**Rigidity theorem.** Suppose a single addition sends the row to F. Then every such complementary pair obeys the following restrictions, with the same choice of case throughout the row.

* **Growth G.** Replace each letter a other than 9 by r(a) = a − 9[a > 9]. Inside a run of 9 use 9 between two low letters and 0 between two high letters. Opposite flanks are impossible. The reduced word must alternate u, 9−u, u, 9−u, … throughout the interval.
* **Stay S.** Delete the 9s. What remains must be a factor of the periodic word …4,4,14,14,4,4,14,14,… . This statement concerns the deleted word only.

These are necessary restrictions. They do not guarantee failure. In particular a row with few complementary intervals can satisfy them vacuously.

### Proof

Let fᵢ be the outgoing carry at i reading p from the units end, and bᵢ the outgoing carry at i reading from the other end. The incoming bits are fᵢ₋₁ and bᵢ₊₁, with exterior bits zero. Symmetry of p identifies the second computation with reflection of the first. For one column use

    a + h = 10k + d,          (18−a) + (1−h) = 10(1−k) + (9−d).

Thus complementary inputs with opposite incoming bits yield complementary digits and opposite outgoing bits. A letter other than 9 sets its outgoing carry independently of the incoming bit. At the two ends of complementary intervals this initializes the two scans. Paired f bits are opposite throughout, and so are paired b bits.

For a stay the new sum is

    qᵢ = 2pᵢ + fᵢ₋₁ + bᵢ₊₁ − 10(fᵢ+bᵢ).

Consequently paired interior sums add to 18. In F both must equal 9. Even at the ends, sums 5 through 8 or 15 through 18 force qᵢ ≥ 10. Excluding those and their complements leaves only 4, 9 and 14. At any internal 4 or 14, qᵢ = 8 + fᵢ₋₁ + bᵢ₊₁. Equality to 9 requires opposite incoming bits. Each 9 passes its incoming bit unchanged, so the nearest non-9 letters on the two sides differ. In the deleted word this says that every letter two places later is its complement. This is exactly the stated period-four condition, including factors of lengths one and two.

For a growth the new sum at the join of old columns i−1 and i is

    qᵢ = (pᵢ₋₁ + fᵢ₋₁ − 10bᵢ₋₁) + (pᵢ + bᵢ − 10fᵢ).

An absent bracket at an outside end is zero. At the ends this uses the appended carry 1. Each bracket at a non-9 equals r. On a 9 run flanked by low and high in that order, the brackets belonging to a 9 are −1 in the first role and 10 in the second role. Thus a run of length L yields

    10 + r(left),  9 repeated L−1 times,  r(right) − 1.

Reversing the flanks reverses the rule. An exterior flank uses 0. The high side has switched ends and at least one sum is high, contradicting F. On a stay such a mixed run instead gives L copies of 9 without controlling the flanks.

In the absence of mixed runs fᵢ = bᵢ everywhere. Both brackets reduce to r as specified above. Two complementary intervals have complementary r values adding to 9. At every internal join the two child sums therefore add to 18. In F each equals 9, forcing rᵢ = 9−rᵢ₋₁. This proves the theorem.

### The exceptions really can be long

Take the half word (outer,0), A, 0, (18−A), 0 and reflect it around an empty center or a single 0. For S take outer 1 and A = (4,4,14,14) repeated any positive number of times. The internal nonzero columns give 9, end columns give at most 9 and guards give at most 2. For G take outer 10 and A = (2,7) repeated any positive number of times. Both reduced intervals alternate 2 and 7 in opposite phases and guards prevent any sum above 9. Both inputs contain a carry and both successors are F. Thus even arbitrarily long exact complementary matches can disappear into a row of sums at most 9. The tests also cover inserted 9s.

### A certificate and a counterexample to its propagation

Take adjacent sums (a,b) and (18−a,18−b) with neither a nor b equal to 9. If at least one of a,b lies outside {4,14} and r(a)+r(b) differs from 9, the row and its successor both have a carry. The row contains a high letter and its successor violates both alternatives for F. No growth schedule, density estimate or transition table is needed.

At step 2115 of 196, the pairs (0,2) and (18,16) start at zero-based positions 151 and 410. Growth produces 2 and 16 at positions 152 and 411. The next two steps are stays. At step 2116 the pairs (1,3) and (17,15) work. At step 2117 the pairs (0,0) and (18,18) work. They occur in different places.

For the seed 1000206827388999999095750, step 290 has (4,8) and (14,10). The next row still has a carry but has **no** such certificate. Growth at 291 then produces F at 292 and a palindrome at 293. Thus the implication “one such pair today gives one tomorrow” is false, even late on a genuine trajectory.

## One proof question to pursue

Work with the actual addition diagram from (7,18,7), retaining both exterior carries and the true center. Try to prove that from the verified anchor onward the diagram cannot have a horizontal row on which **every complementary interval simultaneously obeys the applicable periodicity condition**. This is a sufficient conjecture, stronger than persistence. It can be falsified by one actual row even if that row still gives a carry.

The reason to work with intervals is that their interior equations commute with complementation exactly. A growth transports a matched interval of length L to L−1 paired positions. A stay transports its L−2 interior positions. Only matched intervals with non-9 ends can immediately reinitialize the two scans without additional data. This explains both why the method can work locally and why following one finite interval cannot prove persistence.

The proposed proof step is to trace the **ends** of matched intervals backward from a putative common periodic row. There is a signed equation for this. For any displacement d, write

    Hᵢ = pᵢ + pᵢ₊d − 18
    Lᵢ = fᵢ + fᵢ₊d − 1            Rᵢ = bᵢ + bᵢ₊d − 1.

Use the same displacement on the child. Adding the column equations gives, wherever both copies of each column occur,

    S   H'ᵢ = 2Hᵢ + Lᵢ₋₁ + Rᵢ₊₁ − 10(Lᵢ + Rᵢ)
    G   H'ᵢ = Hᵢ₋₁ + Hᵢ + Lᵢ₋₁ − 10Rᵢ₋₁ + Rᵢ − 10Lᵢ.

Both HᵢLᵢ and HᵢRᵢ are nonnegative. For example Hᵢ > 0 forces a high letter in the pair, so the two outgoing bits in either direction cannot both vanish. The negative case is reversed. On a complementary interval all three quantities vanish. Consequently for S on a match [l,h] of length at least two, H' at l and h is exactly L at l−1 and R at h+1 respectively. A first F requires both to be nonpositive. Interior values vanish automatically. For G the internal joins vanish, leaving the two outside joins to check. At the physical boundary use the original zero incoming bits and the growth convention above.

The unresolved step is to show that the constraints at these ends, **using the same carry bits for all displacements and times**, cannot all be reconciled with the seed. A proof must handle the possible disappearance of every useful match. The control at 291 demonstrates exactly that risk. No incompatibility theorem of this kind has been established. A counterexample on 196 retires this sufficient conjecture. Finding more matching pairs in a longer prefix would not prove it.

## Why a large family of order-sensitive measurements cannot suffice

**Spacing lemma.** Keep the first sum at least 10, retain the center and separate every positive sum from the next by at least one zero. The addition grows. A 9 receives no carry from either side. In the growth formula each reduced value lies between 0 and 9 and no adjacent two are positive. Hence q is F and a palindrome is reached in at most two additions. The separated row is legal because every sum in 0,…,18 can be split into two digits, with a positive leading digit for the first pair. An odd center stays even.

**Fixed-width obstruction.** Read the first m = floor(W/2) sums with any k-state deterministic machine whose zero transition is a permutation of order e. The other letters may act arbitrarily. For m ≥ (1+e)ke, every word starting at 10 or above has a legal substitute of the same width, first sum, center and final state that reaches a palindrome in at most two steps.

Keep the first letter. Remove loops between equal pairs (state after a nonempty prefix, prefix length modulo e) until the remaining word has length j ≤ ke. This preserves the final state, first letter and length modulo e. Put e zeros after each remaining letter. Append the remaining m−(1+e)j zeros. The last number is a nonnegative multiple of e. The state is unchanged. Reflect around the original center and apply the spacing lemma.

Every positive orbit continued indefinitely has unbounded width and infinitely many growths. A growth needs outer sum at least 9. A growth with outer sum 9 gives outer sum 10 next. Thus the construction applies at arbitrarily late times on 196. A forward-closed safe rule based only on these observations is impossible, even with the exact time and width as extra labels. The substitute can be assigned the same label. It is **not** claimed to be reachable from 196. The conclusion concerns a rule required to be safe and closed on all accepted states. It does not apply to a proof with additional ancestry hypotheses.

The example reader in the replay combines noncommuting permutations of three points with the sum modulo 9. Its zero action has order 2. At step 2115 it produces an 882-digit substitute with just 22 nonzero sums, the same reader state (2,2), and next maximum 9.

**Continuous version.** Let M(w) be an ordered product of fixed finite-dimensional unitary matrices Uₐ, one per letter. For every ε > 0, at all sufficiently large lengths the same-width substitute can be made to satisfy ‖M(w) − M(substitute)‖ < ε in operator norm.

For each first letter separately, take a finite ε/2-net of normalized products M(u)U₀^{−|u|} with centers represented by actual nonempty words. This exists by total boundedness of the unitary group. Let J bound their lengths. By compactness two distinct nonnegative powers of U₀ are within ε/(2J), giving a positive L with ‖U₀^L − I‖ < ε/(2J). For m ≥ J(1+L) choose a representative u of length j approximating the normalized product of w. Insert L zeros after each of its letters and pad with zeros to length m. Replacing each inserted block by the identity costs less than ε/2 in total by telescoping and unitary invariance. This compares the result to M(u)U₀^{m−j}, within ε/2 of M(w). Apply the spacing lemma again.

This rules out a uniform positive separation in any fixed finite collection of these products. It leaves open exact comparisons without a margin, nonreversible zero actions, and the full width-dependent Fourier transform. In particular the argument makes no claim against the actual inequality Q > 9S on 196.

## Reproduction

From the root run `python -B -m research.complement_transport` and `python -B -m unittest discover -s tests -p test_complement_transport.py -v`. These are direct integer checks. The general proofs above are mathematical arguments, without a new Lean formalization.
