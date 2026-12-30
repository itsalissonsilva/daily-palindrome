# Ordered ancestry and the remaining obstruction for 196

16 December 2026 · [Research plan](LYCHREL_PLAN.md) · [Width induction](WIDTH_INDUCTION.md) · [Reproduction](ordered_ancestry.py)

**Persistence is open.** An extension by one older step imposes a specified new divisibility test on the ordered carry history. The tests apply to all endpoint rows. For zero runs there is an additional restriction with no carry history supplied. Both results are uniform in time. Neither proves that every candidate failure eventually disappears.

## 1. What a longer history forces

Write T(n) = n + rev(n). Let P be the polynomial of the mirror sums pᵢ = dᵢ + d_{w−1−i}, units first. A row is F if every coefficient is at most 9. A stay S preserves width and a growth G adds one digit. As before, a palindrome implies an F visit, either immediately before the hit or at the hit itself in the exceptional overflow case.

For each step record the ordered carries c₀,…,c_w, with c₀ = 0 and g = c_w. Define eᵢ = cᵢ − 10c_{i+1} for 0 ≤ i < w. When g = 1 append e_w = 1. At the **new** width w+g put Eᵢ = eᵢ + e_{w+g−1−i}. The actual decimal column equation gives

    P_next = 2P + E          on S
    P_next = (1+X)P + E      on G.

For a suffix of d steps, form D from the carries alone. Start it at zero and apply these same recurrences with E for each step in chronological order. If there are s stays and g growths, the terminal polynomial Q satisfies

    Q − D = 2^s (1+X)^g P_start.                                    (1)

The [Lean theorem](../formal/Continuum/CarryLift.lean) `decimal_ordered_lift` proves the coefficient identity for **every** matching history, including the two ends. It stores positive and negative parts separately. Its `spread` function adds the reflected old coefficient at the new width. Symmetry makes this ordinary adjacent addition with zero padding. Lean stores newest step first. The [Python implementation](ordered_ancestry.py) stores oldest first and checks the binomial expansion separately.

### Extending the history at the older end

Fix Q and a proposed suffix, with M = 2^s(1+X)^g. On prepending a step with correction E, the new D is D + M E. This proves the following tests without treating carry choices as independent.

* An older S requires **every** coefficient of Q − D_new to be divisible by 2^{s+1}. After stripping the old factor M, the residual row minus E must be even in every position.
* An older G requires Q − D_new to have an additional factor of 1+X. After stripping M and subtracting E, the alternating sum must vanish. Equivalently the coefficient of degree g in the expansion of Q − D_new about X = −1 must vanish as well as all lower ones.
* The quotient must be a genuine mirror row of the correct width. Check positivity at the edge, symmetry, coefficients in 0,…,18 and an even center at odd width. Recompute the entire carry sequence forward and compare every bit. Any valid row can be split into digits, so with replay these checks are sufficient as well as necessary for a fixed carry sequence and target. For a first F also require a nonzero carry somewhere in every earlier step.

This gives nested conditions on **specified histories**. It does not show strict shrinkage of the set of endpoints when all possible older carry words are allowed. In particular, a real orbit satisfies (1) automatically. At the 196 anchor the required starting polynomial is exactly 7 + 18X + 7. The terminal residual at position i is therefore

    2^s [7 C(g,i) + 18 C(g,i−1) + 7 C(g,i−2)],

where out-of-range binomial coefficients are zero. There is no freedom to choose a start from a larger width class here.

## 2. An exact local test at every late time

Five stays annihilate the initial term of (1) modulo 32. All mirror sums lie in 0,…,18. Thus **Qᵢ is the least nonnegative residue Dᵢ mod 32**, including when it is zero. No candidate endpoint is needed to compute D. At any one position the contribution of an older E spreads inward by at most the number of later growths. For eleven steps the number is at most six.

### Why eleven steps suffice

The [two-column speed proof](../formal/Continuum/OrderedSpeed.lean) gives 2g ≤ d+2 for any d ≥ 7 starting at width at least two. The earlier one-column potential gave d+3. Equality in the old estimate requires every step to be tight and the final outer sum to be 1. Reading the final seven steps backward forces the outer sums

    1 ← 10 ← 9 ← 18 ← 9 ← 18 ← 9 ← 18     (latest on the left).

In forward order, the first 18 → 9 makes the second mirror sum at least 8. The next 9 → 18 makes it at least 16. The following 18 → 9 keeps it at least 10. This prevents the next 9 → 18, which would require a second sum at most 9. This excludes equality at **all** lengths from seven onward. At d = 11 it gives g ≤ 6 and s ≥ 5.

The threshold is sharp for this particular modulo-32 computation. Starting at 9219 and taking ten steps gives six growths. The actual row is (1,8,9,6,6,6,6,9,8,1), whereas reducing only D gives (1,24,25,22,22,22,22,25,24,1). This would reject a genuine F. The example concerns this formula only. There are different recovery results in the project's [archived P196 material](https://github.com/taco-jpg/p196-algorithm/blob/8973771e889a4de97d7e02fb1ef434a02c649ba4/RESULTS.md), including recovery from nine complete observations.

## 3. Exactly where the backward search branches

The [inverse theorem](../formal/Continuum/OrderedInverse.lean) concerns rows, not the individual split of two digits. Fix the child row and the parent width.

* For S, the parent row is unique once one parent parity bit is specified at each **child 9**. No bits are needed at any other letter.
* For G, one parity bit per parent pair suffices. This is an upper bound. It need not be necessary to use every bit.

For S, read toward the center, carrying the low incoming bit a and high outgoing bit b. Write f for the low outgoing bit and e for the high incoming bit. If u and v are the parent and child sums at that position, then

    2u + a + e = v + 10(f+b).

The parity of v determines e given a. Unless v = 9, the two outgoing bits agree. In fact different outgoing bits require u = 9 and output digits 0 and 9. If v = 9, the two choices of f would change u by 5, so parity distinguishes them. The bits f,e become the next a,b.

For G, use the [growth code](../formal/Continuum/GrowthCode.lean). In unshifted notation the child determines successive code symbols z uniquely because the exceptional swap of −1 and 10 is invertible. The parent letter is either z or z+9, except that the exceptional symbols can arise from 9. The two ordinary lifts have opposite parity. The exceptional case is also resolved by the bit. Reflection lets a half word determine the rest. Neither calculation says arbitrary bit assignments pass the center or carry checks.

## 4. Unbounded tracing of zero runs

Index mirror sums starting at zero. Take any interval [l,h] of at least three zero sums in an actual output. For the actual growth bit g, the parent interval **[l−g,h]** consists entirely of zeros or entirely of 9s. Thus every backward growth adds one forced position, and a stay preserves the length. This works across either type of center.

To see this, a zero sum forces both output digits to vanish. For two adjacent old positions with both corresponding outputs zero, the two column equations at a position imply that the incoming bits agree and the outgoing bits agree. The adjacent position exchanges these boundary bits. If they differ, one of the two nonnegative parent sums would have to be −1. Thus all bits agree and both sums equal nine times that bit. With growth the paired outputs are shifted by one, leaving at least two overlapping positions. The remaining low and high equations force the two flanks to have that same value. The length assumption matters. The parent (11,0,9,10,9,0,11) has a growing output with two adjacent zero sums and a mixed parent interval.

The [Lean proof](../formal/Continuum/OrderedAncestry.lean) traces the interval back until a 9 block occurs or the initial row already contains the expanded zero block. The latter is impossible for (7,18,7). Consequently any such run at time t on 196 has an earlier time s and a growth count g with

    g = W(t) − W(s) < l,     0 < t−s ≤ 4g+4 ≤ 4l,
    pᵢ(s) = 9 for all l−g ≤ i ≤ h.

At l = 1, growth would require extending to index zero, which is impossible. A stay could create the 9 branch here only if a carry entered index one. This requires an outer sum at least 10, contradicting a stay. Thus **positions 1, 2 and 3 cannot all be zero at any time on 196** when present. Many F rows have no such zero interval. An induction that silently continues a zero block through a possible 9 branch would be invalid.

## 5. Checks and proof boundary

Run from the project root

```powershell
python -B -m research.ordered_ancestry
python -B -m unittest discover -s tests -q
Set-Location formal
lake build
```

* The replay checks the binomial identity and inverts the full 2,115-step history to the initial row of 196. At time 3,460 the 11-layer calculation recovers the exact row, whose first sum at least 10 is at zero-based index 16. A witness confined to positions 0 through 15 therefore fails on the real trajectory.
* Through step 2,115 there are 266 maximal zero intervals of length at least three counting both sides of the full row at each time. Of these, 95 expand before reaching their 9 ancestor. The largest traced block has length five.
* Exhausting 10,467 valid rows of widths one through six finds no collisions in the inverse parity keys. On seed 1000206827388999999095750 the first F at step 292 has width 132. The decoder accepts this actual failure, and the earlier 292 carry words are nonzero. Its final eleven flags are SGGSSSGSSSG in forward order. Its endpoint has no triple zero. The residual in (1) survives **185 factors of 2 and 107 factors of 1+X** with genuine positive ancestry. This shows why accumulating many divisibility conditions alone does not suffice. The example has a different starting row and does not meet the depth requirement for 196.

### The unresolved implication

`decimal_carry_persistence` requires that for every genuine eleven-step window from the orbit of 196, at least one residue be 10 through 18. The already verified initial segment covers earlier times, and the first-hit reduction handles exceptional overflow. This is a conditional theorem. Complete reconstruction does not prove that such a witness must occur.

The next proof target is a transfer rule on **overlapping** windows. At a proposed first F, retain the actual common ten layers when removing the newest layer and extending one step backward. Use the parity restrictions on new parent letters and the full divisibility tests, not independently chosen witnesses for each column. Test any proposed descent against the delayed failure above. A rule valid at all seeds must explain how it distinguishes the seed, depth, or history of 196 before it can exclude this trajectory.
