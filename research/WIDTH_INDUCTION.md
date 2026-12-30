# Width induction, periodic residues and a sharp gap

16 December 2026 · LYC-058 through LYC-063 · [Daily plan](LYCHREL_PLAN.md)

**196 remains open.** The width test below is exact. The missing proof is that it always passes on the trajectory from 196. A family of substitutions rules out closing that induction using a fixed collection of periodic modular summaries alone. A separate argument proves a sharp universal restriction on **successive** widths with palindrome visits. It allows an isolated first visit.

## 1. One induction step per width

Write T(n) = n + rev(n), with ordinary decimal reversal, and W for decimal length. Read digits from units upward. Put pᵢ = dᵢ + d_{W−1−i}, including a doubled central digit. Call the row F when every pᵢ < 10. Write G when T adds a digit and S when it preserves width. F implies S. The project's [palindrome criterion](../formal/Continuum/Criterion.lean) covers both ordinary and exceptional hits. In the ordinary case the input is F. In the exceptional case the output is itself F. Thus excluding F everywhere suffices and a single F always gives a hit on the following step.

Take checkpoints **immediately before** growth. The first one from 196 is x₁ = 887. Let x be a checkpoint and y = T(x). After k stays let z = Tᵏ(y) be the next checkpoint. The [width return proof](../formal/Continuum/WidthReturn.lean) gives 0 ≤ k ≤ 4 and W(z) = W(x)+1. Every orbit from a positive seed has unbounded width. An input to G cannot be F.

The endpoint integers recover k on 196. Every reversal preserves the residue modulo 9, so z ≡ 2^{1+k} x mod 9. The orbit never leaves the units modulo 9, and the five possible powers are distinct. This is the [width clock](../formal/Continuum/WidthClock.lean). It assumes a genuine transition. It cannot establish that an arbitrary pair of integers is adjacent.

### The algebraic test

Let cᵢ be the carry into position i with c₀ = 0. Write B(u) for the integer with decimal digits c₁,…,c_W **in that order**, the first carry most significant. For v = T(u) and g = W(v)−W(u), reversing the column equations gives

    10 rev(v) + 99 · 10^g B(u) = 10^{g+1} v.

The factor 99 comes from exchanging the directions of the incoming and outgoing carries. B(u) vanishes exactly at F. In particular, for S we have 10 T(v) + 99 B(u) = 20v. See [ReverseCost](../formal/Continuum/ReverseCost.lean).

For k = 0 there are no stays to test. Otherwise put d = k−1 and compute

    M = 10 (2^d T(y) − z) / 99
      = Σ_{j=0}^{d−1} 2^{d−1−j} B(Tʲ(y)).

The second line follows by iteration of the S identity. Since d ≤ 3, each coefficient in a decimal column is at most 7. There is no carry between columns. In each digit of M, one bit records a carry at that column for each of the first d stays. The [endpoint test](../formal/Continuum/EndpointTest.lean) says that all k stay inputs avoid F exactly when

* the bitwise OR of the decimal digits of M is 2^d−1, and
* z > rev(z), which tests the last stay by the same S identity.

For x = 1067869, z = 60744805 and k = 3, the quotient 1222210 contains both required bits but no digit 3. Different positions can supply the two witnesses. This rules out requiring a single column throughout.

### Exact induction obligation

Find a predicate I(t,x) true at (1,887). For **every** accepted positive checkpoint x with a genuine next block G Sᵏ ending at z, prove both the test and I(t+1+k,z). The theorem `decimal_width_induction` then excludes every positive-time palindrome from 196. This theorem has two hypotheses. We have no unconditional proof of them for a suitable I.

The [replay](width_return.py) checks the test against direct carry traces. Counts use the width of x, and unsafe means at least one F input among the stays.

| Sample | k=0 | k=1 | k=2 | k=3 | k=4 |
|---|---:|---:|---:|---:|---:|
| Pre-growth inputs among 1 through 50,000 | 2549 | 1569 | 6120 | 5602 | 1610 |
| Unsafe among these | 0 | 663 | 3963 | 4466 | 1570 |
| 196 at widths 3 through 899 | 116 | 473 | 172 | 101 | 35 |
| Unsafe among these | 0 | 0 | 0 | 0 | 0 |

The 196 blocks starting at widths 7, 15, 18, 19, 33, 65, 290 and 533 have no column carrying in every stay. These finite checks test the implementation only.

## 2. Why fixed periodic modular data lose the decisive information

This is a mathematical construction with executable checks in [periodic_collision.py](periodic_collision.py). It is separate from the Lean results.

Use the digit polynomial Dᵤ(X) = Σ dᵢ Xⁱ and the carry polynomial Cᵤ(X) = Σ c_{i+1} Xⁱ. The column identity is

    D_{T(u)} = Dᵤ + X^{W−1}Dᵤ(1/X) + (X−10) Cᵤ.

For fixed q ≥ 1 and m ≥ 2, reduce modulo (m, X^q−1), meaning that positions in each residue class modulo q are summed modulo m. Write v → x → y → r → z. The profile includes Dᵥ, Cᵥ, Cₓ and Cᵧ in this ring.

**Construction.** For either parity and every sufficiently large W, **every** vector of 4q residues occurs for a positive W-digit v following S,G,S,S,G with r carry-free and z a palindrome. Here the fifth step starts at z. In particular x and z are consecutive checkpoints with k = 2.

Begin with exterior sums (5,14) split as (2,3) and (7,7) from low to high. Use zeros elsewhere. Successive exterior rows, omitting trailing zeros toward the center, are (5,14), (11,8,1), (2,10,9,1), (5,0,9,3), (10,0,18,6). Insert the following blocks of mirror sums in the interior. Split u into min(9,u) on the low side and the remainder on the high side.

In a carry vector of length L, Lᵢ denotes a unit at j+i and Hᵢ a unit at L−1−j−i, where j is the block start. Put Pᵢ = Lᵢ+Hᵢ. The length in the third column of carries is W+1. A dash means zero.

| Input block | Cᵥ | Cₓ | Cᵧ |
|---|---|---|---|
| 1 | – | – | – |
| 10 | P₀ | – | – |
| 5 | – | P₀ | – |
| 15,9,5 | P₀+L₁ | P₀+P₁+P₂ | – |
| 9,11 | P₁+H₀ | – | P₀+P₁ |
| 1,13,17,6 | P₁+P₂ | P₂+P₃ | P₁+P₂+P₃ |
| 9,10 | P₁+H₀ | – | P₀+L₁ |
| 4,15 | P₁ | P₁+H₀ | P₀ |

The table follows by applying divmod(pᵢ+cᵢ,10) at each column. For a check on independence, the isolated mirror sums in x are supported within offsets −1 through 3, and those in y and r within −1 through 4. The maxima in r down the table are 4,2,2,4,7,9,9,4. All carry supports lie inside the displayed neighborhoods. Starting at j ≥ 12, spacing starts by at least 9 and requiring j+12 ≤ ⌊W/2⌋ leaves zero guards and separates the two reflected halves. A zero sum absorbs either incoming carry. With the G shift already included in the table, the disjoint local column computations therefore combine into one genuine computation. The checker tests all 64 closest pairs with both center parities.

Subtract the fixed exterior from the target. Use additions and subtractions of translated blocks modulo m.

1. Set Cₓ first. The last block minus a 5 one place later isolates H₀ in Cₓ. Its position runs through every residue.
2. Set Cᵧ while keeping Cₓ fixed. In Cᵧ the triple P₁+P₂+P₃ minus a translated double P₁+P₂ gives P₃. Cancel its Cₓ terms by translated 5 blocks. Thus every symmetric pair is available. Subtract the appropriate pair from the (9,10) block to obtain L₁.
3. Set Cᵥ. The (15,9,5) block minus a 10 at the same residue and three translated 5 blocks isolates L₁ without disturbing the other carries.
4. Set Dᵥ last. A 1 contributes one low digit and no carries.

Reduce each block multiplicity per residue to 0,…,m−1. With s ≥ 9 coprime to q, the slots 12,12+s,… visit every residue once in each q slots. At most 8(m−1) rounds suffice. The bound ⌊W/2⌋ ≥ 24+8(m−1)qs works for both parities.

**Consequence for induction.** The orbit has arbitrarily late S followed by G, since both runs have bounded length by the project's width estimates. At any sufficiently late such x choose the preceding v. A constructed path matches the exact time label, width, incoming S, current G and entire profile. By the polynomial identity it also matches the reductions of Dₓ and Dᵧ. Yet its block fails. Hence a predicate depending only on these data cannot both contain the orbit and certify every accepted block. The conclusion also applies to any fixed finite collection of evaluations in finite rings where X maps to a unit, by taking a common period and modulus. It does **not** cover nonunit evaluations in general, periods or moduli growing with width, ordered words, or a proof that enforces actual ancestry. The construction does not prescribe the real orbit's next block length in general.

### Concrete comparison with 196

At t = 3513, take q = 2 and m = 9. The common profile is ((0,2),(1,4),(4,1),(0,6)). Three exchanges of a 9 with a reflected 0 also match the residue modulo 11 without changing the sums. The substitute starts at the comparison time only. It has no demonstrated path from 196.

| Time label | Common width | Common mod 99 | Common outer sum | Max on 196 | Max on substitute |
|---|---:|---:|---:|---:|---:|
| 3513 | 1474 | 11 | 5 | 18 | 17 |
| 3514 | 1474 | 22 | 11 | 18 | 15 |
| 3515 | 1475 | 44 | 2 | 18 | 13 |
| 3516 | 1475 | 88 | 5 | 18 | 9 |
| 3517 | 1475 | 77 | 10 | 18 | 18 |

Both grow again to 1476 digits. Here even k = 2 agrees. Only the substitute is a palindrome at 3517. The test rejects it because z = rev(z). The 108 randomized synthesis checks are regression tests for the construction.

### The exact two-step obstruction

The substitution above is impossible after two or more steps, even allowing **all** alternative digit splits. A checkpoint whose sums begin (11,8,1) must have been produced by S since the outer sum after G is at most 10. Its previous sums must begin (5,14,0). Indeed the first output sum is twice the old outer sum plus a high-side incoming carry, forcing 5 and carry 1. With that high-side carry going out, the second output sum satisfies 8 = 2p₁ + b − 10. Thus p₁ = 14 and b = 0. The third output sum then satisfies 1 = 2p₂ + 1 + c, so p₂ = 0.

But (5,14,0) itself has no parent. For S the same reasoning forces the first two parent sums to be 2 and 12, with high-side incoming bits 1 and 0. The next low digit has incoming carry 1. Making it zero requires the third sum to be 9, and making the opposite digit zero then requires high-side carry out 1, contradicting 0. For G the new leading 1 forces the old outer sum to be 14. Its high digit is 4 or 5. The second output sum 14 therefore requires high digit 5 and opposite digit 9. The latter forces the second parent sum to be 8, too small to supply the carry needed for 5. The argument uses three available paired positions, as holds throughout the construction.

### A second substitution survives two predecessors

The function `two_predecessors` constructs an alternative at t = 3512 with 1,474 digits, residue 55 modulo 99 and exterior sums (2,17,0,0). It matches the same four-vector profile at 3513 and all common columns of the table above. Its successive maximum sums from 3512 through 3517 are 17,16,18,11,9,18. Once again the substitute alone hits at 3517. There are now **two genuine steps** leading into its checkpoint.

To obtain this example, insert the blocks (1), (9,10), (4,15), (2,8), (12), (2,12) with multiplicities 5,8,3,6,2,7 at successive multiples of 12 starting at 12. Split the digits as in the code to match the starting residue. Direct integer iteration verifies all six observations. This example concerns q = 2 and m = 9.

Its checkpoint still has backward depth exactly two. The four-sum prefixes are forced in reverse order from right to left in

    (2,17,0,0)  →  (5,14,1,0)  →  (11,8,3,0).

Each arrow is S. To verify exhaustively, enumerate each of 18 · 19³ possible input prefixes with positive outer sum. Run the low side with carry 0 and the high side backward through the prefix with either possible incoming bit at the cut. Among outputs in the displayed set, these are the only two edges. The leftmost prefix has no parent. The calculation in `check_ancestry` overestimates possible continuations, so this excludes every alternative split and every center. The three-sum calculation for the original substitute is included too.

These two depths give no uniform bound. The question is whether the conditions for a missing bit can be transferred backward through an arbitrary number of compatible ordered prefixes while retaining a contradiction with the anchor.

## 3. A sharp universal gap in palindrome widths

**Theorem.** For every positive decimal seed, among any seven consecutive digit widths at least one has no palindrome at positive time. Six consecutive widths can all have hits. This concerns widths, not seven consecutive iterations.

It suffices to find a width without F. An ordinary hit comes from F at the same width. A special overflow hit is itself F at the new width. The proof therefore covers both mechanisms.

Suppose seven successive widths each have F. Choose one such time at each width. They are strictly ordered because widths never decrease. From any chosen F the next step is S and the new mirror row is exactly twice the old one. Between chosen times at neighboring widths there is exactly one G. The existing slow bound gives elapsed time at most 4 + 3 = 7 because the final outer sum is below 10. Thus after doubling there are at most six more steps to search.

**Necessary prefix test.** Read a prefix of the mirror row from the outside inward. On the low side the incoming carry is initially zero. On the high side allow either carry at the inner boundary and propagate outward. When G occurs insert the new leading 1 before pairing the high digits with the low digits. Keep the same prefix length. This permits spurious choices but always includes the true successor, even if the inspected regions overlap. Require the selected prefix to be below 10 in every position at the next chosen time and repeat for six width changes. No consistency between separate prefix lengths is needed for rejection.

Start with the empty prefix and extend each survivor by one sum in 0,…,9, requiring the first sum to be positive. Retain an extension only when it passes all six jumps. Any actual seven-width witness supplies a survivor at **each** length through the initial width.

| Prefix length | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Survivors | 9 | 23 | 6 | 12 | 7 | 2 | 0 |

At length six the only survivors are (3,2,5,0,2,5) and (5,2,8,4,1,9). No seventh digit works. The [Python checker](width_gap.py) allows up to three stays before G after doubling and up to three after G, using the four-stay bound and the final outer sum. The [Lean calculation](../formal/Continuum/GapCheck.lean) uses a total budget of six after doubling, guessing high-side carries from outside inward. The [soundness proof](../formal/Continuum/WidthGap.lean) embeds real paths in the latter search.

For initial widths 1 through 6, the Python checker also exhausts the 1,498 possible F rows with a positive first sum and an even center for odd lengths. One realization suffices because T is determined by the mirror sums. It explicitly checks that the orbit leaves the seven-width interval before finishing each case. This small-width extension is separate from the Lean statement, which starts at width 7.

**Sharpness.** Starting at 213231311 gives the following positive-time palindromes.

| Step | Width | Value |
|---:|---:|---:|
| 1 | 9 | 326363623 |
| 5 | 10 | 6590000956 |
| 8 | 11 | 69091019096 |
| 11 | 12 | 750035530057 |
| 13 | 13 | 5610672760165 |
| 15 | 14 | 14523899832541 |

In any interval of N widths at least ⌊N/7⌋ lack positive-time hits. In particular 196 misses infinitely many widths. The theorem is compatible with a single first hit, or even infinitely many separated hits. A stronger density estimate alone cannot settle persistence.

## Reproduction and formal scope

From the project root run

```powershell
python -B -m research.width_return
python -B -m research.periodic_collision
python -B -m research.width_gap
python -B -m unittest discover -s tests -q
Set-Location formal
lake build
lake env lean CheckWidthGap.lean
```

LYC-058 through LYC-061 are proved for the hypotheses in their statements. LYC-062 needs an invariant. For LYC-063 the Lean proof explicitly assumes `roots 7 = []`. Its finite calculation is checked by execution separately from the kernel proof of the implication. A full kernel reduction of the search was stopped for cost. The periodic construction and the two-step obstruction above are direct mathematical arguments with executable checks, outside the Lean proof.
