# Two limitations of exterior induction

[LYC-031–035 report](LYC_031_035.md) · 15 December 2026

These are constructed decimal orbits that start away from the 196 anchor. The first family defeats a two-step transfer based on histograms even at arbitrarily large widths. The second shows that positivity over the entire required history, age and modular phase still allow all eligible starts to fail at once. Neither supplies a counterexample on the orbit of 196.

Use units-first indices. Let pᵢ be the sum of digits i and W−1−i. Each addition emits low and reflected high digits lᵢ and hᵢ from these two columns. The new outer sum at i is lᵢ+hᵢ without growth. With growth it is lᵢ+hᵢ₋₁, taking h₋₁ = 1. Write c(q) = (q−4)(q−5), G = Σ pᵢ(pᵢ−9) on the full row, and C for the one-sided credit at 38%.

In both constructions assign the seed time j = 2W+32. To match xⱼ modulo 99 choose the unique residue congruent to 196·2ʲ modulo 9 and 0 modulo 11. Vary the two units-side digits at 1 and 2. Their combined change from zero is 10x₁+x₂ modulo 99 and ranges over all residues. The programs encode the equivalent equation x₁+10x₂ = 10·change modulo 99. At subsequent times the residue modulo 9 doubles. Divisibility by 11 persists since reversing the fixed-width digits multiplies their residue by a sign. The width V after s steps satisfies 2(V−W) ≤ s+3 by [EnergySearch.span](../formal/Continuum/EnergyAge.lean). Thus 2V+29 ≤ j+s, and j+s ≤ 4V−199 follows from V ≥ W and the stated ranges.

## A · The order can flip the sign of energy

[Reproduction](transfer_control.py) uses W = 400m for every integer m ≥ 5. Set the units digit to 5, the leading digit to 1, the high partners of digits 1,2 to zero and both digits of pair 3 to 7. Divide the remaining low indices at 4, 152m, 180m and 200m. Each band has length 4r. A denotes digit pair (7,7), B denotes (8,9). Compare the following two words in each band.

    Grouped       A^r B^(2r) A^r
    Alternating   (AB)^r (BA)^r

Each has exactly r occurrences of B at either parity, so both phase corrections are identical. Both words begin and end in A.

The first addition has no growth because p₀ = 6. The next outer sum is 12 or 13, forcing growth on the second addition. At each band position the first addition carries out on both sides. It also carries in from both sides because pair 3 forces the low carry and the uniform carry region extends across the center. Hence A and B emit pairs (5,5) and (8,8), with new sums 10 and 16. On the next addition the entire region again carries out. The two carry sequences agree everywhere, including the fixed end columns. Except possibly at the first low position of the first band, the second emitted digits are 1 from A and 7 from B. That position is fixed in both words.

The first two rows have the same pair histograms in every band. The high-side shift on the last addition replaces a fixed boundary digit at each cutoff, so the final low and high digit histograms also agree separately. In particular the mass M in the transfer equation agrees. The cutoffs for 38% and 45% do not change on passing from W to W+1. The first two rows satisfy C > 10W and G > 0, since even the smaller second-row interior sum 10 gives credit 30 per column.

For the grouped word each interior output is normally 2 or 14, according to the current letter. The average credit is 48 and average gap contribution is 28. For the alternating word the normal output is 8, with credit 12 and gap contribution −8. To count errors on one side, discard indices 0 through 5 and at most three more positions per band (a band start and at most two internal departures from the rule). At most 15 exceptions per side and one center suffice. Each replacement changes credit or gap by at most 182. On the normal model assign the first four positions the same average as the rest. With k = 152m, even 15·182 errors leave 48k > 10(W+1) for the grouped word and 12k < 10(W+1) for the alternating word, with the error taken in the adverse direction in each case. Likewise 31·182 errors leave the full gaps of opposite signs.

At W = 2000 the terminal values of C−10(W+1) are 16364 and −10708. The full gaps are 55486 and −15362. The difference in V, the sum of squared paired digit differences, accounts for the entire difference in C.

## B · Simultaneous failure over a complete required window

[Reproduction](joint_window.py) · [Lean arithmetic](../formal/Continuum/JointBounds.lean)

**Claim.** For every positive multiple W of 10000 there is a seed with the correct age and phase at j = 2W+32. Its full energy gap stays positive through d = floor((j+199)/88) additions. At t = j+d the entire first floor(0.45Wₜ) mirror sums carry less than 10Wₜ credit. Consequently C fails, every delay 1 through R(t) is unpaid, and one endpoint charges R(t) distinct starts.

Indeed R(t) = min(t−260, floor((t+199)/89)) = d and 1000d ≤ 23W. Set b = 435W/1000. Fill the central W−2b digits with nines. On the two exterior bands use a common digit from the cycle

    2 → 4 → 8 → 7 → 5 → 1 → 2.

Start d places before 2. Change the leading and units digits to 1 and 0, and correct the phase at digits 1 and 2. This completes the seed.

### The core pays for full energy

After i steps write g for the cumulative growth, V = W+g, n = i−g and J = b+g+floor(n/4). The mirror sum at J is at least the entry of (18,17,15,11) indexed by n modulo 4. All columns strictly inside that pair have sum 18.

Initially this holds by construction. The boundary q ≥ 11 forces a carry. Its high output is q−9 and its low output at least q−10. With growth the new boundary one place inward has sum 9+(q−9) = q. Without growth it has sum at least 2q−19, giving the next lower bound in the list. At the fourth such step move the boundary in by one, where the sum is 18. The forced carries preserve the interior at every step.

There are at least V−2(J+1) columns of credit 182. This count is at least 0.13W−i/2−g/2−2. Using i ≤ 0.023W and 2g ≤ i+3 yields 182(V−2(J+1)) > 20V for W ≥ 10000. Thus G stays strictly positive. The spare central region is large enough for all boundary updates.

### The exterior advances more slowly than one error per step

Maintain a protected interval [L,B) of pair sums exactly 2u, where u is the current cycle digit, starting at L = 3, B = b. Write v for the next cycle digit. Each interior sum 2u fixes its outgoing carry to floor(2u/10) and emits v when the incoming carry equals that bit. The right boundary B loses one position without growth and stays fixed with growth, so B = b−i+g. The interval always has ample length, even using L ≤ 3+i.

Keep a flag initially false. When true, the sum at L−1 differs from 2u by at most one. Call this flag usable when u is neither 4 nor 5. Then the adjacent sum also forces the correct low carry and its high output differs from v by at most one. The high incoming carry comes from inside the protected interval.

* Without growth and with a usable flag, keep L unchanged and clear the flag. Both digits at L emit v.
* Without growth and without a usable flag, increase L by one and set the flag. At the old L the high digit is v and the low digit differs by at most one. This uses that 2u is even and is never 9.
* With growth, increase L by one. Keep the flag exactly when it was usable. In that case the old L emits low digit v and pairs with the high output from the old L−1, giving the required error at most one.

Let s count the steps on which L stayed fixed and e count the phases u = 4 or 5 among the first i inputs. Then L = 3+i−s. A no-growth step which increases L sets the flag. Before another such step, the flag must have been cleared by a stay or an unusable phase, or the later step itself has an unusable phase. Charging disjoint gaps gives i−g−s ≤ s+e+1. These two phases occur exactly once every three inputs, so 3e ≤ i+2. It follows that

    L ≤ 4 + 2i/3 + g/2.

### Every eligible start is charged

At i = d the protected sum is 4 and has zero credit. Since B ≤ floor(0.45V), at most

    L + floor(0.45V) − B ≤ 4 + 0.015W + 5d/3 − 0.05g

positions of the 45% prefix may contribute. Even at 182 per position this is strictly less than 10V for the stated W,d. Every retained prefix lies inside that 45% prefix by the common-prefix projection, and every cap is at least 10V because width increases by at most one per step. Therefore the oldest witness and every shorter one fail. The full interval of d starts is charged without double counting.

| Seed width | d | Terminal width | Smallest full G | Terminal 45% credit | Unpaid delays |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10000 | 229 | 10097 | 29178 | 23558 | 229 |
| 20000 | 457 | 20187 | 56566 | 53074 | 457 |
| 40000 | 911 | 40378 | 114936 | 107436 | 911 |

This is a hand proof for arbitrary W in the family. Lean checks the final inequality for each of the flag count, central credit and exterior credit given the stated bounds. The program checks the digit invariants and all probe lengths on the listed examples. The construction places the credit in the interior. Any unbounded argument based on these exteriors needs extra information from the specific anchor, or an independent way to use the interior.
