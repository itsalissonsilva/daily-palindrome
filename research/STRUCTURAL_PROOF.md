# A structural proof strategy for 196

16 December 2026 · [Strategy review](STRATEGY_REVIEW_196.md) · [Checker](structural_separator.py) · [Two counterexamples](spectral_twins.py)

**Open.** Fix the proof objective. Find a family of complete ordered mirror-sum rows that contains the row at step 2,115 of 196, excludes every carry-free row and is closed under one reverse-and-add step. The [finite base](../formal/Continuum/FirstDepth.lean) and [palindrome criterion](../formal/Continuum/Criterion.lean) then settle 196. In particular an exceptional overflow hit is itself carry-free.

Checking every step is equivalent for existence of a certificate to checking successive widths and all their intermediate rows. From a safe closed family of pre-growth checkpoints, include their intermediate rows up to the next growth. Conversely restrict a one-step family to checkpoints. This uses the fact that the complete ordered sums determine the next integer, including the center.

## Decide all acceptance rules for a fixed classification

Give each legal folded word a color by the final state of a deterministic finite automaton. Use an even end marker or an explicit doubled odd center. Color names are arbitrary. The question is whether **some union of colors** proves all three obligations.

1. Mark a color forbidden if it has even one legal carry-free representative.
2. Draw an arrow a → b if some legal input of color a has a successor of color b.
3. Start at the anchor color and follow every arrow.

**Decision theorem.** A closed safe union containing the anchor exists exactly when the reached colors avoid the forbidden ones. Necessity follows by induction on path length. For sufficiency take all reached colors. They are closed by construction and safe by the definition of forbidden. This is the least closed union containing the anchor.

The checker computes the arrows and forbidden marks by exhaustively traversing the product of the [existing decimal transducer](agent_results/2026-12-15_1752_one-carry/experiments/folded_automata.py), two copies of the classifier and a recognizer for the target. The input and output are read together, with all final emissions at the center. Visiting a product state once suffices because continuations depend only on that state. There is no digit-width cutoff.

On failure the checker returns a shortest color path with arithmetic representatives. Consecutive arrows may use different representatives of the same color. This is a proof against the classification, **never by itself a path from 196 to a palindrome**. On success the checker returns a recognizer and checks it again using the one-step containment routine. This is Python verification, not a Lean formalization.

### Calibration

For the auxiliary problem of avoiding residue zero modulo nine, the residue and width-parity classification passes from 196. For the actual problem take the joint classification by current and next carry-free status, residue modulo nine and width parity. All Boolean combinations fail. The anchored color includes 5960. Its successor 6655 shares a color with 94. The latter goes to 143, which is carry-free. The first color is forced by membership, the second by closure, the third by the same argument. Absolute width is absent in this example.

## Two controls at the actual anchor width

Let p be the full row of mirror sums and S and Q the sums of p and p² respectively. A constructed 882-digit input matches the real orbit at **two successive observations**.

| Offset | Width | Residue mod 99 | Outer sum | S | Q | Q − 9S |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 882 | 11 | 12 | 7960 | 96028 | 24388 |
| 1 | 883 | 22 | 3 | 7802 | 82138 | 11920 |

At offset 2 both have width 883, residue 44 and outer sum 6. The largest mirror sums are 18 on 196 and 9 on the substitute. At offset 3 only the substitute is a palindrome. Both have the same growth pattern G,S,S,G. The script records the exact half word built from constant runs and replays both paths with integer addition. This rules out certifying the block from these shared features alone. It does not refute spectral persistence on 196 or identify all Fourier coefficients.

**What ordering gives us.** Every legal input of width at least eight whose first four sums are (12,11,9,r), with 0 ≤ r ≤ 8, has a safe return to the next checkpoint. On growth the first four sums become (3,5,1,10+r). The 9 receives a carry from the low side and none from the high side because r is below 9. On the next stay the first two sums are (6,10). On the second stay the outer sum becomes 13. Both stay inputs contain a carry and the final row is a checkpoint. This proves one return for a whole class, including the true anchor with r = 2.

**Why that class cannot be accepted wholesale.** A second 882-digit substitute matches the first four ordered sums, width and residue modulo 99 at offsets 0 through 3. Its half word begins (12,11,9,2,8), followed by eight zeros, a 5 and zeros to the center. It becomes carry-free at offset 4 and palindromic at offset 5. The comparison inputs are genuine integers. Neither is claimed to be an iterate of 196. The two comparisons are separate and do not rule out a joint classification.

## Decision for the next proof attempt

Keep the same target and checker. Start with the ordered class above. Its first block is settled. The obligation is to split that class using a property of the remaining word that survives the return to outer sum 13. Require inclusion of the actual successor and exclusion of the second substitute. A refinement must eliminate a whole class of spurious paths. Memorizing a single exception or accepting a longer finite stretch does not establish closure. If a color path changes representatives, look for a distinction between the incoming and outgoing sets of words at that color. There is no guarantee that a finite regular invariant exists.

Run from the project root

```powershell
python -B -m research.structural_separator
python -B -m research.spectral_twins
python -B -m unittest discover -s tests -p test_structural_separator.py -v
```
