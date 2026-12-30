# Five investigations on reverse and add

[Follow-up on joint invariant subspaces, products of commutators and the four-level candidate](SINGULAR_FLAGS.md)

[Previous results](THREE_TRACKS.md) · [Regression tests](../tests/test_five_investigations.py)

I found a finite contradiction for every fixed linear threshold on the complete order-two counts through 196. The proof uses two opposite exchanges of the same events. I did not find a path that excludes every nonlinear predicate on these counts, or an invariant proving that 196 avoids palindromes.

For a positive integer \(n\), write \(T_b(n)=n+\operatorname{rev}_b(n)\), let \(p(n)\) be the row of opposite digit sums and put \(F_b(p(n))=p(T_b(n))\). A row is free when every sum is below \(b\). I use \(\tau\) for the first free input time, starting at zero, and \(S_h=\{\tau\ge h\}\). In decimal the [settlement criterion](../formal/Continuum/Settlement.lean) relates avoidance of all free rows to avoidance of positive-time palindromes. All calculations below use the actual carries of the addition. In the ordered counts \(\pi_k\) I retain the first flag, growth bit, two carry bits at the cut, pending digit, sum or end token and inner high carry.

## 1. The quotient starting at 196

At time 30 the actual orbit requires the adjacent order \(XY\) over \(YX\), with \(X,Y\) the zero-carry loops of sums 1 and 3. The exchanged row first becomes free ten steps later. Substitutions at times 40, 83 and 86 preserve every single and ordered pair count and therefore force acceptance of a second row at time 95. There the same events occur in order \(YX\), and exchanging them produces a row first free eighteen steps later. The [short proof](ORDER_TWO_THRESHOLD.md) and [integer replay](order_two_threshold.py) give
\[
             c_{XY}-c_{YX}>0,\qquad c_{XY}-c_{YX}<0.
\]
In particular no score
\[
             B_t(\pi_1)+\sum_{e,f}c_{ef}N_{ef}
\]
can define an inductive positive set through 196 on \(S_{10}\), even for an arbitrary function \(B_t\). Here \(N_{ef}\) counts ordered pairs. This also excludes a score whose preference along this direction is globally monotone. A successful nonlinear rule would have to reverse that preference between the two contexts.

For arbitrary functions of \(\pi_2\), the exact question is whether a marked vertex is reachable when each step can first change representatives. The [exhaustive enumeration](ORDER_TWO.md) excludes such a path through **169 additions inclusive**. It includes every representative at the branching times, even after earlier substitutions. A separate directed search to 222 found no hit. The directed part gives no stronger exclusion. The [independent backward enumeration](quotient_crosscheck.py) agrees on the [recorded layers](order_two_layers.csv) from 0 through 122.

## 2. Finite monoids

At time 13 the folded pairs are \(2,2,6,14\) and the central sum is 16. Between the initial two pairs I can insert any nonempty concatenation of the blocks \((2),(1,2),(1,1,2)\). Every resulting input has \(\tau=6\). The [carry calculation](MONOID_INSERTIONS.md) gives a joint condition on the three transition products. No positive word in these products may return the reader to its state after the initial pair. A separate finite group factor can always be neutralized by repetition.

This excludes completely regular monoids and families of clipped counters with arbitrarily long transients. In a linear nonvanishing representation all three products must act as zero on the same one-dimensional quotient of a specified invariant subspace. General finite monoids remain open. The [verifier](monoid_insertions.py) includes a search for a shortest return in any proposed transition table.

## 3. The least order required to decide three inputs

Let \(r(n)\) be the least subsequence order distinguishing every binary word of length \(n\). At decimal width \(L\ge6\) the [exact order](SHORT_SIGNATURES.md) deciding \(S_3\) is
\[
                         r(\lfloor L/2\rfloor-2).
\]
For example, \(375665555562\) and \(376556555562\) have identical complete order-two counts. After two additions the first gives \(1172442244281\), a free input. The second gives \(1174224422481\), with a mirror sum of 11. No shorter decimal width permits this disagreement at order two.

The first even widths for orders one through six are **8, 12, 18, 28, 36, 64**. Each odd threshold is one digit larger. The minimal binary lengths use [Dudík and Schulman](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=10) and [Chrisnata et al., Theorem 9](https://yaakobi.net.technion.ac.il/files/2022/08/60_k_Decks_Disc_Math21.pdf#page=7). The [checker](short_signatures.py) verifies explicit pairs and the polynomial templates used for larger orders. The separate construction prescribing the first difference at \(k+1\) gives a sufficient width with logarithm \(O((\log k)^2)\).

## 4. What changes with the base

At **every base \(b\ge2\)** and every finite order \(k\), [two legal inputs of the same width](RADIX_NONCLOSURE.md) can agree through exactly order \(k\) and disagree on \(S_3\) and on the next event histogram. The construction can require that their first three additions stay, grow and stay respectively. Hence the current signature cannot update even the next histogram on all legal rows. This is compatible with the existence of a restricted invariant through a particular seed.

The [sharper result](RADIX_THRESHOLDS.md) gives the exact decimal formula for every base \(b\ge4\). In bases two and three the lower and upper bounds evaluate \(r\) at lengths \(L/3+O(1)\) and \(L/2+O(1)\) respectively. In every base the [binary lower bound](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=3) implies a required order at least
\[
       \exp\big((\sqrt{2\log 3/3}-o(1))\sqrt{\log L}\big).
\]
The exact decision thresholds in bases two and three remain open. The linked proofs distinguish the decision problem from reconstruction of nonfree rows, for which the thresholds are determined in all bases.

## 5. Ordered matrices

For a real signed score on raw pair sums, [crossing orbit prefixes and suffixes](ORDERED_MATRICES.md) forces every one of the nineteen letter matrices to have rank at least two. Three compatible cuts of complete carry paths also exclude all scalar affine updates on adjacent full events, allowing either sign of the slope.

I tested a family of singular matrices with a three-dimensional nilpotent part and a cyclic part. I allowed an arbitrary linear combination of all the entries of their ordered products in dimensions 4 through 7 simultaneously. At time 40 the resulting vector in 126 coordinates is a strict convex combination of the vectors of [127 terminating controls](matrix_controls_4567.txt), each at the same width and with the same outer sum and end. The [exact elimination](matrix_cone.py) gives strictly positive rational coefficients and a nonsingular augmented matrix, which also excludes an open neighborhood of the tested matrix tables. The controls all belong to \(S_3\).

For acceptance by nonvanishing, [triangular minors](MATRIX_MINOR.md) force spatial dimensions of at least **30** for forward invariance and **42** for equality under killed pullback, including nonzero-eigenvalue eigenfunctions. The corresponding bounds on complete events are 9 and 17. These are necessary conditions on those representations. A dimension bound on the temporal transfer matrix does not follow.

## Verification

The arguments for all widths are mathematical proofs in the linked notes. The finite certificates have executable integer checks. I have not formalized the new results in Lean. Running the following commands from the repository root checks the short examples, tests the stored arithmetic data and reconstructs the convex certificate without a numerical solver. Use Python with assertions enabled.

~~~text
python -B -m unittest discover -s tests -p "test_five_investigations.py"
python -B -m research.quotient_crosscheck
python -B -m research.quotient_certificate
python -B -m research.order_two_threshold
python -B -m research.monoid_insertions
python -B -m research.short_signatures
python -B -m research.radix_nonclosure
python -B -m research.radix_thresholds
python -B -m research.ordered_matrices
python -B -m research.matrix_minor
python -B -m research.matrix_cone
~~~

The [Rust instructions](ORDER_TWO.md#reproduction) reproduce the larger quotient run. The [optional support search](ORDERED_MATRICES.md) uses a numerical solver only to select the columns that are subsequently verified by integer arithmetic.
