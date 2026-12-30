# Regular invariants, ordered signatures and exponential rank growth

[Follow-up on the order-two quotient, finite monoids, sharp widths and ordered matrices](FIVE_INVESTIGATIONS.md)

[Earlier tensor results](TENSOR_REPRESENTATIONS.md) · [Regular synthesis](REGULAR_SYNTHESIS.md) · [Ordered algebra](SIGNATURE_ALGEBRA.md) · [Equal signatures](SIGNATURE_COLLISIONS.md) · [Exponential growth](TEMPORAL_GROWTH.md) · [Affine systems](TEMPORAL_AFFINE.md)

The fate of 196 remains open. I obtained an exponential lower bound for both decimal endpoint ranks and a separate obstruction to every fixed-degree polynomial vanishing witness built from ordered events. These statements concern different representations. In particular a regular language of survivors could still have a single indicator invariant under temporal pullback even though the full endpoint relation requires exponentially many spatial dimensions.

I use \(T(n)=n+\operatorname{rev}_{10}n\), \(p_i=d_i+d_{w-1-i}\) for the mirror sums, and \(F(p(n))=p(Tn)\). A free input has every sum below 10, including the doubled center. Write \(S_j\) for the rows whose first \(j\) inputs are nonfree and \(\tau\) for the first free time. By the [decimal criterion](../formal/Continuum/Settlement.lean), avoiding all free inputs is equivalent to avoiding positive-time palindromes.

## A. Synthesis and model checking

For a deterministic reader with \(K\) states I keep the state reached after the ordinary pair sums and one of eleven end symbols. These \(11K\) possibilities determine the terminal acceptance table. An arrow between two such pairs records that some legal input in the first has its image in the second. Mark any pair containing a free input.

For fixed transitions an admissible terminal table exists exactly when the pair containing 196 cannot reach a mark. The [model checker](regular_cegis.py) solves this question over all widths, using a product of two copies of the reader and one folded addition transducer. In the negative case it returns a sequence of forced substitutions and actual additions. A new reader must distinguish at least one of the substitutions, giving a logical constraint for the next synthesis round.

Allowing the same proposed state identification to be used more than once gives **37 pairwise incompatible prefixes**. The [verifier](state_conflicts.py) reconstructs all 666 contradictions. No deterministic reader in this encoding with 36 or fewer internal states can establish survival at 196. In a separate synthesis run I rejected 100 different 37-state transition tables, each regardless of its final decisions. The [search limits](REGULAR_SYNTHESIS.md#search-and-limits) leave larger readers and the case of 37 states open.

## B. What ordered signatures can distinguish

Let \(w(p)\) be the full carry event word. Write \(\pi_k(w)\) for its ordered subsequence counts through length \(k\), and form \(\Sigma_k(w)=\prod_i(1+w_i)\) in the free algebra truncated above degree \(k\). The product gives exactly these counts. The third mixed difference at time four and the exchange of the two loops at time nineteen impose tests on the order of multiplication. I constructed [two cubic scores](SIGNATURE_ALGEBRA.md) passing these tests. Both accept 89, which has its first free input after 23 additions.

### A single loop rules out all finite polynomial vanishing tests

At time 14 the orbit reaches 227574622 with ordinary sums \(4,4,13,9\) and central sum 14. Insert \(n\) copies of 5 after the first pair, reflecting them on the other half. Their common event \(L\) is a loop. The new word is \(w_n=UL^nW\) with original word \(w_0=UW\). A [closed carry path through fourteen additions](SIGNATURE_ALGEBRA.md#three-insertions-into-the-actual-orbit) proves
\[
                         \tau(w_n)=14\qquad(n\ge9).
\]
On this family the truncated product is
\[
              \Sigma_k(U)\left(\sum_{i=0}^k {n\choose i}L^i\right)\Sigma_k(W).
\]
Any polynomial in finitely many ordered counts which vanishes on every terminating member must vanish at \(n=0\). The conclusion applies coordinatewise, even on \(S_{14}\). Thus increasing the degree can never suffice for this form of nonvanishing certificate. The argument leaves signed thresholds open because their values on the entire tail can be negative.

For a matrix product vanishing on the same tail, the matrix of the 5 loop must have a nilpotent subspace contributing to the value at 227574622. An invertible matrix would propagate the tail of zeros backwards by its characteristic recurrence. A deterministic reader likewise cannot return to the state after the first 4 by reading any positive number of fives.

### The proposed equal-signature conjecture

For any fixed \(k\) and modulus \(m\ge2\), take \(n\ge9\) divisible by \(m\operatorname{lcm}(1,\ldots,k)\). The positive-degree binomial coefficients in the display vanish modulo \(m\). Thus an eventually free substitute for an actual iterate exists at **every finite order modulo any prescribed integer**. Exact integer equality still requires a different argument since the degree-one counts determine length.

With freely chosen legal inputs I obtain [equal integer signatures through any prescribed \(k\)](SIGNATURE_COLLISIONS.md#a-strict-hierarchy-on-legal-rows) with one first free time equal to two and the other greater than two. Two loop words \(U,V\) are replaced recursively by \(UV,VU\). Their difference in the free algebra increases its least nonzero degree by one at each replacement, while the arithmetic after two additions still detects their first letter.

For the actual orbit the order-one collision is known. I reconstructed every order-two alternative at times 0 through 159. Only ten different event words occur, distributed over six orbit times. All differ at degree three and none reaches a free input in the first fifty input tests. This excludes a distinct order-three substitute at those times, leaving the integer conjecture open already at order two.

## C. Exponential spatial rank in time

The full graph of \(F^t\) and the graph killed at free inputs use the [same paired endpoint encoding](TEMPORAL_RANK.md#encoding-the-endpoints). Write \(r_t\) for the spatial Hankel rank. I found two words
\[
                 U=(14,11,3,8,5,16,0,9),\qquad V=(9)
\]
whose arbitrary concatenations translate one position toward the center after a growth and a stay. Repeated copies of \(U\) on either side keep the finite boundaries from affecting the segment for a prescribed time. An exterior enforces the alternating schedule and keeps every input nonfree.

At time \(t\) let \(n=\lfloor t/2\rfloor\). Place any length-\(n\) concatenation immediately before a cut. Its image appears across the cut, and the input suffix is identical for all choices. Crossing different output continuations contradicts determinism. This gives an identity minor in both graphs of size \(f_n\), where \(f_0=1\), \(f_j=0\) for \(j<0\), and \(f_j=f_{j-1}+f_{j-8}\) for \(j>0\). Thus if \(\rho>1\) solves \(\rho^8=\rho^7+1\), the [exponent bounds](TEMPORAL_GROWTH.md) are
\[
 \begin{aligned}
  0.10434\ldots=\tfrac12\log\rho&\le h_{\rm full}\le\log13,\\
  \tfrac12\log\rho&\le h_{\rm killed}\le\log15 .
 \end{aligned}
\]
Whether the two decimal rates coincide is open. They coincide if the maximum number of free inputs over all starting integers in a segment of \(t\) additions is \(o(t)\). This uniform condition is stronger than a statement about the density along each fixed trajectory.

I also obtain a [base-16 translation](TEMPORAL_GROWTH.md#a-second-base) with word lengths 1 and 11. For [residue-dependent affine systems](TEMPORAL_AFFINE.md) I pair digits from the units end and reserve leading digits as terminal markers. At each cut the independent continuation functions come from affine lines with different slopes or offsets. The rate \(\exp h\) is 3 for the shortcut Collatz map and 2 for the ordinary clock counting multiplication and division separately. For the shortcut encoding the ranks with and without killing at 1 agree exactly for \(t\ge4\). These are endpoint results and make no convergence claim.

## Consequences for the next search

There are now two separate constraints on a recognizable eigenfunction through 196. At time 19 its loop matrices for 4 and 6 must give a nonzero commutator in the specified context. At time 14 the 5 loop must lose information in the specified context. Pure unipotent signatures meet the first requirement in suitable dimensions but fail the second. A search for signed real thresholds or for a regular language with genuinely noninvertible transitions remains possible.

The same reachability construction as in Track A can also be made on the classes of \(\pi_k\). A path to a free class may use several substitutions. Such a path would exclude every invariant depending only on that signature, even if no single replacement of an actual iterate is known to terminate. This gives a separate proof objective from the stronger collision conjecture.

## Reproduction

Run from the project root with Python assertions enabled. All the following checks use the standard library.

~~~text
python -B -m research.state_conflicts
python -B -m research.regular_cegis
python -B -m research.signature_algebra
python -B -m research.signature_collisions
python -B -m research.temporal_growth
python -B -m research.temporal_affine
python -B -m unittest discover -s tests -p test_three_tracks.py -v
~~~

The [independent tests](../tests/test_three_tracks.py) include direct integer addition for the moving words in bases 10 and 16 at even and odd times, complete reconstruction on a small family, modular equality for actual insertions, and checks of the synthesis logic. The all-time and all-degree statements use the mathematical proofs linked above. This installment has no new Lean formalization.
