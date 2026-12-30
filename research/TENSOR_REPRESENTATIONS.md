# Tensor Representations and Algebraic Obstructions in Reverse-and-Add Dynamics

[Linear dual](MASKED_TRANSFER.md) · [Event exchange](EVENT_HISTOGRAM.md) · [Exact ranks](TEMPORAL_RANK.md) · [Rank bounds](TEMPORAL_BOUNDS.md) · [Invariant spaces](TEMPORAL_ALGEBRA.md)

[Subsequent results on regular synthesis, signatures and exponential growth](THREE_TRACKS.md)

## Abstract

I study reverse and add in base ten by representing a row of mirror sums as a word and one addition as a finite linear relation between two words. A twelve-input identity excludes a signed additive survival certificate for 196, even after restricting its inequalities to inputs surviving the first three steps. A second obstruction uses two adjacent loops in the carry algebra. Interchanging them in the nineteenth iterate of 196 preserves the complete multiset of events and gives a row whose first free input occurs twelve additions later. This excludes a larger class of nonlinear observables and gives a necessary commutator condition for an ordered representation. I compute exact spatial Hankel ranks for the first three iterates of the endpoint relation and prove that the ranks grow exponentially. A single observable with finite-dimensional span under temporal pullback is subject to a different criterion involving a regular language of survivors. These results leave the fate of 196 unresolved.

## Two directions of composition

Write \(T(n)=n+\operatorname{rev}_{10}(n)\), \(p_i=d_i+d_{w-1-i}\) and \(F(p(n))=p(Tn)\). A row is free when every sum is below ten, including the doubled center. The [decimal criterion](../formal/Continuum/Settlement.lean) equates avoidance of positive-time palindromes with avoiding every free input, including the case of a palindrome produced with overflow. Put \(c(p)=[p\text{ is nonfree}]\), \(S_k=\{p:\prod_{i<k}c(F^ip)=1\}\), and
\[
                        \mathcal L f(p)=c(p)f(Fp).
\]
Spatial multiplication reads successive positions in a folded row. Temporal composition joins the output row of one addition to the input row of the next. A representation can be small in the first direction and require growing dimension in the second.

The [one-step calculation](SINGULAR_MODULES.md) leaves four stay states and a 22-dimensional growth space after the first pair. The common start gives rank 27 and subtracting the free paths gives rank 28. The observable in the [three-step calculation](SINGULAR_196.md) is
\[
             U_z(p)=\prod_{j=0}^2(1-z^{N(F^jp)}),\qquad 0<z<1,
\]
where \(N\) counts outgoing carries. It is positive exactly on \(S_3\). The proposed correction \(U_z\max(0,H)\) asks the signed event score \(H\) to eliminate the inputs that leave \(S_3\) after one addition.

## A. What the dual eliminates

The [composed graph](masked_flow.py) retains 1,114 event labels. Let \(\phi(n)\) count the complete events and abbreviate \(p(n)\in S_j\) by \(n\in S_j\). For \(n\in S_3\) put \(d(n)=\phi(n)-[n\in S_4]\phi(Tn)\). I find
\[
   \sum_{n\in I}d(n)=2\phi(196),
\quad
 I=\{196,887,1675,7436,4983,8877,16665,14940,16851,32712,54435,28772\}.
\]
The signed comparison and terminal conditions imply \(v\cdot d(n)\le0\) for every input in this sum, so \(v\cdot\phi(196)\le0\). The [full proof](MASKED_TRANSFER.md) reduces the identity to a permutation of twelve labels, and gives a stronger version for comparison at a nonpositive successor.

A [different permutation](EVENT_HISTOGRAM.md) settles the question of signs alone. The words for \(T^{19}(196)=16403234045\) and \(35232223253\) have a common prefix, then the events 4 and 6 in opposite orders, then the same end. The second input reaches a free row after twelve additions. Any universal positive set through 196 that propagates to the next time and excludes free rows must distinguish these two words. Therefore its test on \(S_{12}\) cannot be a function of their event counts alone, even allowing arbitrary dependence on time.

## B. Complexity of the endpoint relation

I use the input and final folded rows as labels. The intermediate rows are contracted. Each ordinary letter is a pair of sums, and the terminal records the input end, all surplus output pairs and the output end. The killed graph requires the first \(t\) input rows to be nonfree. The final row is still visible. With these conventions the [integer span calculation](temporal_rank.py) gives the following ranks over the rationals.

| \(t\) | Full | Killed |
| :--- | ---: | ---: |
| 1 | 27 | 28 |
| 2 | 475 | 514 |
| 3 | 6,999 | 7,844 |

The [two-step analysis](TEMPORAL_RANK.md#the-two-step-kernel) identifies every lost dimension, including a family of differences on consecutive growth layers which no continuation can detect. At arbitrary time an isolated nonzero sum in a long zero interval moves at least one position toward the center on each growth. Translating it across a cut gives identity minors of unbounded size. A weighted count of feasible growth schedules gives the upper bounds.

For either graph the [composition proof](TEMPORAL_BOUNDS.md) gives \(r_{t+u}\le r_t r_u\). Consequently the proposed exponent is a limit and
\[
 h_{\mathrm{tensor}}=\lim_{t\to\infty}\frac{\log r_t}{t}
                    =\inf_{t\ge1}\frac{\log r_t}{t},
\qquad
 \tfrac12\log\rho\le h_{\rm full}\le\log 13,\qquad
 \tfrac12\log\rho\le h_{\rm killed}\le\log 15.
\]
Here \(\rho>1\) solves \(\rho^8=\rho^7+1\). The [exponential lower bound](TEMPORAL_GROWTH.md) follows from two words that translate one position across the cut every two additions. Whether the two exponents differ remains open.

## C. Which certificate algebras remain possible

The following classes impose different conditions on the proof. For instance, a vanishing witness has to give zero on every eventually free input. A separating inequality can give a negative value there.

| Class | Result and scope |
| :--- | :--- |
| 1. Carry-counting observables | The [grid argument](SINGULAR_GRID.md) excludes propagating nonempty sets determined by the ordered carry classes, even with time, width and the exact center. |
| 2. Single-event additive scores | The [unmasked identity](SINGULAR_196.md) excludes a signed multiplier-one comparison. The event exchange also excludes propagation of positivity alone. |
| 3. Pairwise additive vanishing witnesses | The [three-record difference](SINGULAR_196.md#2-the-interaction-required-at-the-fourth-addition) forces vanishing on the fourth iterate. A signed threshold on ordered pairs has different hypotheses. |
| 4. Masked additive scores | The [linear dual](MASKED_TRANSFER.md) excludes the three-step proposal. The [permutation theorem](EVENT_HISTOGRAM.md) excludes any count-based positivity test on \(S_{12}\). |
| 5. Higher-order tensor observables | The [insertion theorem](SIGNATURE_ALGEBRA.md) excludes nonvanishing tests on polynomial combinations of ordered counts of any fixed finite order. General signed thresholds remain open. |
| 6. Invariant subspaces under temporal pullback | The [finite-dimensional criterion](TEMPORAL_ALGEBRA.md#finite-dimension-in-time) reduces existence of a persistent recognizable observable with finite temporal span to a regular fixed-point language through the anchor. |

Here recognizable means represented by a finite matrix product on the folded spatial word. Put \(B(J)=\{p:c(p)=1,\ Fp\in J\}\). If some such observable \(f\) has finite-dimensional temporal span and \((\mathcal L^t f)(p(196))\ne0\) for arbitrarily late \(t\), restrict the temporal matrix to its stable image. There it is invertible. Reducing the finite set of coefficients to a finite field while preserving invertibility and one nonzero anchor evaluation gives a finite reader whose accepted language satisfies \(J=B(J)\). Conversely \(1_J\) is itself a recognizable nonnegative eigenfunction at eigenvalue one.

Thus the existence question for a recognizable eigenfunction with positive eigenvalue and positive anchor is equivalent to the regular fixed-point question. One-sided propagation requires only \(J\subseteq B(J)\). Without the spatial recognizability hypothesis the indicator of the entire survivor set is already a fixed point, and the problem is deciding whether its value at the anchor is one.

The [triangular Hankel minor](TEMPORAL_ALGEBRA.md#a-spatial-dimension-bound-for-a-persistent-witness) uses seventeen cuts of the first ten rows of the orbit. It requires any recognizable eigenfunction with nonzero eigenvalue and nonzero anchor to have spatial dimension at least 17 under the zero extension to illegal words, or 16 when only legal words are prescribed. A regular survivor language can have one-dimensional temporal span even when its spatial reader needs many states.

### A specific constraint on the next tensor

Let \(A,B\) be the event matrices for the two loops at time 19 in order 4 then 6. Let \(l\) and \(r\) include the common prefix and end of the two words. A signed scalar tensor with a positive mask on \(S_{12}\) must satisfy
\[
                  lABr>0,\qquad lBAr\le0,
                  \qquad l[A,B]r>0 .
\]
This specifies the matrix elements on which noncommutativity has to be visible. For example the matrices \(I+E_{12},I+E_{23}\) with \(l=e_1^\top\) and \(r=e_3\) give 1 and 0 in the two orders. They implement the count of one ordered pair when other letters act as identities. This small representation separates the two words locally. It vanishes at 196 and fails as a survival certificate by itself.

For a vector witness tested by nonvanishing I would impose the commutator condition and the three-record difference at the same time. If \(X\) is such a vector, write \(Y=\mathcal L X\). A finite degree test from [Part C](TEMPORAL_ALGEBRA.md#real-points) asks for polynomial coefficients and squares giving
\[
       (X^\top X)^{2m}+\sum_i g_i^2=a^\top Y .
\]
This identity forces \(Y\ne0\) wherever \(X\ne0\). With \(X\) fixed the coefficient constraints are linear with a positive semidefinite Gram matrix. One can test the identity on a basis of the spatial representation, imposing it at every width. The two finite obstructions constrain the choice of \(X\) before that calculation. No such \(X\) proving survival of 196 has been found here.

## Scope of a paper and verification

I would present the explicit dual, the permutation obstruction and the spatial rank calculations together, since the same two carry directions determine both the arithmetic and the information a certificate loses. Folded reading and weighted automaton minimization have an existing literature. [Rajasekaran, Shallit and Smith](https://doi.org/10.4230/LIPIcs.STACS.2018.54) use automata for sums of palindromes. [Kiefer](https://arxiv.org/abs/2009.01217) develops the forward and backward span methods used in weighted automaton minimization. For reverse and add, the [P196 project](https://github.com/taco-jpg/p196-algorithm) and [Ando's carry analysis](https://github.com/nkc-daiki/196-carry-asymmetry) are direct comparisons for the arithmetic. This limited comparison leaves priority and publication readiness unverified.

The [signed-score theorem](../formal/Continuum/MaskedScore.lean) and [the permutation theorem](../formal/Continuum/EventHistogram.lean) check the additive obstruction and the predicate obstruction using ordinary decimal definitions. Both are imported by the library. The graph, endpoint rank calculations and general algebraic theorems have separate computational or mathematical proofs. They are outside the Lean formalization.

From the project root the following commands reproduce the calculations. The graph check uses SciPy and NumPy. The other Python checks need only the standard library.

~~~text
python -B -m research.singular_certificate
python -B -m research.masked_certificate
python -B -m research.masked_flow
python -B -m research.survival_minor
python -B -m research.temporal_rank
~~~

Run `lake build Continuum` from the `formal` directory.
