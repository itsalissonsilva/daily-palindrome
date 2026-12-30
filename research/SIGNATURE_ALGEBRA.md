# B. Ordered events and nilpotent matrix products for 196

[Exact verifier](signature_algebra.py) · [Three-record difference](SINGULAR_196.md#2-the-interaction-required-at-the-fourth-addition) · [Time-19 exchange](EVENT_HISTOGRAM.md) · [Temporal pullback](TEMPORAL_ALGEBRA.md)

I constructed a cubic observable that passes the three-record difference and the time-19 exchange, then found an obstruction at **every finite degree**. At the fourteenth iterate of 196 I can insert an arbitrary number of copies of a single carry event. Once there are at least nine copies, the first free input is always fourteen additions away. A polynomial in the counts of ordered subsequences that vanishes on these inputs must vanish on the unmodified iterate as well.

This excludes certificates based on nonvanishing, even with a survival mask through fourteen inputs. A signed threshold has a different requirement. I give a second cubic score that passes the local constraints and rejects all three insertion families, then exhibit a separate failure. The conjecture for 196 remains open.

## The hypotheses

Write \(T(n)=n+\operatorname{rev}_{10}(n)\). Let \(p\) be the symmetric row of sums of opposite digits, counting the center twice, and \(Fp\) the row after the addition. Write \(\tau(p)\) for the first \(j\ge0\) with no sum of \(F^jp\) above 9, taking infinity if there is no such input, and set \(S_h=\{p:\tau(p)\ge h\}\). Avoiding all free inputs is equivalent to [avoiding every positive-time palindrome](../formal/Continuum/Settlement.lean).

Suppose a predicate \(J_t\) on all legal rows satisfies
\[
 J_0(p(196)),\qquad
 J_t(p)\ \Longrightarrow\ p\in S_1\quad\text{and}\quad J_{t+1}(Fp).
 \tag{1}
\]
Every member then has \(\tau=\infty\). Use the [seven-field event word](SINGULAR_196.md#4-a-signed-observable-and-its-exact-obstruction) \(w(p)\) from the exterior inward, including its final event. At pair \(i\), the record is
\[
 ([i=0],g,c_i,c_{L-i},h_i,p_i,c_{L-1-i}),
\]
where \(L\) is the input width, \(c_j\) the incoming carry at column \(j\) in units-first order and \(g=c_L\). On growth \(h_i\) is the pending high digit \(y_{L-i}\). On a stay it is zero.

**Theorem.** Condition (1) is impossible if, on \(S_{14}\) at time 14, membership is equivalent to a vector \(X(w(p))\) being nonzero and each coordinate of \(X\) is a polynomial in finitely many ordered subsequence counts. The degree and the maximum subsequence length can be arbitrarily large. This also excludes testing positivity of a positive semidefinite quadratic form on such features, by factoring it as a squared norm.

The hypothesis is local to the indicated time and domain. Multiplication by a factor positive throughout \(S_h\), \(h\le14\), preserves the test there. The coefficients can depend on the time, the end symbol and width modulo any fixed positive integer. They need not be the same in different residue classes. The theorem does not assume a global ratio bound for the observable.

## The free algebra and two necessary tests

Let \(V\) be the vector space with basis the event letters and use the truncated tensor algebra
\[
 \mathcal A_k=\bigoplus_{j=0}^k V^{\otimes j},\qquad
 \Sigma_k(w)=\prod_{i=1}^{|w|}(1+w_i).
\]
Multiply by concatenation, discarding degrees above \(k\). The coefficient \(N_u(w)\) of a word \(u\) counts its occurrences as a subsequence, with gaps allowed. Each occurrence selects precisely the factors contributing a letter. The positive-degree ideal has \((k+1)\)-st power zero. Right multiplication by \(1+x\) therefore has a unipotent triangular matrix in the word basis ordered by degree. For just one pattern \(u=u_1\cdots u_j\) the smaller matrices
\[
 D_x=I+\sum_{i=1}^j [x=u_i]E_{i,i+1}
\]
give \(N_u\) in entry \((1,j+1)\) of the product. Products of counts can also be expressed as linear combinations of counts by grouping occurrences according to the ordered union of their positions, allowing coincidences.

For a vector tested by nonvanishing, I first impose the following requirements on a proposed unmasked readout.

* At time four the row of 13783 gives the corner \((4,11,14)\) of the cube of folded entries \(\{1,4\}\times\{12,11\}\times\{10,14\}\). Each of the three event letters depends on just one coordinate. The other seven corners have finite \(\tau\). Thus the mixed third difference of the readout must equal its nonzero value at the chosen corner, with signs taken toward that corner. Degree two in the truncated algebra cannot do this.
* At time 19 the row of 16403234045 has the same word as 35232223253 apart from interchanging adjacent letters \(P,Q\) with sums 4 and 6. The latter row has \(\tau=12\). A viable matrix product must have a nonzero contraction of \([M_P,M_Q]\) between the common prefix and end. For a signed threshold the contraction must be positive. This test also applies on \(S_{12}\).

Write \(A,B,C\) for the three events of 13783, and let \(\mathcal E\) be the union of the letters of the seven rejected corners and the rejected time-19 exchange. It contains twelve letters. With the word basis orthonormal, define
\[
 H(w)=\sum_{e\notin\mathcal E}N_e(w)
      +\langle [[A,B],C]+PQ,\Sigma_3(w)\rangle.
 \tag{2}
\]
Here \([[A,B],C]=ABC-BAC-CAB+CBA\), and \(PQ\) has commutator part \([P,Q]/2\). Because \(A\) is an initial event and \(C\) a terminal one, the three reordered triples in the bracket cannot occur on legal paths. The bracket supplies exactly the missing mixed difference. The \(PQ\) term distinguishes the two orders, and the first term measures the coordinates absent from the rejected words.

The resulting nonnegative readout is zero on all eight controls, equals one at times four and nineteen and is positive at all twenty orbit inputs from time zero through nineteen. The [verifier](signature_algebra.py) checks these facts before applying the new test. Degree three is consequently sharp for these local vanishing and nonvanishing requirements. For signed scores the third difference is unnecessary because rejected rows can have negative values.

## Three insertions into the actual orbit

The notation \(x^n\) in a row means \(n\) repeated entries. The displayed pairs are followed by the single central sum and the reflection of the pairs.

| Orbit time | Folded pairs with insertions | Central sum | Inserted event | First free time after insertion |
| :--- | :--- | :--- | :--- | :--- |
| 0 | \(7,9^n\) | 18 | \(L_0=(0,0,0,1,0,9,1)\) | 2 for \(n\ge1\) |
| 4 | \(4,11,9^n\) | 14 | \(L_4=(0,0,1,1,0,9,1)\) | 5 for \(n\ge3\) |
| 14 | \(4,5^n,4,13,9\) | 14 | \(L_{14}=(0,0,0,0,0,5,0)\) | 14 for \(n\ge9\) |

In each row the **complete input word** has the form \(U L_t^n W\) for every \(n\ge0\), where \(UW\) is the actual orbit word. The insertions are on a stay. A 9 passes each carry and a 5 is a loop at the cut with both bits zero. Consequently the bits outside each inserted block, including the test at the center, are unchanged. All the rows are legal decimal inputs.

**Time zero.** The stay gives pairs \(15,9^n\) and central sum 16. For \(n\ge1\) the growth gives the even row with folded pairs \(6,6,0^{n-1},7\). This is free. At \(n=0\) the next two integers on the actual orbit are 887 and 1675.

**The rule for repeating a column through several additions.** On a folded scan cut just before pair \(i\), record the branch \(g\), the two carry bits \(a,b\) and the pending digit \(h\). An inserted sum \(s\) is a loop if
\[
 \lfloor(s+a)/10\rfloor=a,\qquad
 \lfloor(s+b)/10\rfloor=b,\qquad
 (s+b)\bmod10=h\ \text{on growth}.
\]
The second condition chooses the same high bit at the new inner cut. The emitted sum is
\[
          (s+a)\bmod10+
          \begin{cases}
             (s+b)\bmod10 & g=0,\\
             h & g=1 .
          \end{cases}
\]
All subsequent columns therefore see their original state, with the original center reached after one extra pair. If each emitted sum equals the insertion on the next layer at the same cut, the entire stack admits any number of copies. This is induction on the additions, using the unique ordinary carries of the longer input.

**Time four.** At \(n=3\) direct addition gives first free time five. At \(n=4\) cut before pair 5, counting from zero. The five inserted sums are \(9,0,0,0,0\), giving a final zero. The branches are SSGGG. At the first cut both carry bits are one. At the other four both are zero. All pending digits are zero. The successive maximum sums of the base rows are \(14,10,18,15,12,9\). The loop rule proves the assertion for every \(n\ge4\).

**Time fourteen.** The anchor is \(227574622\). Insert \(n\) digits 3 after the leading digit and \(n\) digits 2 before the last digit. The two cases \(n=9,10\) are direct additions. For \(n=11\) cut before pair 9. The following table gives the entire check for extending this case. The maximum refers to the original row at that step. A zero pending digit is used on a stay.

~~~text
Step   Maximum   g   a   b   h   Inserted sum   Emitted sum
 0        14     0   0   0   0         5             10
 1        10     0   1   1   0        10              2
 2        17     1   0   0   2         2              4
 3        11     0   0   0   0         4              8
 4        18     1   0   0   8         8             16
 5        16     0   1   1   0        16             14
 6        15     1   1   1   5        14             10
 7        13     0   1   1   0        10              2
 8        15     1   0   0   2         2              4
 9        16     0   0   0   0         4              8
10        15     0   0   0   0         8             16
11        18     1   1   1   7        16             14
12        17     0   1   1   0        14             10
13        16     1   1   1   1        10              2
14         9                           2
~~~

No previously high input is lost because the original positions persist, and the final inserted sum 2 is low. Thus the first free time is exactly fourteen for the entire tail. This conclusion requires only three finite inputs and the loop identity.

## Proof of the theorem and the required singular subspace

In \(\mathcal A_k\), for the insertion at time fourteen,
\[
       \Sigma_k(U L_{14}^n W)
       =\Sigma_k(U)\left(\sum_{j=0}^k {n\choose j} L_{14}^{\,j}\right)\Sigma_k(W).
\]
Thus every coordinate of the proposed vector is polynomial in \(n\). At \(n=0\) it must be nonzero as a vector by (1). For all \(n\ge9\) the input lies in \(S_{14}\) yet dies, so the vector must be zero. A polynomial zero on that tail vanishes at zero. The same argument works on the progression \(n=0\bmod q\) to preserve a width residue modulo \(q\). This proves the theorem. \(\square\)

There is an explicit linear certificate for each truncation. Write \(w_n=U L_{14}^n W\). Lagrange interpolation at \(9,\ldots,9+k\) gives the identity in the entire truncated algebra
\[
  \Sigma_k(w_0)=\sum_{j=0}^k
        (-1)^j {8+j\choose j}{9+k\choose k-j}\,\Sigma_k(w_{9+j}).
\]
Indeed the coefficient is \(\prod_{0\le i\le k,\ i\ne j}(-9-i)/(j-i)\). Thus \(k+1\) dying words suffice simultaneously for all linear readouts of order \(k\). A polynomial in counts reduces to such a readout by increasing \(k\) to the largest sum of pattern lengths in any monomial.

More generally, the same contradiction holds for a quasipolynomial readout in the repetition parameter if its formula on the selected residue class includes zero. It does not follow for an arbitrary piecewise polynomial with a special initial interval. The proof also permits the value to depend on the integer modulo any fixed \(m\) coprime to ten. Choose \(n\) divisible by \(m\) times the multiplicative order of ten modulo \(m\) for \(m>1\). Each inserted run of a constant digit contributes zero modulo \(m\) by grouping into equal periods, and each displaced old digit keeps its place value modulo \(m\).

**Matrix products.** Write \(M\) for the matrix of \(L_{14}\) and \(u,v\) for the two contracted boundaries, taking the same representation throughout this family. If necessary restrict to a progression of repetitions \(0,q,2q,\ldots\) and replace \(M\) by \(M^q\). A nonvanishing certificate forces
\[
                    uv\ne0,\qquad uM^n v=0\quad(n\ge9).
\]
For an invertible \(M\) the Cayley–Hamilton recurrence runs backwards, contradicting these conditions. For a singular matrix of dimension \(d\) take the projection \(P\) onto \(\ker M^d\) along \(\operatorname{im} M^d\). On the image \(M\) is invertible, and on the kernel its powers vanish by \(d\). Applying the recurrence on the image gives
\[
                   u(I-P)v=0,\qquad uPv=uv\ne0 .
\]
Thus the contribution at this cut must pass through the nilpotent subspace of the **5 loop**. A nontrivial commutator at time nineteen alone misses this condition. For an unmasked witness starting at 196 the first two insertion families impose the same condition on the two indicated 9 loops. These are three different events, including their cut data.

This obstruction covers arbitrary linear readouts of products of \(I+N_e\) with nilpotent \(N_e\), even when the \(N_e\) generate a nonnilpotent algebra. Each individual factor is invertible. A finite group automaton fails even with an arbitrary acceptance test, since a large multiple of the order of the inserted element gives exactly the original state. For a compact matrix group and an open accepting set the conclusion also holds. There are arbitrarily large positive powers approaching the identity, as follows by taking an increasing subsequence of powers converging in the group and differencing sufficiently separated exponents. A strict positive test of a continuous readout is open. General signed thresholds on unipotent products need a separate argument.

## A signed control and the remaining problem

For \(H\) from (2), define
\[
               H_*(w)=H(w)-3N_{L_0}(w)-2N_{L_4}(w)-2N_{L_{14}}(w).
\]
Both scores are positive on the first twenty orbit inputs and zero on the eight original controls. Their values on the insertion families are

| Starting time | \(H\) | \(H_*\) |
| :--- | :--- | :--- |
| 0 | \(2+n\) | \(2-2n\) |
| 4 | \(1+n\) | \(1-n\) |
| 14 | \(4+n\) | \(2-n\) |

All the inserted letters lie outside \(\mathcal E\) and contribute to neither selected motif. The word at time fourteen already has one \(L_4\). These facts give the three formulas. The signed threshold \(H_*>0\) rejects every dying input covered by the three insertion bounds, even though a polynomial **zero test** cannot do so while accepting the corresponding orbit rows.

The two scores still fail the transfer condition. The input 89 has two growth events outside \(\mathcal E\), so both scores are 2. Its first free time is 23. In particular a mask positive throughout \(S_{14}\) cannot remove this counterexample. The local constraints explain which matrix elements matter, but satisfying them on these words cannot replace propagation at all legal inputs. Neither this example nor the vanishing theorem excludes general signed scores of higher order.

Run the following command from the project root with assertions enabled.

~~~powershell
python -B -m research.signature_algebra
~~~

The program checks the finite decimal controls, the two cubic contractions, the carry loops and the terminal maxima. The extension to arbitrary repetitions and degree uses the arguments above. These proofs have not been formalized in Lean.
