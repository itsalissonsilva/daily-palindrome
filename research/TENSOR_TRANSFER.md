# A transfer inequality for decimal reverse and add

[One-step tensor ranks](TENSOR_ENERGY.md) · [Related calculations](TENSOR_EVIDENCE.md) · [Project criterion](../formal/Continuum/Settlement.lean)

I would look for a positive observable of the killed transfer operator that can be written as a matrix product on the folded digits. The direction of the inequality matters. For 196 I want to prove that some quantity which is positive at 196 stays positive, even if it tends to zero. An upper bound on the average survival time would leave this question open.

**A fixed-dimensional matrix product with an invertible matrix for the zero mirror sum cannot certify survival by a nonzero linear readout.** I prove this for every positive decimal seed, even when the other matrices do not commute. The proof also identifies which part of a singular matrix can contribute. I would build the observable from that part of the carry tensor and test whether the dynamics reproduce it. The certificate for 196 remains open.

## 1. Which part of the spectrum would decide the question?

Write \(T(n)=n+\operatorname{rev}_{10}(n)\). For a positive integer of width \(L\), let \(p_i=d_i+d_{L-1-i}\), taking the units digit first. The full symmetric row \(p\) determines the next integer by decimal normalization. Write \(F(p)\) for the next row. A row is legal if the outer sum is positive, each sum belongs to \(0,\ldots,18\), and a single central entry is even. To realize it one can split each pair into two digits, putting the larger one toward the leading end.

Let \(\mathcal D=\{p:\max_i p_i\le9\}\). The [decimal criterion](../formal/Continuum/Criterion.lean) gives a palindrome on the next addition precisely on \(\mathcal D\) or when every entry is 0 or 11. In the latter case the output row itself belongs to \(\mathcal D\). Thus avoiding every positive-time palindrome is equivalent to avoiding \(\mathcal D\) at every input time, including zero. This equivalence concerns the whole orbit. The two first passage times can differ.

I use \(\ell^1\) on legal rows so that the forward operator is a contraction even when several rows have the same successor. Its adjoint acts on bounded functions by

\[
 K e_p=[p\notin\mathcal D]e_{F(p)},\qquad
 (\mathcal L f)(p)=[p\notin\mathcal D] f(F(p)).
\]

This convention checks the input at each step. The functions \(s_t=\mathcal L^t 1\) decrease pointwise to a function \(s_\infty\) taking values zero and one. Substitution gives \(\mathcal Ls_\infty=s_\infty\). It is the largest fixed point between zero and one since any other such point is bounded by every \(s_t\).

**The scalar spectral radius here is exactly one.** For each \(m\), take a word with \(2m-1\) ones, then as many eights, then as many ones. Its mirror sums contain blocks of 2 and 16 of length \(2m-1\). In a block of equal entries \(a\ne9\) all outgoing carries agree. After deleting one site at each end, the next sums are \(2((a\bmod 10)+[a\ge10])\) on either width branch. The two blocks follow

\[
 2\to4\to8\to16\to14\to10\to2
\]

three places apart, so one of them is high at each of the first \(m\) inputs. This is the [earlier delay argument](UNIVERSAL_TERMINATION.md#2-palindromes-with-arbitrarily-long-delays-before-another-hit). Consequently \(\|K^m\|_1=1\) for every \(m\), giving the radius by the spectral radius formula. The seed in this argument varies with \(m\).

There is a sharper distinction. With \(g_m=m^{-1}\sum_{t=0}^{m-1}s_t\) one has \(\|g_m\|_\infty=1\) and \(\|\mathcal Lg_m-g_m\|_\infty\le1/m\). Approximate eigenfunctions at one exist unconditionally. A **nonzero bounded eigenfunction at one** would give a decimal Lychrel seed, since its value at any eventually killed row is zero. The converse follows from \(s_\infty\). For 196 the required condition is a nonzero value at its own row.

## 2. A sufficient inequality and a necessary obstruction

For the constructive direction I relax the fixed point equation. Seek finite nonnegative values \(V(p)\) and a fixed \(\lambda>0\) such that on every legal row

\[
             [p\notin\mathcal D] V(F(p))\ \ge\ \lambda V(p).
             \tag{1}
\]

This pointwise test also permits unbounded \(V\). If \(V(p)>0\), the input is outside \(\mathcal D\) and its successor has positive value. Induction gives survival for this particular row. For 196 it suffices to normalize \(V\) to one on \(p(196)\) or on the [verified time-2115 row](ghi/H.md#h1b). A different positive witness gives decimal existence.

I first asked whether the nilpotent part of a triangular algebra, as in the note's Collatz calculation, could carry this information.

**Proposition.** Suppose a vector \(b(p)\) vanishes on \(\mathcal D\) and \(b(p)\ne0\) implies \(b(F(p))\ne0\). At each odd width \(2m+1\ge5\) suppose it has the form

\[
 b(p)=b_*+\sum_{i=0}^{m} b_i(p_i),
 \tag{2}
\]

with arbitrary vector values depending also on the width. Then \(b\) is identically zero. There is no restriction on its form at even widths.

**Proof.** The witness must vanish on every row sent to \(\mathcal D\). At a fixed odd width, start with outer sum 1 and all other sums zero. Varying any one coordinate within the low alphabet on this free row shows that each \(b_i\) is constant there, with the usual positivity and center conditions. Subtract these constants. The base value is now zero.

For the high alphabet use rows containing only zero and entries from 10 to 18, with a high outer sum. Every such addition grows. Put \(r_i=p_i-9[p_i\ge10]\) on the full row and \(r_{-1}=r_L=0\). Its next mirror sums are exactly

\[
                     F(p)_i=r_{i-1}+r_i,\qquad 0\le i\le L.
\]

Indeed the carry out of each column is its high flag. On growth the low digit of column \(i\) pairs with the high digit from the preceding pair. The two incoming carries restore one unit for each of the two high flags. The new leading one gives the endpoint formula.

* A high outer sum with zeros elsewhere has a free successor, so the outer contribution vanishes.
* Fix the outer sum at 10. A single further high sum at any folded position \(i\ge2\), with its reflection, is separated from the outer pair and from its own reflection by zeros. A central entry occurs just once. Thus the successor is free and this contribution vanishes too.
* At position 1 the same argument works through 17 because the two adjacent reduced entries add to at most \(1+8=9\).

Hence at every such odd width the only possible nonzero contribution is at \(p_1=18\).

Now follow an arbitrary positive orbit. Its values strictly increase and width changes by at most one, so there is a growth into an odd width at least five. If the resulting row \(q\) has \(q_1\ne18\), we are done. Otherwise the high digit immediately after the new leading one must be 9. The old outer column had to total 19 including its incoming bit, so its raw sum was 18 and \(q_0=9\). The beginning \((9,18)\) forces growth again. The units digit is 9, the next low digit is 8 and the old leading column emits 0, giving the new beginning \((10,8)\). This forces another growth, whose second sum is at most 10 since the old leading column emits at most 1. We are back at odd width with zero witness. The implication in the proposition propagates that zero back to the starting row. \(\square\)

For a product with factors \(H_i+\Delta_i(p_i)\), suppose every \(\Delta_i\) lies in a common two-sided ideal \(J\) of an associative algebra with \(J^2=0\). Any term with two insertions vanishes, even with other matrices between them, since \(J\mathcal A J=0\). Every linear readout has form (2). Taking a squared norm of the readout, or a positive semidefinite quadratic form, cannot rescue it because positivity still depends on a vector being nonzero. This rules out that use of the radical. A digit-dependent diagonal action or carry reset can escape the hypothesis. The proposition also leaves open a signed threshold on an additive score and certificates required only on a separately proved restricted domain.

## 3. Why the zero-sum matrix must be singular

There is a stronger obstruction for the matrix products I would use in the tensor calculation. It imposes no condition on the radical. In particular, raising its nilpotency index alone cannot suffice.

**Theorem.** Suppose \(b\) has the same vanishing and propagation properties as above. Fold the input, fix the outer sum, width and end marker, and call the remaining \(n=\lfloor L/2\rfloor-1\) pairs \(s_1,\ldots,s_n\). Suppose each scalar component is represented by a matrix product
\[
               u A_{s_1}\cdots A_{s_n} v
\]
of dimension at most \(r\), with the same letter matrices at each interior position. The matrices and the boundaries may depend on the fixed data. If \(A_0\) is invertible for every sufficiently large width and high outer sum, then \(b\) is identically zero.

The theorem concerns the **raw mirror-sum alphabet**. Masks and carry states needed to evaluate the observable must be included in its representation. No invertibility of the other letters is assumed.

**Step 1. A family in the kernel.** By the [spacing lemma](COMPLEMENT_TRANSPORT.md#why-a-large-family-of-order-sensitive-measurements-cannot-suffice) the following inputs must have zero readout. Fix any outer sum from 10 through 18. Place any interior letters at nonadjacent positions, leaving the first and last interior positions zero and filling the gaps with zeros. At odd width the fixed central digit can be arbitrary. The full row has isolated nonzero entries, including the two outer entries. An isolated 9 receives carry zero. Thus every outgoing carry is the high flag and the formula \(F(p)_i=r_{i-1}+r_i\) from section 2 still applies. Each reduced entry lies between zero and nine, and at most one of any two neighbors is nonzero. The next row is free. Every such product has zero readout.

**Step 2. Move an insertion without changing its linear span.** Put \(H=A_0\) and \(B_i(x)=H^{i-1}A_xH^{-i}\). Then \(B_i(0)=I\) and
\[
 A_{s_1}\cdots A_{s_n}=B_1(s_1)\cdots B_n(s_n)H^n.
\]
For fixed \(x\), the sequence \(B_i(x)\) is an orbit of the invertible linear map \(M\mapsto HMH^{-1}\) on a space of dimension at most \(r^2\). By Cayley–Hamilton, **any \(r^2\) consecutive positions span the entire sequence**. The nonzero constant coefficient of the characteristic polynomial permits the same recurrence backwards.

**Step 3. Reduce a dense product to separated ones.** Let \(\mathcal B\) be all the \(B_i(x)\) for the width in question. Take the span of all rows \(uB_1'\cdots B_j'\) with at most \(j\) factors chosen freely from \(\mathcal B\), in any order. Once this span stops growing it is stable under right multiplication by every member of \(\mathcal B\). Starting at a nonzero \(u\), its dimension is at most \(r\), so products of length at most \(r-1\) suffice. A zero \(u\) is immediate.

For
\[
                    n\ge (r-1)(r^2+1)+1,
\]
reserve \(r-1\) ordered blocks of \(r^2\) positions, with a blank at each end and one between successive blocks. In a product of length \(j\le r-1\), express its first factor using the first block, its second using the second block and so on, by step 2. Expanding by multilinearity gives ordered products with one chosen position in each of the first \(j\) blocks and identities everywhere else. After multiplication by \(H^n v\), every term is zero by step 1. This includes the empty product. Consequently the readout is zero for **every** interior at this width and high outer sum.

**Step 4. Return to the orbit.** Every positive orbit grows in width infinitely often. A growth requires outer sum at least 9. When the outer sum is 9, the units digit after growth is 9 and the new leading digit is 1, so the next outer sum is 10. Thus arbitrarily large widths with high outer sum occur on every orbit. Vanishing there propagates back to the initial row. \(\square\)

This explains why a search restricted to invertible hypercomplex units would fail for this type of witness. Even if a finite-dimensional algebra is given abstractly, multiplication by a unit is invertible in its regular representation. The theorem leaves room for singular matrices, growing dimension and nonlinear acceptance tests other than nonvanishing. The [earlier arguments](COMPLEMENT_TRANSPORT.md) cover finite permutation actions and uniform separation for unitary products. The linear span argument handles exact vanishing without a margin even for matrices with unbounded powers.

### What part of a singular matrix can contribute?

Even with singular \(H\), write
\[
       \mathbb R^r=E\oplus N,\qquad E=\operatorname{im} H^r,\quad N=\ker H^r
\]
and let \(P\) project onto \(E\) along \(N\). The dimensions have stabilized by power \(r\), so \(H\) is invertible on \(E\) and nilpotent on \(N\). This is the Fitting decomposition of the zero-letter operator. The individual letters need not preserve either subspace.

**Corollary.** At a high outer sum and sufficiently large width, the part of the readout obtained by inserting \(P\) at every interior bond, including both boundaries, vanishes identically.

Indeed take the same separated test words with at least \(r\) zeros before the first insertion, between insertions and after the last one. Each such gap kills \(N\), so projecting at every bond does not change those products when evaluated between the boundaries. Inside a zero run one can commute \(P\) through \(H\) to see this. Apply steps 2 and 3 on \(E\) to \(P A_x P\) restricted to \(E\), now reserving gaps of \(r\) positions. The conservative bound \(n\ge(r-1)r^2+r^2\) suffices. If \(E=0\), the projected contribution is already zero.

Expand each bond as \(P+(I-P)\). Any surviving term has to visit \(N\). A visit there cannot cross \(r\) consecutive zeros, which locates the interactions a successful product must retain. This condition is necessary. A single visit does not imply survival.

### The first term that survives the projection test

Take \(A_s=\left(\begin{smallmatrix}1&b_s\\c_s&0\end{smallmatrix}\right)\) with \(b_s=[s\ge15]\) and \(c_s=\max(s-14,0)\). Then \(A_0=\operatorname{diag}(1,0)\). Read all actual pairs including the outer one, omitting a lone center. The top left entry of their product minus one sums the weights of all nonempty selections of disjoint adjacent pairs. Each excursion from the first coordinate through the second and back contributes \(b_s c_t\) for two successive letters \(s,t\).

This quantity is positive exactly when two neighboring sums are at least 15. Such an input and its successor are both nonfree. On S the two digits coming from a high pair are each at least 5. On G the next sum at the join uses one digit from each of the neighboring pairs, again each at least 5. So the matrix product passes a two-input test by construction.

It fails (1) for every positive \(\lambda\). The number 6699 has folded pairs \((15,15)\) and gives 16665, with pairs \((6,12)\) and central sum 12. This example separates detection of an interaction from its reproduction. To study reproduction I would attach the same matrix construction to the *transitions* of the carry tensor, where the information about the next pair is available.

## 4. An algebra that keeps the carry interaction

For a raw sum \(s\) use the two by two matrix over \(\mathbb Q[z]\)

\[
 (E_s(z))_{a,c}=[c=\lfloor(s+a)/10\rfloor]z^c,
                  \qquad a,c\in\{0,1\}.
\]

The row vector convention gives \(e_0^\top E_{p_0}\cdots E_{p_{L-1}}\mathbf1=z^{N(p)}\), where \(N\) counts outgoing carries, including overflow. Evaluation at zero detects \(\mathcal D\). Evaluation at \(1+\epsilon\), with \(\epsilon^2=0\), gives \(1+\epsilon N(p)\). These dual numbers have precisely the nilpotent structure in the note. At \(z=1\) the matrix for zero has both rows equal to \((1,0)\), so its kernel is nontrivial. The two reset matrices already fail to commute at \(z=1\), since the last reset wins. Therefore the digit dependence survives reduction modulo \(\epsilon\), which is the distinction required by the proposition.

The carry count alone is insufficient. To keep the actual next row I retain the emitted digit in the local tensor

\[
 W^{s,y}_{a,c}=[s+a=y+10c].
\]

Folding the word pairs opposite columns. The low carry enters from outside and the high carry is read in reverse. On a stay the two current digits add to the next sum. On growth a pending digit, initially 1, pairs with the low digit and the current high digit becomes pending. At an even end the carry bits must meet, and on growth the pending digit becomes the new center. At an odd end normalize the doubled central digit and match the outgoing bit. Pair its digit with the pending digit on growth or double it on a stay. These rules yield exactly one complete path per legal input because the ordinary forward carries are unique.

This is also where the symmetry calculation in the note changes on growth. Let \(c_i\) be the incoming carries with \(c_0=0,c_L=1\), and \(y\) the output digits. For \(0\le i<L\) put

\[
 U_i=p_i-10c_{i+1}-c_{L-i},\quad
 V_i=p_i-c_{i+1}-10c_{L-i},\quad V_{-1}=U_L=0.
\]
Then
\[
                  y_i-y_{L-i}=U_i-V_{i-1}\qquad(0\le i\le L).
\]

This follows by subtracting the two normalization equations, including the new digit \(y_L=1\) at the ends. For the squared asymmetry in the note, the exact exterior versus interior matrix ranks are 12 at even input widths and 11 at odd input widths, with at least three pairs on each side of the cut and any central digit on the inside. The [derivation and lower bounds](TENSOR_ENERGY.md) concern one application. Scalars of equal asymmetry can have different futures.

## 5. How I would search for a certificate

I would start with **the smallest feature subspace containing the free rows and closed under taking predecessors**, for a specified feature map. This can eliminate a proposed algebra before any long orbit calculation.

For a vector of features \(\phi(p)\in\mathbb R^d\), form the increasing chain

\[
 Z_0=\operatorname{span}\{\phi(p):p\in\mathcal D\},\qquad
 Z_{i+1}=Z_i+\operatorname{span}\{\phi(p):\phi(F(p))\in Z_i\}.
\]

Every linear readout \(B\phi\) with the propagation property must kill each \(Z_i\), by induction. The chain stabilizes after at most \(d\) strict increases. Conversely projection modulo the stable space has the required property. Thus **a witness linear in these features exists through the anchor exactly when its feature vector lies outside the stable space**. A rank bound on the number of increases gives no algorithm for computing a preimage of an arbitrary subspace over the reals. The argument of section 2 bypasses that problem for every additive feature map at once.

For the next trial use the sequence of local transitions on the unique folded path. A letter records the branch, the raw sum, the two carry pairs, the pending digit when present and the emitted sum. Include an end symbol with the center data. To distinguish the order of two different letters \(a,b\), use the factors \(I+[x=a]E_{12}+[x=b]E_{23}\) at letter \(x\). Their product has \((1,3)\) entry \(\sum_{i<j}[x_i=a][x_j=b]\). I would take the constant, single counts and these ordered pair counts as \(\phi\). The upper triangular factors here act on transition labels. The representation over raw digits still includes the carry tensor, since without that tensor all the zero-letter factors would be invertible. The strictly upper triangular ideal now has \(J^2\ne0\) and \(J^3=0\). Multiplication retains the first interaction that the preceding theorem shows can be lost. One can implement all these counts in a single vector update.

There is a finite first test. Compute the span of features on \(\mathcal D\) and on \(F^{-1}\mathcal D\) by composing the path tensor with the free test. If this span already contains the anchor, no linear readout of these features works. Otherwise use the remaining directions to look for (1). Passing this test alone proves no propagation.

### An all-width identity

Represent the features on a folded half \(w=p_0\cdots p_{m-1}\) with end \(e\) by
\(\phi(w,e)=L A_{p_0}\cdots A_{p_{m-1}} b_e\)
of internal dimension \(r\). There are eleven ends, one even end and ten possible central digits. Let \(\psi\) be another specified representation of dimension \(s\) for the slack, initially counts on the joint input and output transition path. Fix a positive rational \(\lambda\). Seek positive semidefinite matrices \(Q,S\) satisfying

\[
 \begin{aligned}
 V(p)&=\phi(p)^\top Q\phi(p),\qquad V(p_{\rm anchor})=1,\\
 [p\notin\mathcal D]V(F(p))-\lambda V(p)
      &=\psi(p)^\top S\psi(p) \quad\text{on all legal rows}.
 \end{aligned}
 \tag{3}
\]

The right side supplies the sign. Its prescribed form is sufficient and can be too restrictive. There is no claim that a surviving orbit must admit this finite representation.

**Why finitely many linear equations suffice.** A tensor square represents each quadratic form with its unknown coefficients confined to the left boundary. The folded transfer uses at most \(1+4+40=45\) active states, counting a start, the carry pairs on a stay and the carry pairs with a pending digit on a growth. A two-state flag records whether a high sum has occurred, including the center. The other two terms can be restricted to legal rows with a two-state partial automaton distinguishing the empty prefix from a positive first sum. At the empty prefix accept only a nonzero single digit. The direct sum for the residual in (3) therefore has dimension at most

\[
                       D=92r^2+2s^2 .
\]

Start with the eleven terminal columns of that representation and close their span under the nineteen matrices for pair letters. At equality every word column is in the span by induction. Requiring the unknown left boundary to vanish on a basis gives at most \(D\) linear equations in \(Q,S\), regardless of decimal width. The same construction with a vector output computes the first span test above. The dimension bound is conservative. Reachable subspaces can be much smaller.

I would accept a positive result only after verifying the span equations, the anchor value and both positive semidefinite factorizations exactly. A failed choice of slack, a numerical solver failure or a growing tensor rank cannot settle the conjecture. A successful certificate at the 196 anchor would settle both avoidance for 196 and decimal existence. The [existing finite checks below 196](ghi/H.md#h1a) would then give minimality.
