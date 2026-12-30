# C. Invariant tensor subspaces under temporal pullback

[Spatial modules](SINGULAR_MODULES.md) · [Three-step observable and proposed correction](SINGULAR_196.md) · [Earlier transfer inequality](TENSOR_TRANSFER.md)

**A finite-dimensional space of recognizable observables invariant under time evolution can prove survival at a specified seed exactly when there is a regular set containing the seed that agrees with its own killed preimage.** A one-sided invariant needs only inclusion in that preimage. I give separate criteria for these two conditions and a positive transfer inequality which allows a nonlinear dependence on the current value.

None of the results below decides whether 196 survives. These proofs are independent of the dual calculation. An additional [event exchange](EVENT_HISTOGRAM.md) imposes a commutator condition on candidates for the invariant space.

## The six approaches

1. **Carry-counting observables.** The [counting module](SINGULAR_MODULES.md) acts across digit positions. Irreducibility there says nothing by itself about invariance under another addition.
2. **Single-event additive scores.** These are recognizable series before a sign test. Taking a positive part can change that property.
3. **Pairwise additive vanishing witnesses.** Ordered pair counts also have finite linear representations. Their values on inputs that will die impose linear constraints when exact vanishing is required.
4. **Masked additive scores.** A fixed number of surviving steps gives a regular mask. The [dual identity](MASKED_TRANSFER.md) excludes the three-step signed correction.
5. **Higher-order tensor observables.** Tensor products preserve recognizability. I give a way of testing positive propagation by polynomial identities in the present and next features.
6. **Invariant tensor subspaces under temporal pullback.** This requires control of every iterate of a single observable. The first theorem identifies exactly what finite dimension in this direction would give.

## The operator and the row encoding

Let \(p\) be the row of sums of opposite digits, with a central digit counted twice. Write \(F(p)\) for the row after one decimal reverse-and-add operation. A free row belongs to \(\mathcal D=\{p:\max_i p_i\le9\}\). Put
\[
  c(p)=[p\notin\mathcal D],\qquad
  (\mathcal L f)(p)=c(p)f(F(p)),\qquad A=p(196).
\]
I use \(\mathcal L\) pointwise, so the observables can be unbounded. By [the decimal survival criterion](../formal/Continuum/Settlement.lean) the orbit avoids positive-time palindromes exactly when every input row along it avoids \(\mathcal D\). All results allow replacing \(A\) by a later row provided the preceding segment is proved safe.

A folded row consists of a word \(w\) over the nineteen pair sums, followed by one of eleven end symbols \(e\), denoting even width or a central digit. If \(w\) is nonempty its first sum must be positive. Otherwise the end must specify a nonzero digit. A recognizable scalar series has the form
\[
             f(w,e)=uM_{w_1}\cdots M_{w_k}b_e
\]
with fixed finite matrices over the reals. Extend it by zero on illegal rows. A regular set is one recognized by a finite automaton on this encoding. Indicators of regular sets are recognizable. Direct sums and tensor products represent sums and pointwise products. A [folded transition](SINGULAR_MODULES.md) composed with the output series represents \(\mathcal L f\), because there is exactly one complete arithmetic path for a legal input before killing. Iterating this argument gives a finite representation at each fixed time, with no bound on the dimension as time increases.

For a set \(J\) of legal rows let
\[
              B(J)=\{p:c(p)=1,\ F(p)\in J\}.
\]
Both \(J=B(J)\) and \(J\subseteq B(J)\) imply survival at every member of \(J\). Only the equality obliges us to include every safe predecessor of an accepted row.

## Finite dimension in time

**Theorem 1.** The following three statements are equivalent.

* Some recognizable \(f\) has finite-dimensional span of \(\{\mathcal L^t f:t\ge0\}\), and \((\mathcal L^t f)(A)\ne0\) for arbitrarily large \(t\).
* There is a regular \(J\) with \(A\in J=B(J)\).
* A recognizable \(g\) satisfies \(\mathcal L g=g\) and \(g(A)\ne0\).

The first condition includes a finite-dimensional invariant space containing a nonnegative \(f\) with \(f(A)>0\) and \(\mathcal L f\ge\lambda f\) for fixed \(\lambda>0\). It also includes a recognizable eigenfunction at any nonzero real eigenvalue with nonzero anchor value.

**Reduction of coefficients.** I will use a finite field in which selected coefficients remain nonzero. Given any finite list of complex numbers and specified nonzero ones on that list, take the ring generated over the integers by the list and the reciprocals of those specified. There is a unital homomorphism from this ring to a finite field. To see this, first generate an algebra over the rationals using the same elements. A maximal ideal gives a number field as quotient by the [Hilbert Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV). Choose a rational basis of that field containing 1. Invert a common positive denominator \(D\) for the generator coordinates and the multiplication table. The span of this basis over \(\mathbb Z[1/D]\) is now a ring containing all the generator images. Reduction at a prime not dividing \(D\) gives a nonzero finite ring since the basis includes 1. Quotient by a maximal ideal to get the required finite field. Every specified nonzero coefficient still has an inverse. This argument preserves polynomial identities and makes no claim about order.

**Proof of Theorem 1.** Let \(U\) be the span in the first condition and \(d=\dim U\). The images of \(U\) under \(\mathcal L^j\) decrease, so the image \(W=\mathcal L^d U\) is stable and \(\mathcal L\) restricts to an invertible operator there. Some member of \(W\) is nonzero at \(A\), by the hypothesis on the successive evaluations. Put a basis of \(W\) in a column \(\Phi\). For a constant invertible matrix \(M\),
\[
                M\Phi(p)=c(p)\Phi(F(p)).
\]
Apply the coefficient reduction to the finite representations of these basis functions, the entries of \(M,M^{-1}\), and a nonzero coordinate of \(\Phi(A)\) that we keep invertible. The identity survives on every legal row. Over the finite field a reader can store all running matrix products, giving finitely many states. Accept when the reduced vector is nonzero. Invertibility now gives both directions of \(J=B(J)\), and the choice of coefficient gives \(A\in J\).

Taking \(g=1_J\) proves the third condition, which gives the first condition with dimension one. \(\square\)

Thus searching for a larger finite-dimensional temporal module adds no existence criterion beyond this fixed-point language. The automaton obtained by coefficient reduction can still be large.

**A one-sided invariant need not extend to a regular fixed point.** In a separate example, consider words \(a^m b^n\). Delete one of each letter when both occur, kill words with just one letter type present, and fix the empty word. The singleton consisting of the empty word is a regular one-sided invariant. Every fixed-point set containing it must be precisely \(\{a^m b^m:m\ge0\}\), since all unequal counts eventually die. This language is nonregular, as the prefixes \(a^m\) have distinct accepting continuations. The example separates the two criteria for finite transductions in general. I do not know whether they differ for decimal reverse and add.

## A spatial dimension bound for a persistent witness

There is a lower bound on the matrix size of a recognizable eigenfunction through 196 which is independent of the ranks of the endpoint graphs. I use the zero extension to illegal words specified above. Suppose \(X(w,e)=uM_w b_e\) takes scalar or vector values over a field, with \(b_e\) a matrix in the vector case. Suppose also that \(X\) vanishes at every eventually free input and is nonzero at the first ten rows of the orbit, including the seed. Then the spatial dimension is **at least 17**. Without the zero extension it is at least 16.

Write \(w_t e_t\) for the folded word of \(T^t(196)\). For each pair \((t,k)\) below let \(u_i\) be the first \(k\) pair sums and \(v_i\) the remaining sums with the terminal attached. Use the indicated order.
\[
\begin{array}{rrrrrrrrr}
 (2,1)&(0,1)&(8,1)&(9,1)&(9,2)&(4,2)&(1,1)&(0,0)&(4,1)\\
 (5,1)&(5,2)&(6,1)&(6,2)&(8,2)&(9,3)&(3,1)&(2,2)&
\end{array}
\]
For every \(i<j\) the crossed word \(u_i v_j\) is illegal or reaches a free input. The [decimal verifier](survival_minor.py) checks all 136 cases directly. The two illegal cases pair the empty prefix with an even end or the single digit zero. The other 134 reach a free row within 15 additions. For example the first cross puts the outer sum 6 of 1675 before the center 9 of 196, giving the row of 393, which reaches the free row of 5214 after three additions.

For each column \(j\) choose a coordinate of \(X(u_jv_j)\) which is nonzero. Evaluating that coordinate of \(X(u_iv_j)\) gives a lower triangular matrix with nonzero diagonal. This matrix factors through the spatial row vectors \(uM_{u_i}\), proving the bound. Removing the row and column indexed by \((0,0)\) leaves a minor using only legal words. The argument applies to a deterministic reader for a regular invariant as well, since equal states cannot distinguish the accepted and rejected continuations.

A nonzero eigenvalue forces vanishing on the finite basin and propagates the nonzero anchor. For an invertible temporal system use its whole vector of basis values, which satisfies the same two conditions. In that case the bound concerns a **common spatial representation** for the vector and places no lower bound on the dimension of its temporal span. For a signed score which can be negative on the finite basin, the triangular zero argument does not apply.

The time-19 [exchange](EVENT_HISTOGRAM.md) gives a second constraint. For a scalar eigenfunction with \(\mathcal L f=\lambda f\) and \(\lambda>0\), use raw letter matrices \(A=M_4\), \(B=M_6\), prefix row \(l=uM_6 M_{10} M_4\) and terminal column \(r\) for the digit 2. Then
\[
                  lBAr=0,\qquad l[A,B]r=\lambda^{19} f(p(196)).
\]
The reversed order reads a row which is eventually free, and the original order reads the nineteenth iterate. Replacing the eigenvalue by the constant temporal matrix gives the corresponding vector identity in the invertible case.

## A rank test for the survival indicators

Write \(s_t=\mathcal L^t1\), where 1 is the indicator of legal rows. Let \(r_t\) be the rank of the full matrix
\[
                H_t[u,(v,e)]=s_t(uv,e)
\]
over all finite prefixes \(u\), suffixes \(v\) and ends \(e\). I use the Hankel rank across all widths. The span of the rows has dimension \(r_t\) and gives a linear representation of that dimension. Appending a letter to a prefix acts linearly on its row, since any relation among rows remains true on restricting the suffix to start with that letter. Reading the empty suffix with end \(e\) gives the terminal value.

**Theorem 2.** The following are equivalent.

* The ranks \(r_t\) are bounded along an infinite subsequence.
* The survival indicators stabilize after a finite time.
* There is a uniform upper bound on the finite first entry times into \(\mathcal D\), allowing some rows never to enter.

If there is no stabilization, for every positive integer \(r\),
\[
     \#\{t:r_t\le r\}\ \le\ 1+11\sum_{j=0}^{2r-1}19^j.
\]

**Proof.** A nonzero series of dimension \(d\) takes a nonzero value on some word with fewer than \(d\) pairs. Indeed the span of the prefix row vectors starts at dimension one and stops increasing forever on the first equality of successive spans. By length \(d-1\) the span is complete. Apply this to the difference of two distinct \(s_t\) of ranks at most \(r\), using a direct sum.

The indicators decrease pointwise. An equality between any two times forces equality between consecutive times, hence stabilization by applying \(\mathcal L\). Without stabilization the losses between successive selected times are disjoint. Each loss contains a distinct short row by the difference argument, which gives the bound. Stabilization directly implies bounded ranks. The difference \(s_t-s_{t+1}\) is exactly the indicator of a first free input at time \(t\), proving the last equivalence. \(\square\)

The [arbitrarily long finite survival construction](UNIVERSAL_TERMINATION.md#2-palindromes-with-arbitrarily-long-delays-before-another-hit) gives \(s_t\ne0\) at every time. Hence a bounded subsequence of these ranks would prove decimal existence by producing a nonempty stable survivor set. A proof for 196 by this method would also require showing that the stable set contains its row. If the ranks tend to infinity, survival of a particular seed is still possible.

Theorem 2 asks about the full survivor set. Theorem 1 permits any fixed-point subset containing the anchor. A low rank for the one-step transition, or for flattenings at a single width, implies neither hypothesis.

## Positive cones and one-sided propagation

**Proposition.** A regular \(J\) with \(A\in J\subseteq B(J)\) exists exactly when there is a spatial matrix product \(V\) with the following properties.

* Its starting vector lies in a finitely generated convex cone preserved by every letter. All terminal forms are nonnegative on that cone.
* \(V(A)>0\) and \(\mathcal L V\ge\lambda V\) on all legal rows for some \(\lambda>0\).

**Proof.** The positive support of such a product is regular. Two vectors in the relative interior of the same face of the cone each dominate a positive multiple of the other in the cone order. For example, if \(x,y\) are in that relative interior, then \(x-\epsilon y\) and \(y-\epsilon x\) remain in the face for small enough \(\epsilon>0\). Cone-preserving maps maintain this mutual domination. Every nonnegative terminal form therefore has the same zero test at the two vectors after any continuation. There are finitely many faces, so only finitely many possible continuation languages, and one may also intersect with legality. The inequality makes this support a one-sided invariant. Conversely \(1_J\) has an ordinary deterministic representation in the nonnegative orthant and works with \(\lambda=1\). \(\square\)

The positive semidefinite cone can have infinitely many faces. For example the rank-one matrices \(xx^\top\) give a different extreme ray for each line through \(x\). A lift to this cone therefore need not have the finite-face property. Also, taking the positive part of a signed score after the contraction need not yield a recognizable series.

## Two algebraic tests for a vector observable

Let \(X(p)\) be a finite column of recognizable real features with \(X(A)\ne0\). Put \(Y=\mathcal L X\) componentwise. Optionally include finitely many additional recognizable features \(Z\), for instance the coordinates used for a slack term. Let \(I\) consist of **all real polynomials in \((x,y,z)\) vanishing on every actual tuple \((X(p),Y(p),Z(p))\) for legal \(p\)**. Write \(\mathcal V_{\mathbb R}\) and \(\mathcal V_{\mathbb C}\) for the common zeros of \(I\) in the respective coordinate spaces. These are algebraic zero sets. The real one may contain points outside the Euclidean closure of the row data. Keeping extra coordinates can change the projection of a zero set, so the choice of \(Z\) is part of the test.

Consider
\[
               y=0\quad\Longrightarrow\quad x=0. \tag{C}
\]
On actual rows alone, this is the desired one-sided propagation. Either algebraic test below is sufficient. The passage from actual rows to all algebraic points is an additional hypothesis.

### Complex points

If (C) holds throughout \(\mathcal V_{\mathbb C}\), the [Hilbert Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV) applied to the complex ideal generated by \(I\) and the coordinates of \(y\) gives identities on rows
\[
               X_i^{m_i}=\sum_j P_{ij}(X,Y,Z)\,Y_j,\qquad m_i\ge1 .
\]
A finite-field reduction as in Theorem 1 preserves these identities and some nonzero coordinate at \(A\). Over the field a zero power forces the base to vanish. The predicate that the reduced \(X\) is nonzero is therefore a regular one-sided invariant. Conversely, given such an invariant take \(X=1_J\). The identity \(X=XY\) holds on rows, hence on the whole complex zero set. Thus **existence** of a certificate of this kind is equivalent to existence of a regular one-sided invariant. The reduced predicate may differ from the original support.

### Real points

Let \(v=x^\top x\) and \(V=X^\top X\). Then \(\mathcal L V=Y^\top Y\) because \(c^2=c\). For the **specified** tuple, (C) on \(\mathcal V_{\mathbb R}\) is equivalent to an identity on all legal rows
\[
        V^{2m}+\sum_i g_i^2= a^\top Y,\qquad m\ge1,          \tag{1}
\]
where the \(g_i\) and the vector \(a\) are polynomials in \((X,Y,Z)\). Indeed \(v\) vanishes at every real common zero of \(I\) and \(y\). Apply the [real Nullstellensatz, Theorem 8.1.2](https://homepages.cwi.nl/~monique/master_SDP_2016.pdf#page=157) to this enlarged ideal. Conversely the identity holds at all its real points because the difference of the two sides belongs to \(I\) before imposing \(y=0\). Nonnegativity of squares gives (C).

**A nonlinear transfer inequality.** Writing \(G=\sum_i g_i^2\), Lagrange's identity gives
\[
\begin{aligned}
 (1+\|a\|^2)\mathcal L V - V^{4m}
 &=\|Y\|^2+\sum_{i<j}(a_iY_j-a_jY_i)^2\\
 &\quad+2 V^{2m}G+G^2.
\end{aligned}                                                    \tag{2}
\]
Every term on the right is a sum of squares. Thus whenever \(V(p)>0\),
\[
              (\mathcal L V)(p)\ \ge\
                   \frac{V(p)^{4m}}{1+\|a(p)\|^2}>0 .
\]
The lower bound may vary with the row. A uniform multiplier is unnecessary. In the reverse direction, any polynomial sum-of-squares identity with the left side of (2) also forces (C) on the real zero set.

For an illustration of the difference between the tests, take the polynomial curve \(x=t,\ y=t(1+t^2)\) on the real line. The relation \(y^2-x^2=2t^4+t^6\) preserves positivity on real points. The complex point \(t=i\) has \(y=0\) and \(x\ne0\). This illustrates a difference for a given tuple and gives no separation theorem about decimal survivor sets.

### The scalar case with one square of slack

A simple finite-field test still applies to some real positive identities. Suppose \(f,h\) have rational matrix representations, \(f(A)\ne0\), and
\[
             (\mathcal L f)^2=\lambda f^2+h^2
\]
with a positive rational \(\lambda\). Then a regular one-sided invariant through \(A\) exists.

To see this, write \(\lambda=dq^2\) with \(d\) positive squarefree and \(q\) rational. Choose a prime \(p\) avoiding all denominators, the numerator of \(f(A)\), and the prime factors of \(2d\) and of the numerator of \(q\), such that \(-d\) is a nonsquare. Over this field \(\mathcal L f=0\) implies \(f=0\). As before, the finite reader accepting \(f\ne0\) gives the invariant.

Such a prime can avoid any finite list. Choose a positive integer \(b>1\) congruent to \(-1\) modulo the product of \(8d\) and all the listed primes. The [Jacobi reciprocity laws](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html) give \((-1/b)=-1\), \((2/b)=1\), and \((l/b)=1\) for every odd prime \(l\) dividing \(d\), since \((b/l)=(-1/l)\) cancels the reciprocity sign. Thus \((-d/b)=-1\), and at least one prime factor of \(b\) works.

## A finite search at fixed degree

For a chosen \(X,Z\), fix \(m\) in (1) and a degree \(k\). Let \(b_k\) list the monomials through degree \(k\) on the joint tuple. Write \(a=C b_k\) and \(G=b_k^\top Q b_k\) with \(Q\succeq0\). Identity (1) is linear in \(C,Q\) because \(X\) is fixed. Each entry of \(Y b_k^\top\), \(b_k b_k^\top\) and \(V^{2m}\) is a recognizable scalar series. Form their joint representation and span all word evaluations by closing the terminal columns under the pair matrices as in the [all-width test](TENSOR_TRANSFER.md#an-all-width-identity). Requiring the identity on a basis suffices. No enumeration of candidate decimal widths is required.

A way to disprove this particular degree choice is to find finitely many legal rows with signed weights \(\omega_p\) such that
\[
       \sum_p\omega_p Y b_k^\top=0,\qquad
       \sum_p\omega_p b_k b_k^\top\succeq0,\qquad
       \sum_p\omega_p V^{2m}>0.
\]
Summing (1) against those weights then gives a positive left side, since the trace pairing of two positive semidefinite matrices is nonnegative, and a zero right side. This is a sufficient obstruction. A failed numerical search alone would give no such obstruction.

I would first test a new rule on actual rows where \(Y=0\). A single such row with \(X\ne0\) rules it out at every degree. For example the [uncorrected three-step observable](SINGULAR_196.md) is positive three additions before a first free input and vanishes at the successor, so it cannot serve as \(X\) by itself. Raising its polynomial degree leaves this failure intact. A new vector has to change which rows have value zero. If that succeeds, the identity (1) offers a test that does not require a finite-dimensional space of time iterates.
