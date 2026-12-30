# Invariant subspaces of the folded carry algebra

[Transfer inequality](TENSOR_TRANSFER.md) · [One-step asymmetry](TENSOR_ENERGY.md) · [Decimal normalization](../formal/Continuum/Columns.lean)

I obtain different algebras according to whether I keep the emitted mirror sums. Counting the carries gives a four-dimensional representation which is irreducible for a generic counting parameter, yet its boundary value cannot certify survival from **any** seed. Retaining the emitted sums gives an exact linear representation of the decimal transition of dimension **27**, or **28** if I discard free inputs. These dimensions refer to the rank across spatial cuts of a single labeled transition over all widths. The time evolution of the orbit of 196 remains open.

I use rational coefficients, allowing field extensions when evaluating a parameter. All the arguments below are algebraic. The subspaces concern the action of successive digit pairs as I move toward the center. Invariance under an entire reverse-and-add step is a separate condition.

## 1. The folded counting matrices

For a positive integer of width \(L\), write \(p_i\) for the sum of opposite digits and number the positions from the units end. Let \(F(p)\) be the next full row of sums. A legal row is symmetric, with entries in \(0,\ldots,18\), a positive first sum and an even single central sum when present. Each such row can be realized by splitting every pair into two digits with the larger digit toward the leading end. A free row has all sums below 10. The [survival theorem](../formal/Continuum/Settlement.lean) reduces avoidance of every positive-time palindrome to avoiding free input rows at all times.

Write \(u=(1,1)^\top\), with \(e_0,e_1\) the coordinate columns. The matrix of a raw sum \(s\) has row index the incoming bit, column index the outgoing bit and weight \(z\) on an outgoing one. Thus
\[
 E_s=\begin{cases}
 u e_0^\top & 0\le s\le8,\\
 \operatorname{diag}(1,z)&s=9,\\
 z u e_1^\top &10\le s\le18.
 \end{cases}
\]

In a full product \(E(p)=E_{p_0}\cdots E_{p_{L-1}}\), peeling off an outer pair leaves a matrix \(X\) on which the pair acts by \(X\mapsto E_s X E_s\). The initial middle is \(I\) at even width and \(E_{2d}\) for a single central digit \(d\). Stacking the entries of \(X\) in row order as a **column** gives \(B_s=E_s\otimes E_s^\top\) on \(V=\mathbb F^2\otimes\mathbb F^2\). I label the basis by \(00,01,10,11\).

Put
\[
 D=B_9=\operatorname{diag}(1,z,z,z^2),\quad
 g_i=u\otimes e_i,\qquad f_i=e_i^\top\otimes u^\top.
\]
The two reset matrices are \(R_i=B_{10i}=z^{2i}g_i f_i\) for \(i=0,1\). The reset at 0 and the reset at 10 are both singular even for invertible \(z\).

### Generic parameter

For \(z\ne0,1\), including the indeterminate over \(\mathbb Q(z)\), the algebra is \(M_4(\mathbb F)\). Indeed \(D^aR_iD^b\) with \(a,b\in\{0,1\}\) span all matrix units with rows \((*,i)\) and columns \((i,*)\). The two column factors are independent since their two supported coordinates scale in the ratio \(1:z\), and the same holds for the row factors. These units connect an arbitrary source \((i,j)\) to an arbitrary target \((k,l)\) through \((l,i)\). Hence the only common invariant subspaces are zero and \(V\).

### Two exceptional parameters

At \(z=1\), set \(C=u\otimes\mathbb F^2\) and \(K=\mathbb F^2\otimes\ker u^\top\). Since \(f_i g_j=1\), the products \(R_i R_j=g_i f_j\) span all maps killing \(K\) with image in \(C\). The unital algebra \(\mathcal A_1\) consists of this space plus the scalar identity. A subspace \(U\) is invariant precisely when
\[
                  U\subseteq K\qquad\text{or}\qquad C\subseteq U.
\]
Indeed any vector outside \(K\) can be sent to every member of \(C\).

At \(z=0\) only \(D\) and \(R_0\) survive. The first projects onto \(00\), and \(D^a R_0 D^b\) with \(a,b\in\{0,1\}\) span the four units with rows \(00,10\) and columns \(00,01\). The same invariant subspace description holds with \(C=\operatorname{span}(00,10)\) and \(K=\operatorname{span}(10,11)\).

### Dual numbers and the first carry moment

Let \(R=\mathbb Q[\epsilon]/(\epsilon^2)\) and substitute \(z=1+\epsilon\). Then \(z^N=1+N\epsilon\). The algebra over \(R\) contains the constant copy of \(\mathcal A_1\), because \(z^2\) is a unit, and its remaining generator is
\[
                  D=I+\epsilon N,\qquad N=\operatorname{diag}(0,1,1,2).
\]
Here \(N\) denotes a matrix. Write \(V=\mathbb Q^4\). For any invariant \(R\)-submodule \(M\subset V+\epsilon V\), let \(P\) be its reduction modulo \(\epsilon\) and \(Q=\{v:\epsilon v\in M\}\). The complete description is
\[
 \begin{gathered}
 P\subseteq Q,\quad P,Q\ \mathcal A_1\text{-invariant},\quad NP\subseteq Q,\\
 M=\{p+\epsilon q:p\in P,\ q+Q=\theta(p)\},\qquad
 \theta:P\longrightarrow V/Q\ \mathcal A_1\text{-linear}.
 \end{gathered}
\]
Multiplication by \(\epsilon\) gives the inclusion \(P\subseteq Q\). Lifting \(p\) into \(M\) determines \(q\) modulo \(Q\), giving \(\theta\). Stability under the constant algebra gives linearity over \(\mathcal A_1\), and applying \(D-I\) gives the remaining condition. Conversely these conditions ensure stability under each generator and under scalar multiplication.

There is no nonzero proper free invariant \(R\)-submodule. In a free module the kernel of multiplication by \(\epsilon\) equals its image, requiring \(P=Q\). For \(P\subseteq K\) and \(k=(1,-1)^\top\),
\[
              (I\otimes u^\top)N(x\otimes k)=-x.
\]
Hence no nonzero such \(P\) is stable under \(N\). For \(P\supseteq C\) one has \(C+NC=V\), since \(N(u\otimes e_j)=e_1\otimes e_j+j u\otimes e_j\). This forces \(P=V\).

## 2. Why the complete counting product cannot suffice

Let \(b\) be a vector readout depending only on the width and the full polynomial matrix \(E(p)\), with arbitrary dependence on those two arguments. Suppose it vanishes on free rows and satisfies
\[
                  b(p)\ne0\ \Longrightarrow\ b(F(p))\ne0
\]
on every legal row. **Then \(b\) vanishes everywhere.**

To see this, take an outer sum at least 10 and let \(n\) count outgoing carries including overflow, starting with incoming carry zero. Both ends reset to one, so both starting bits produce the same carries and \(E(p)=z^n u e_1^\top\). I can realize this entire matrix at the same width on a row reaching a free input in at most two additions.

* If the width is odd or \(n\) is even, place \(n\) copies of 10 symmetrically with high ends, filling all other entries with zero. At odd width put 10 at the center exactly when \(n\) is odd. At width one use 10 alone. All emitted digits are zero or one, so the successor is free.
* Suppose the width is \(2m\) and \(n\) is odd. There are at least two high ends. A zero carry requires a reset below 9 somewhere, since the first column carries, and its reflected reset also emits zero. Hence \(3\le n\le2m-3\). Put \(h=(n-1)/2\) and \(l=m-h-1\), both positive. Use the half-word of \(h\) entries equal to 10, one 9 and \(l\) zeros, followed by its reflection. Exactly one of the two 9s carries. The first 9 emits zero and the following zero emits one. The reflected 9 emits nine and the next 10 emits zero. On growth the nine pairs with that one, so the new sums lie in \(\{0,1,2,10\}\) and the outer sum is one. The next addition stays at the same width and emits digits at most three, giving a free row.

The propagation condition forces zero on every such substitute and hence on every input with high outer sum. Each positive orbit increases without bound and therefore grows in width infinitely often. A growth requires an outer sum of at least 9. When it is 9 the new outer sum is 10. Each orbit thus encounters a high outer sum, proving the claim.

This covers specializations and derivatives of \(E(p)\) of every order. It does not cover the individual prefix products or a matrix on the uncontracted half with a separately recorded middle. Even the full ordered sequence of the three raw letter types gives identical data for 196 and 150, whose sums are \((7,18,7)\) and \((1,10,1)\). The latter gives \(150\to201\to303\). This last example concerns the initial anchor alone.

## 3. Retaining the emitted sums

I now use **row** states and read from the exterior toward the center. A letter \((s,q)\) specifies the input mirror sum and the output mirror sum at the same distance from the outside. A terminal column specifies the input end and the remaining output. The end is either even or a single central digit. A growth from an odd input also emits one final pair, which I include with the output end.

Write \(a\) for the low incoming bit and \(b\) for the high outgoing bit. The current letter tries a high incoming bit \(e\) and requires
\[
 s+a=10f+l,\qquad s+e=10b+r,
 \qquad 0\le l,r\le9.
\]
On a stay S, \(q=l+r\) and the new state is \((f,e)\). On a growth G the pending high digit \(h\) gives \(q=l+h\) and the new state is \((f,e,r)\). The initial states are \((0,0)\) and \((0,1,1)\), respectively. The leading one on G is the first pending digit.

At an even end require \(a=b\). The output end is even on S and the central digit \(h\) on G. For central input digit \(d\), require \(2d+a=10b+y\) for a digit \(y\). S ends with central digit \(y\), and G emits the last pair sum \(y+h\) and ends even. At the initial position exclude a zero first sum and allow a single digit only when positive. These rules identify the two scans with one chain of decimal carries, which is unique since its low initial bit is zero. The product with the terminal column is therefore the indicator of the labeled arithmetic relation.

### The four stay states

Denote the row basis by \(S_{ab}\). For \(s=10i+d\) with \(0\le d\le8\), require \(b=i\). A letter sends
\[
              S_{ai}\longmapsto S_{ie}
              \quad\text{when } q=2d+a+e.
\]
For \(s=9\) it fixes \(S_{ab}\) if \(q=18-9(a+b)\). All unmatched states go to zero. Each letter acts by a partial permutation, and \((9,18)\) projects onto \(S_{00}\). With \(d=0\) every edge \((a,i)\to(i,e)\) is available, so any state can reach any other in two edges. Choose a path from a given source to \(S_{00}\), project there, then follow a path to a given target. Injectivity on the domain ensures that this product is a single matrix unit. The algebra is \(M_4\).

### The 22 growth states

Let \(G_{abh}\) denote the 40 formal row states, and put
\[
 P_{i,d}=G_{i,0,d}+G_{i,1,d+1}\quad (0\le d\le8),
 \qquad J_{a,b}=G_{a,b,9-9b}.
\]
For \(s=10i+d\) the two possible choices of \(e\) give
\[
       G_{abh}\longmapsto P_{i,d}
       \quad\text{if } b=i,\quad q=a+d+h.
\]
For \(s=9\) one must take \(e=b\), giving
\[
       G_{abh}\longmapsto J_{a,b}
       \quad\text{if } q=9-9a+h.
\]
Again all unmatched states go to zero. The 18 vectors \(P\) and four vectors \(J\) have disjoint supports and span a space \(W\) of dimension 22. Every nonempty product lands in \(W\).

For each prescribed source \(G_{abh}\), the product of the two letters below kills every other source and sends the prescribed one to \(P_{b,0}\).
\[
                 (9,9-9a+h),\qquad (10b,a+9-9b).
\]
Indeed the first letter retains the two bits and replaces the pending digit by \(9-9b\). The second forces first \(b\), then \(a\), and the first output sum now determines the original \(h\). From \(P_{b,0}\) the letter \((10i+d,b+d+i)\) reaches \(P_{i,d}\), selecting just the term with second bit \(i\). From there \((9,9-9i+d+j)\) reaches \(J_{i,j}\).

Consequently the linear span of nonempty products consists of **all** linear maps from the 40 formal states into \(W\). Its common invariant row subspaces are zero and all superspaces of \(W\), since an arbitrary nonzero vector can be sent anywhere in \(W\). The restriction to \(W\) is the full matrix algebra \(M_{22}\). In particular 22 dimensions suffice after just one pair, even with the high carry and the pending digit coupled.

## 4. Exact ranks with the physical boundaries

Consider the matrix whose rows are finite prefixes of pair letters, including the empty prefix. Columns are continuations of pair letters followed by a terminal specification. Entries are the arithmetic relation indicators, extended by zero on illegal inputs. Its rank is the Hankel rank for this choice of alphabet and terminal columns. A linear representation factors the matrix through its state space, and the bound is attained if prefixes span that space and continuations distinguish every nonzero vector. These tests use arbitrary finite widths together.

**Unrestricted transition.** Use one initial state, the four S states and the 22 G states in \(W\). After the first letter the initial state disappears. On the first letter apply the required positivity test and take the sum of both branch images. For the empty half use the one-digit rule. This gives the upper bound 27.

The first letter \((1,2)\) reaches pure \(S_{00}\) and \((10,1)\) reaches pure \(P_{1,0}\). Both are legal exterior letters. The matrix units above give reachability of both spaces separately. An even input end with even output isolates S, with a nonzero value on \(S_{00}\). An even input end with output central digit zero isolates G, with a nonzero value on \(P_{0,0}\). Prepending products to these end tests separates each of the two spaces.

For independence of the initial state, suppose a linear combination of the start and the two interior spaces is invisible to all continuations. Test only G with the two-letter source selections above, followed by a path to \(P_{0,0}\) and the indicated even-to-odd end. Their first input sum is 9, so the initial positivity test does not affect any of them. These tests force the sum of the G interior vector and the start coefficient times \(G_{0,1,1}\) to vanish. But \(G_{0,1,1}\notin W\), since its coefficient in \(W\) must equal that of \(G_{0,0,0}\). The start coefficient and the G vector both vanish. The S tests then force the remaining vector to vanish. This proves rank **27**.

**Transition killed at free inputs.** Subtract the relation on free inputs from the unrestricted one. It needs one further state after the same initial legality test. At each pair require \(s\le9,\ q=2s\). The even end stays even, and a central digit \(d\le4\) gives output central digit \(2d\). The single-digit case again requires a positive input. The new terminal values have the opposite sign so that each free path cancels. This gives dimension 28.

The first letter \((1,3)\) reaches pure \(S_{01}\), since the free relation requires output 2. The stay units therefore reach the four pure S states. Subtracting the \(S_{00}\) part from the state reached by \((1,2)\) gives the extra state. The G reachability and separation arguments remain unchanged. To see the S coordinates without the extra term, send any selected S source to \(S_{00}\) by a matrix unit and append the loop
\[
 S_{00}\xrightarrow{(0,1)} S_{01}
       \xrightarrow{(10,0)} S_{10}
       \xrightarrow{(0,1)} S_{00}.
\]
The loop kills the free term and the even-to-even end selects S. The extra state alone has a nonzero even-to-even terminal value. This proves rank **28**.

## 5. Implication for the observable

For the [quadratic transfer identity](TENSOR_TRANSFER.md#an-all-width-identity), assume the features of the row and the slack have internal dimensions \(r\) and \(s\) on the raw folded alphabet. Taking two copies of each feature representation gives dimensions \(r^2\) and \(s^2\). Contract the killed relation with the output feature square and sum over its output letters and ends. Uniqueness of the decimal chain gives the required pullback. The two input terms can each use a two-state legality test, so an upper bound for the dimension of the residual is
\[
                  28r^2+2r^2+2s^2=30r^2+2s^2.
\]

This contraction assumes that any further features are already represented on the raw rows. If a feature reads the hidden carry bits on the current path, it needs a separate argument before the two alternatives inside a \(P_{i,d}\) can be merged. Likewise the rank of a scalar contraction can be smaller than that of the full relation. Irreducibility in the spatial direction gives no time-invariant witness by itself. I have not established the required positive inequality on the orbit of 196.
