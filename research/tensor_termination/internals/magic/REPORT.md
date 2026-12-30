# What the alternating moments of matrix powers determine

I used the normal magic squares of order four to compare rational similarity, agreement of the alternating moments of every positive matrix power, and simultaneous relabelling of the four indices with an optional transpose. Each square contains precisely the integers from 1 to 16.

For an oriented square the three tests give **140, 206 and 296 classes**, respectively. The first two partitions are incomparable. I can recover the second partition from four integers measured on the first two powers and the third from one signed histogram that keeps the same permutation across three observations. These are finite classification results. I give a separate construction of complete alternating normal magic squares in every order divisible by four.

## Two indices for the moments

For a matrix \(X\) with common row and column sum \(z\), write \(s_\sigma(X)=\sum_i X_{i,\sigma(i)}-z\). I use the signed multiplicities of these values, including cancellations, and their moments

\[
H_X(v)=\sum_{\sigma:s_\sigma(X)=v}\operatorname{sgn}(\sigma),
\qquad
F_k(X)=\sum_v H_X(v)v^k.
\]

The generating function is \(\sum_v H_X(v)e^{tv}=e^{-zt}\det[e^{tX_{ij}}]\), where exponentiation inside the determinant acts on each entry separately. Multiplying by \(e^{zt}\) gives the exponential generating function for [Takemura's alternating power differences](https://arxiv.org/abs/2512.18169). Centering preserves the first nonzero degree \(m_1\) and its value. Equal signed histograms are equivalent to equal moments of every degree, since the Vandermonde matrix on the union of the two finite supports is invertible. I write \(m_1=\infty\) for an empty signed histogram.

The index \(r\) in \(F_k(M^r)\) counts ordinary matrix multiplications starting from the identity. Here the line sum is \(34^r\), so recovering the original moments from the centered ones involves the same shift for every matrix under comparison. The diagonals of a power need not sum to \(34^r\).

## The centered operator

Let \(u=(1,1,1,1)^T\), \(P=uu^T/4\), \(B=M-34P\) and \(A=B|_{u^\perp}\). The row and column equations give \(BP=PB=0\), hence \(M^r=34^rP+B^r\) for \(r\ge1\). Since the main diagonal sums to 34, \(\operatorname{tr} A=0\). Consequently

\[
a=\tfrac12(\operatorname{tr}M^2-34^2),\qquad
d=\det(M)/34,\qquad
\chi_A(x)=x^3-ax-d,\qquad A^3=aA+dI.
\]

For every orientation in this census the discriminant \(4a^3-27d^2\) vanishes exactly when \(a=d=0\). In the other cases the roots are distinct. The checker finds a nonzero minor of size two of \(B\) in every case, so the nilpotent cases have a single Jordan block of size three. Thus every \(A\) is cyclic and **\((a,d)\) classifies rational similarity**. Equivalently one can observe all power traces, since the first two informative ones recover \(2a\) and \(3d\) after subtracting the uniform component. As background, [Loly and coauthors](https://www.sciencedirect.com/science/article/pii/S0024379508005338) study magic square spectra and [Loly, Cameron and Rogers](https://arxiv.org/abs/1712.03393) study eventual constancy under powering.

If the entries of \(M/34\) are transition probabilities, exact uniformity from every starting state at a common finite time requires \(B^r=0\). It occurs at time three for the 192 nilpotent orientations, of which 64 belong to eight dihedral classes in which every orientation is nilpotent. In another 32 dihedral classes the choice of orientation decides whether exact uniformity occurs.

### Why the first two possible degrees are three and four

Put \(C=(I-P)(B_{ij}^2)_{ij}(I-P)|_{u^\perp}\). In an orthonormal basis adapted to \(u\) and \(u^\perp\), the entrywise exponential of \(B\) has upper left entry \(4+O(t^2)\), off-diagonal blocks of order at least two, and lower block \(tA+t^2C/2+O(t^3)\). Taking its determinant gives

\[
F_3(M)=24d,\qquad
F_4(M)=48\operatorname{tr}((A^2-aI)C).
\]

Indeed, an off-diagonal contribution uses both off-diagonal blocks and two lower-block entries. Through degree four only the upper left entry times the lower determinant contributes, and \(\operatorname{adj}(A)=A^2-aI\). The cubic formula also applies to every ordinary power, giving \(F_3(M^r)=24d^r\).

For \(d=0\) the adjugate has rank one, with image \(\ker A\) and kernel \(\operatorname{im} A\). Thus \(F_4=0\) exactly when \(C(\ker A)\subseteq\operatorname{im} A\). In this census the condition already implies cancellation at every degree, by a check of all 24 signed permutation sums. This last implication uses the normal order-four restriction.


## First appearance for every positive power

The 880 initial classes reproduce [Takemura's order-four census and squared examples](https://arxiv.org/html/2601.06131v1), including 240, 624 and 16 squares of degree three, four and infinity. Sections 11 and 12 of that paper motivate extending the calculation to arbitrary powers.

| Oriented matrices | Condition | At \(r=1\) | At \(r=2\) | At \(r\ge3\) |
| ---: | --- | ---: | ---: | --- |
| 1,920 | \(d\ne0\) | 3 | 3 | 3 |
| 4,800 | \(d=0,\ aF_4(M)\ne0\) | 4 | 4 | 4 |
| 192 | \(a=d=0\) | 4 | 6 | \(\infty\) |
| 128 | Complete alternating | \(\infty\) | 4 | \(\infty\) for odd \(r\), 4 for even \(r\) |

The first two columns of degrees come from exact signed counts. For \(d=0\), Cayley-Hamilton gives \(B^{2j+1}=a^jB\) and \(B^{2j+2}=a^jB^2\) for \(j\ge0\), taking the zeroth power of a scalar as one. Thus either initial histogram at powers one and two propagates by scaling each support point by \(a^j\). In the nilpotent case \(B^2=xy^T\) has rank one with distinct rows and distinct columns. In the expansion of \(\det[e^{t x_i y_j}]\), equal exponents in two selected columns give equal directions and vanish. The least total degree uses \(0,1,2,3\), with nonzero coefficient \(\Delta(x)\Delta(y)/(0!1!2!3!)\), explaining degree six.

The four complete alternating rows below each account for four dihedral classes. In the last column I use the first nonzero value at the square. The corresponding value at \(M^{2j+2}\) is this number times \(a^{4j}\).

| \(a\) | \(\operatorname{tr}(M^2)\) | \(F_4(M^2)\) |
| ---: | ---: | ---: |
| -92 | 972 | -429023232 |
| -8 | 1140 | -16515072 |
| 40 | 1236 | -294912000 |
| 100 | 1356 | 230400000 |

## Recovering the observations at every power

For these 7,040 matrices the following four integers form a complete test for equality of all alternating moments at all positive powers.

\[
\left(F_3(M),F_6(M),F_5(M^2),F_6(M^2)\right).
\]

**Proof by finite classification.** Retain the same permutation in the three coordinates of the joint signed histogram

\[
J_M=\sum_\sigma\operatorname{sgn}(\sigma)\,
\delta_{(s_\sigma(M),\,s_\sigma(M^2),\,\#\operatorname{Fix}(\sigma)-1)}.
\]

Cayley-Hamilton expresses every \(B^r\) as \(\alpha B+\beta B^2+\gamma(I-P)\) with coefficients computed from \(r,a,d\). Hence applying the linear form \((\alpha,\beta,\gamma)\) to the locations in \(J_M\) and adding coincident weights gives \(H_{M^r}\). For \(d\ne0\) I use \((a,d,J_M)\) as a sufficient test. For \(d=0\) I retain \(|a|, H_M,H_{M^2}\), and copies of the two histograms reflected about zero if \(a<0\), unchanged otherwise. These determine both parities of the scaling exponent \(j\).

Grouping first by the four displayed integers, the checker finds exactly one pair \((H_M,H_{M^2})\) per group and exactly one sufficient test result per such pair. This proves sufficiency for unbounded \(r\). Necessity follows by reading the four integers from the sequence. Among the eight coordinates \(F_k(M^r)\) with \(3\le k\le6,\ r=1,2\), no subset of size three suffices. The only other working subset of size four replaces \(F_3(M)\) by \(F_5(M)\). I make no minimality claim for arbitrary functions of the entries.

### How much information a common permutation adds

Write \(R\) for the permutation matrix reversing the four coordinates. Transposition preserves the observations by inverting each permutation. Simultaneous permutation of rows and columns conjugates each permutation and preserves the number of fixed points. Thus \(J_M\) is constant under both operations. The checker finds 296 different joint histograms and 296 canonical matrices under this equivalence, so the converse holds on this list. Some simultaneous relabellings move a diagonal off a magic line. Canonicalization allows every relabelling in the ambient matrix space and compares the resulting representatives.

With the matrix considered up to dihedral symmetry, I retain the unordered pair of observations for \(M\) and \(MR\). The other six orientations add no information, since simultaneous reversal and transpose account for four orientations on either side. For a single observation of \(M\) by permutation sums alone the two sides already agree, because reversal of four columns is even.

| Observation | Oriented classes | Classes of unordered pairs |
| --- | ---: | ---: |
| First degree and absolute first value | 51 | 51 |
| First degree and signed first value | 71 | 71 |
| Signed histogram | 99 | 99 |
| Even and odd histograms kept separately | 100 | 100 |
| Rational similarity | 140 | 100 |
| All alternating moments of all positive powers | 206 | 156 |
| Signed histogram of sum and fixed point count | 248 | 172 |
| Joint signed sums at powers one and two | 294 | 216 |
| Joint signed sums with fixed point count | 296 | 220 |

The 220 classes also coincide with the orbits generated by dihedral operations and simultaneous relabellings commuting with \(R\). Each such relabelling preserves both joint signatures up to ordering. The centralizer of \(R\) has eight elements, obtained by swapping its two pairs and independently reversing each pair. Adding a one-sided reversal and transposition gives 32 distinct cell permutations, since simultaneous reversal is already in the centralizer. The action is free on distinct entries, so there are \(7040/32=220\) orbits. Equality of counts proves the assertion.


### Counterexamples

Exactly 12 of the 206 classes observed through powers contain two rational similarity classes. Each ambiguity exchanges \(a\) and \(-a\) at \(d=0\), changing a real pair of nonzero eigenvalues into an imaginary pair. The other 194 classes each determine one similarity class. In the unordered comparison 12 of 156 classes extend over three different pairs of similarity classes.

One oriented example is
\[
M=\begin{pmatrix}
1&6&15&12\\16&11&2&5\\4&7&14&9\\13&10&3&8
\end{pmatrix}.
\]
Here \(a(M)=16\) and \(a(MR)=-16\). Both give the four integers \((0,19845120,0,-38252052480)\), so every power agrees in every alternating moment. Conversely,
\[
X=\begin{pmatrix}
1&7&14&12\\16&10&3&5\\4&6&15&9\\13&11&2&8
\end{pmatrix},\qquad
Y=\begin{pmatrix}
1&6&16&11\\12&15&5&2\\7&4&10&13\\14&9&3&8
\end{pmatrix}
\]
both have \((a,d)=(32,0)\), but \(F_4(X)=79872\) and \(F_4(Y)=370176\). Their reflected partners also agree in similarity. The data file also gives distinct dihedral classes 32 and 46 with the same unordered pair of moment sequences and different pairs of similarity classes.

## Constructing complete alternating squares

For order four take rows \((x,y,17-y,17-x)\) and require two rows with a common \(x+y\), the other two with a common \(x-y\). Impose the normality and magic equations. These conditions suffice algebraically. After scaling the row of the entrywise exponential by \(e^{-tx}\) it becomes

\[
(1,U,V,UV),\qquad U=e^{t(y-x)},\qquad V=e^{t(17-y-x)}.
\]

Two rows have the same \(V_0\) and the other two have the same \(U_0\). The nonzero coefficient vector of \((U-U_0)(V-V_0)\) annihilates all four rows for every \(t\). This proves cancellation at every degree. Conversely, generating disjoint row pairs with these equalities, permuting the rows and checking the line sums gives 64 oriented squares. Their dihedral images are exactly the 128 complete alternating orientations in the independent census. Thus the rule constructs all 16 classes, with finite enumeration used in the converse.

### Every order \(4k\)

Choose a complete alternating normal square \(M\) of order four. Let \(N\) contain \(1,\ldots,k^2\) once each with row sums \(k(k^2+1)/2\). For even \(k\), place complementary pairs consecutively in each row. For odd \(k\) use
\[
N_{ab}=1+k((a+b)\bmod k)+((a+2b)\bmod k),
\qquad 0\le a,b<k.
\]
The two residues determine \(a,b\) by subtraction, and each runs through every residue in a row. Put \(N_i=N\) for the first two outer rows and \(N_i=k^2+1-N\) entrywise for the other two. Define
\[
W_{(i,a),(j,b)}=k^2(M_{ij}-1)+(N_i)_{ab}.
\]

Each block fills a disjoint interval of \(k^2\) integers. Each row, column and long diagonal receives \(30k^3\) from the outer square. Each row receives another \(2k(k^2+1)\) from the offsets. In a column or on either long diagonal the first two outer rows pair with the last two by complementation, giving the same addition. The sum is therefore \(2k(16k^2+1)\), as required.

For each fixed real \(t\), take any nonzero vector in the kernel of \([e^{tk^2 M_{ij}}]\). Place its four coordinates in the four columns of \(W\) with one fixed inner index \(b\), setting the other coefficients to zero. In the corresponding entrywise exponential the extra factor \(e^{t((N_i)_{ab}-k^2)}\) is independent of \(j\), so the column combination vanishes. This proves complete alternation in all orders \(4k\), leaving other orders open here. The checker verifies the line sums through \(k=10\) and all \(8!\) signed sums at order eight.

## Replay and scope

Run `python -B magic/check.py` from the parent directory to recompute and compare [results.json](results.json) and [census.tsv](census.tsv) without writing. The optional `--write` flag regenerates them. In the JSON file the eight moment coordinates are indexed from zero in increasing degree for the first power, followed by the same degrees for the second. The table numbers the lexicographically sorted representatives locally. The first field after the number lists the entries by rows, \(b\) denotes \(a(MR)\), and the numbered class labels are comparable within each observation and its mirror.

For the enumeration I put the smallest corner at upper left and the smaller adjacent corner at upper right. The top and bottom rows together with the outer columns count the corners twice and omit the central four cells. Comparing with the total sum shows that those two groups have equal sums. The diagonals therefore force each group to sum to 34. Writing the entries in row order from \(a\) to \(p\), I choose the first row, then \(m,n\), giving \(p=b+c-m,\ o=a+d-n\). Once \(f\) is chosen, the main diagonal and third column give \(g=a+f+p-c-o\), and the middle columns determine \(j,k\). Choosing \(e\) fixes all remaining entries. Trying every unused value at each choice and testing the resulting squares covers the entire list.

The finite implications depend on this enumeration. The formulas for the operator, the sufficient test for equality through all positive powers, and the higher-order construction have independent algebraic proofs.
