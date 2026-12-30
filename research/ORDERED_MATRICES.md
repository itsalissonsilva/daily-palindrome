# Ordered matrix scores through 196

[Crossed words](ordered_matrices.py) · [Convex certificate](matrix_cone.py) · [Nonvanishing minors](MATRIX_MINOR.md) · [Insertion constraints](MONOID_INSERTIONS.md)

I looked for a positive score on the folded row of 196 whose positive set is forward invariant and contains no free row. This forces every actual iterate to score strictly above zero and every eventually free row to score at most zero. Throughout the first three tests I use the same score at every time, with no separate survival test. The fourth test also works with a time-dependent score and a preliminary check of the first three inputs.

## A signed score needs at least three dimensions

Consider the ordinary sums \(s_i\) followed by the end \(e\) and write
\[
                H(w)=\ell M_{s_1}\cdots M_{s_m} b_e
\]
over the reals. An additive constant can be included as an extra coordinate. A cut of the true orbit word at time \(t\) after \(j\) ordinary sums gives \(u_i v_i\). Use the following ten \((t,j)\) pairs.
\[
 (3,1),(2,1),(4,2),(1,1),(9,2),(5,1),(6,1),(8,2),(3,2),(12,2).
\]
All 90 off-diagonal words \(u_i v_j\) reach free inputs within twenty additions. The [checker](ordered_matrices.py) realizes them by ordinary decimal integers and verifies the additions. Thus the suffix vectors \(x_i\) admit linear forms \(f_i\) with \(f_i(x_i)>0\) and \(f_i(x_j)\le0\) for \(j\ne i\).

In a plane the vectors must lie on distinct rays. In circular order, if the two gaps adjacent to one ray sum to less than \(\pi\), that vector is in the positive cone of its two neighbors, which its own linear form forbids. Summing the gap inequalities gives \(n\pi\le4\pi\). Even five such vectors are impossible in dimension at most two. This proves a lower bound of three for the signed case. The stronger [bounds 30 and 42](MATRIX_MINOR.md) require zeros on the terminating rows.

## Every ordinary letter has rank at least two

For a block \(B\), use three true words \(u_i B v_i\) such that for each pair at least one of \(u_i B v_j,u_j B v_i\) eventually becomes free. Rank zero of \(M_B\) immediately contradicts positivity. Rank one factors the crossed score as \(p_i q_j\). Positivity on the diagonal gives the same nonzero sign for \(p_i,q_i\), and a rejected crossing forces opposite signs at the two indices. Three indices cannot have pairwise opposite signs.

The checker locates these triples at times 0 through 69 for all nineteen ordinary sums and for the products
\[
     M_{10}M_6,\quad M_6M_{14},\quad M_4^2,\quad M_{13}M_9,\quad M_4M_7.
\]
The same test works on twelve individual [complete event labels](SIGNATURE_ALGEBRA.md#the-hypotheses). Each crossing used for this last result is checked against the seven fields after the splice. In the raw test an initial sum uses the same matrix as an interior occurrence. The complete-event test keeps the first flag distinct.

A separate restriction follows from the eighteen inputs with one pair of sum \(s=1,\ldots,18\) and central digit 9. The one with \(s=7\) has the row of 196. Each of the other seventeen reaches a free input within sixteen additions. Hence a nonvanishing witness on this slice cannot be polynomial of degree at most 16 in \(s\), by interpolation. Even a signed score cannot be convex across sums 6, 7, 8, since both endpoints have nonpositive scores.

## A single ordered scalar cannot mediate the cut

I also considered scores evaluated from right to left, keeping the next complete event and a scalar. For instance the update at consecutive events \(a,b\) can be \(T_{ab}(z)=\alpha_{ab}z+\beta_{ab}\) with arbitrary real coefficients, including zero slopes. These are matrix products in homogeneous coordinates, with copies of the coordinates indexed by the remembered event. They can distinguish order at unbounded word length.

In fact the following three cuts exclude every rule for which, at a common cut event, each prefix gives a monotone function of one real suffix value, in either direction. I use positions counted from one. The fifth and sixth events at time 21 and the fifth event at time 28 are all \(E=(0,0,1,1,0,11,1)\). The rows of the table retain the prefix through \(E\), the columns supply the suffix after \(E\), and each off-diagonal entry is the first free time.
\[
                   \begin{pmatrix}
                      *&3&3\\
                      9&*&3\\
                      2&2&*
                   \end{pmatrix}.
\]
Each prefix must accept just its own suffix among the three. A nondecreasing function can do this only for the unique greatest value, and a nonincreasing one only for the unique least. At most two diagonal entries can be isolated. For the affine rule, a suffix value at the cut can include the update at the shared \(E\) using the next event. The remainder is a fixed composition of affine maps, hence monotone. This argument allows both signs of every slope.

## A search over singular matrices with a cyclic part

For a nonvanishing witness the [insertion calculation](MONOID_INSERTIONS.md) gives a suffix column \(v\) and a row \(\ell\) such that \(\ell M_2^2 v\ne0\) while \(\ell M_2^j v=0\) for all \(j\ge3\). If the nilpotent part at zero had index at most two, \(M_2^2v\) would already lie in the invertible part. There the inverse is a polynomial in the operator, so \(M_2^2v\) would lie in the span of the later vectors, a contradiction. This is a necessary condition for nonvanishing. I also tested the same structure with a signed threshold.

To accommodate this condition while retaining nonzero powers of every order, I used multiplication by \(y\) in
\[
             \mathbb Q[y]/(y^d-y^3),\qquad d\in\{4,5,6,7\}.
\]
The two coprime factors \(y^3\) and \(y^{d-3}-1\) give a nilpotent block of index three and a cyclic invertible part. For each ordinary sum \(s\) I write this multiplication matrix \(M_{d,s}\) in the ordered basis \(1,x,\ldots,x^{d-1}\) with \(y=x+(s-6)/4\). I chose this translation to put the insertion symbol 2 at \(-1\), the exchanged symbol 6 at zero and the first high sum 10 at 1. Multiplication uses those coordinates directly between successive letters. In particular the matrices at 4 and 6 do not commute. The scale and origin are choices in the search.

The first sum 4 and the end 19 are fixed at time 40. I allow a free linear functional on all matrix entries of each interior product as well as a constant, writing
\[
 H(4\,v\,19)=c+\sum_{d=4}^7 \left\langle B_d,\prod_{s\in v}^{\rightarrow} M_{d,s}\right\rangle .
\]
This permits arbitrary boundary vectors and sums of such scores. Even if the readout depends on time, width, first sum or end, all controls in the test have identical values for those data.

The actual interior is \(v_*=(6,12,4,8,9,6,6,9,3)\). Denote the list of all \(16+25+36+49=126\) product entries by \(\Phi(v)\). The [127 controls](matrix_controls_4567.txt) give the exact relation
\[
             \Phi(v_*)=\sum_{i=1}^{127}\alpha_i\Phi(v_i),
        \qquad \sum_i\alpha_i=1,\qquad \alpha_i>0.
\]
Each line in the file gives the nine interior sums. Prepending 4 and appending 19 gives a legal row of width 20, with first free time between 3 and 25 inclusive. Since the controls must all score at most zero, the displayed relation contradicts strict positivity on the orbit. It also excludes a linear nonvanishing witness, since vanishing on every control forces vanishing on the anchor.

To obtain the relation I solved for a positive combination and kept the proposed support. For verification I multiply each letter matrix by \(4^d\) to make it integral, which multiplies every product of the same size by the same factor. The checker appends a 1 to each column, solves the resulting square system by fraction-free elimination and verifies all 127 integer identities by direct multiplication. After removing the common factor the denominator has 1,343 digits. All numerators are strictly positive.

This also excludes an **open neighborhood** of these four matrix tables. The 127 augmented columns form an invertible matrix, and its inverse applied to the augmented anchor varies continuously with the entries of the letter matrices wherever the determinant is nonzero. All of its coordinates remain strictly positive in some neighborhood. The perturbations can be independent for each sum and dimension. I have not computed a radius. The argument allows changes of basis by simultaneous similarity within each dimension as well.

Run the following from the project root. The first two commands need only Python and the project modules. The final command repeats the optional support search using NumPy and SciPy. The integer test is independent of the numerical solver.

~~~text
python -B -m research.ordered_matrices
python -B -m research.matrix_cone
python -B -m research.matrix_cone --search
~~~

These tests exclude the specified classes. They leave open whether another ordered matrix product has an inductive positive set through 196.
