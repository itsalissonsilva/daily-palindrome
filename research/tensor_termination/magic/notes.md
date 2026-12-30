# Which cell sums are forced by symmetry?

For real magic matrices of order $n\ge3$ with fixed line sum $s$, there are exactly $2n+2$ binary masks of weight $n$ whose sum is forced to be $s$, except at order four where there are 14. Imposing central complementation changes the answer to

$$
\binom{\lfloor n^2/2\rfloor}{\lfloor n/2\rfloor}
+4\lfloor n/2\rfloor+16\,\mathbf 1_{n=4}.
$$

I give both proofs below. These are statements about affine spaces over the reals. The separate enumeration of normal squares tests where the same statements hold for permutations of $1,\ldots,16$. I make no priority claim for the formulas.

## Linear criterion

Let $u$ be the vector of ones, $H=u^\perp$, $J$ the reversal matrix and $\bar i=n+1-i$. Write $M=(s/n)uu^T+A$. The row and column equations give $A\in H\otimes H$. The two remaining equations are $\operatorname{tr}(A)=\operatorname{tr}(JA)=0$. On $H$, reversal has even and odd dimensions $p=\lceil n/2\rceil-1$ and $q=\lfloor n/2\rfloor$. Both are positive, so testing the two traces on $vv^T$ for one unit vector from each sector proves independence. Hence the residual space $K$ has dimension $(n-1)^2-2$. Freeing $s$ adds one dimension. All rows, all but one column and both diagonals form a minimal independent system at fixed $s$.

For any residual subspace $W$, the value $\langle B,M\rangle_F$ is constant exactly when $B\perp W$, since differences of allowed matrices fill $W$. Its constant is $(s/n)\sum_{ij} B_{ij}$. Two masks agree throughout the class exactly when their difference is orthogonal to $W$ and has zero uniform contribution. This includes signed integer identities.

The sign projector $P_\chi=|G|^{-1}\sum_g\chi(g)\rho(g)$ for an orthogonal action is self-adjoint by inversion in $G$ and idempotent by the character law. If $G$ preserves $K$, it also preserves $K^\perp$, so $P_\chi K=K\cap\operatorname{im}P_\chi$. For a general pairing I impose the intersection directly. For central reversal $R(A)=JAJ$ the even and odd residuals are the balanced and associated parts of a centered square, in the terminology of [Hill, Lettington and Schmidt](https://arxiv.org/abs/1605.08629). Both diagonals are reversal-even, so the odd residual already satisfies their equations. Its dimension is $2pq$.

For order-$d$ tensors the common kernel of the axis contractions against $u$ is $H^{\otimes d}$, by expanding each factor into the uniform line and $H$. Before any diagonal equations, the odd part under simultaneous reversal has dimension $((n-1)^d-(p-q)^d)/2$ by the trace of $J^{\otimes d}$ restricted to this kernel. Summing over reversal pairs retains the even projection up to scale and loses the entire odd part. A diagonal constraint needs its own test unless its mask is orthogonal to the chosen sector.

## Proof for associated magic matrices

Central complementation means $M+JMJ=(2s/n)uu^T$. For a binary mask $B$, put $D=B-JBJ$. By the linear criterion, $B$ is forced exactly when $D$ annihilates $H\otimes H$, since $D$ already annihilates its even part. Equivalently

$$
D_{ij}=x_i+y_j,\qquad x_{\bar i}=-x_i,\quad y_{\bar j}=-y_j.
$$

Indeed, row and column masks span $(H\otimes H)^\perp$. Projecting their coefficients to the odd sector gives this form, uniquely since the two potentials have zero mean. Every entry of $D$ is $0$ or $\pm1$. Taking differences across opposite rows and columns shows $2x_i,2y_j$ are integers. All potentials have the same fractional part modulo one and $\max_i|x_i|+\max_j|y_j|\le1$ by reversal.

Set $m=\lfloor n/2\rfloor$, $f=n-2m$, $N=\lfloor n^2/2\rfloor$. If $D$ is nonzero on $a$ opposite cell pairs it fixes one selected cell in each. Every remaining pair can be entirely in or out, as can the center if present. The weight generating polynomial for one such $D$ is

$$
Q_a(z)=z^a(1+z^2)^{N-a}(1+z)^f.
$$

* If $D=0$, the contribution is $Q_0$.
* Nonzero integral potentials allow just one active axis. Choosing $r$ opposite index pairs on it and assigning signs gives $2\binom mr 2^r$ choices with $a=nr$.
* Half-integral potentials require even $n$ since a middle index would have zero potential. Each axis takes values $\pm1/2$. The $2^n$ sign assignments give $a=n^2/4$, because the positive entries form a rectangle of $n/2$ rows and $n/2$ columns.

Consequently the full weight enumerator is

$$
Q_0(z)+2\sum_{r=1}^{m}\binom mr 2^r Q_{nr}(z)
+\begin{cases}
2^n Q_{n^2/4}(z)&n\text{ even},\\
0&n\text{ odd}.
\end{cases}
$$

The coefficient of $z^n$ gives the stated formula. In order four, 28 masks take two opposite pairs, eight take a row or column, and 16 take a rectangle choosing one row from each opposite pair and one column from each opposite pair. For any other $n\ge3$ the rectangle term cannot contribute at weight $n$.

## Proof for ordinary magic matrices

Every forced mask remains forced after imposing central complementation. For $n=3$ the associated count is already exhausted by the eight lines. For $n=4$ exact elimination below gives 14. Suppose $n\ge5$. Apart from rows and columns the associated classification leaves only centrally symmetric masks at weight $n$. Every such ordinary forced mask has the form

$$
B_{ij}=x_i+y_j+d\,\mathbf 1_{i=j}+e\,\mathbf 1_{i=\bar j},
\qquad x_i=x_{\bar i},\quad y_j=y_{\bar j},
$$

by averaging its expression in the line masks with its reversal. If $d\ne e$, the entries on the two diagonals off the center have constant nonzero difference, so one diagonal is selected and the other omitted there. The weight condition and central symmetry force just the center to be added in odd order.

If $d=e=t$, group opposite rows and columns into pairs. Every two-by-two block is constant. At even order $n=2m$ the reduced binary matrix has entries $x_i+y_j+t\,\mathbf 1_{i=j}$ with $m/2$ ones. This requires even $m\ge4$ and at least two zero rows. Subtracting two such rows in a third column gives equality of their row potentials, then comparing in a diagonal column gives $t=0$.

At odd order the center, indexed here by $0$, is selected. Write $r_i=B_{i0}$ and $c_j=B_{0j}$ for noncentral groups. Since $x_0+y_0+2t=1$, the pair blocks have values $r_i+c_j+2t-1+t\,\mathbf 1_{i=j}$. Off and on the block diagonal this makes $2t$ and $3t$ integral, hence $t$ integral. A positive or negative integer $t$ puts the diagonal blocks outside $[0,1]$. Again $t=0$. A binary matrix of the form $x_i+y_j$ depends on at most one axis, since the ranges of two nonconstant potentials would add to at least two. At weight $n$ it is a single row or column. This completes the proof.

## Dürer and the alternating moments

The tested orientation is

$$
M_D=\begin{pmatrix}
16&3&2&13\\
5&10&11&8\\
9&6&7&12\\
4&15&14&1
\end{pmatrix}.
$$

All ten lines sum to 34 and opposite cells to 17. Thus $JAJ=-A$, or $JA=-AJ$. Exact elimination gives residual rank two. The four distinct roots of $\det(tI-M_D)$ are $34,8,-8,0$. Of 1,820 masks, ordinary magic equations force 14, opposite pairs alone force 28, and both together force 52. The extra four ordinary masks beyond the lines select the corners, the central block, the two middle cells of the top and bottom rows, or the two middle cells of the outside columns. Exactly 86 masks sum to 34 on this particular matrix, a count shared by any permutation of the same numbers. The ranks of the three forced mask lists are 9, 8 and 12. For the joint constraints one can take all eight pairs, the first two rows and the first two columns. The last four equations are independent on odd residuals because the two odd row and two odd column potentials are unique.

For [Takemura's alternating power differences](https://arxiv.org/html/2601.06131v1), expansion of the determinant gives

$$
G_M(t)=\det[ e^{tM_{ij}} ]=\sum_{\sigma}\operatorname{sgn}(\sigma)e^{t\sum_i M_{i,\sigma(i)}}.
$$

The exponential acts entrywise. Each derivative at zero gives the corresponding signed moment. Subtracting row and column potentials from $M$ multiplies $G_M$ by an exponential with constant term one. Make the last row and column zero this way, leaving the inner block $C_{ij}=M_{ij}-M_{in}-M_{nj}+M_{nn}$ for $i,j<n$. After exponentiation subtract the last row from each of the others. The remaining determinant is $\det[e^{tC_{ij}}-1]$ up to that exponential factor. It follows that all derivatives below $n-1$ vanish and

$$
G_M^{(n-1)}(0)=(n-1)!\det C.
$$

If $C$ has rank $r$, at most $r$ columns can contribute their linear terms to a nonzero determinant, so the degree is at least $2(n-1)-r$. For semimagic $M$, the vectors $e_i-e_n$ give a basis of $H$ with Gram determinant $n$, so $\det C=n\det(M|_H)$. This yields $sG_M^{(n-1)}(0)=n!\det M$. For associated $M$ the centered determinant is even in $t$, since negation acts by reversing both axes. At Dürer's matrix $r=2$ and the first five derivatives starting at degree zero are $0,0,0,0,55296$.

## Independent finite enumeration and literature check

I generated one normal square per dihedral orbit by putting the least corner at upper left and the smaller adjacent corner at upper right. Enumerating the top and bottom rows subject to the corner identity is exhaustive, since the four-corner mask belongs to the 14 independently derived above. Once the second row's second entry is chosen, its third follows from the main diagonal and third column. Choosing the first entry of that row then fixes the rest by line sums. The script checks every line and all distinct values.

The resulting 880 representatives give 25 oriented pairings and 12 dihedral types, agreeing with [Dudeney's classification](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm) and [Gaspalou's table in §5.1](https://www.gaspalou.fr/magic-squares/transformation.htm). For each pairing the centered normal squares span the entire real space defined by magic constraints and that pairing, checked on a representative of each type. The span also gives the affine hull after centering because complementation preserves each type and negates the residual. Distinct values leave no nonidentity cell permutation fixing a normal square. The central half-turn fixes Dürer's matrix when accompanied by value complementation.

| Dudeney types | Dihedral representatives | Residual dimension | Forced four-cell masks | First nonzero degree |
| --- | ---: | ---: | ---: | --- |
| I to V | 336 | 4 | 52 | 4 |
| VI | 304 | 5 | 34 | 288 at 4, 16 vanish identically |
| VII to X | 224 | 4 | 44 | 3 |
| XI and XII | 16 | 3 | 56 | 3 |

Equal dimension allows both 44 and 52 masks. The 240, 624 and 16 representatives at degrees three, four and infinity reproduce [Takemura, §§6.2 and 6.3](https://arxiv.org/html/2601.06131v1), as do the 51 groups by degree and absolute first value. Infinity is verified by matching the entire even and odd permutation-sum histograms. The 304-member type splits across two outcomes, while several distinct pair types share the same degree.

**Unreconciled source count.** [Gaspalou §5.1](https://www.gaspalou.fr/magic-squares/transformation.htm) lists ten types for the [group of order 32](https://www.gaspalou.fr/magic-squares/order-4.htm). I obtain six when the objects are the 25 oriented complementary-pair involutions $P$ and the action is $P\mapsto g^{-1}Pg$. The script builds the group from dihedral symmetries and simultaneous row and column permutations commuting with $J$, then verifies closure. The orbit sizes are $1,2,2,4,8,8$. For a second count, the numbers of fixed pairings $1,3,13,17,21,25$ occur for $8,16,4,1,2,1$ group elements respectively. Burnside's lemma gives $192/32=6$. The discrepancy concerns this precise action.

I also checked the intermediate groups. Adjoining only the simultaneous permutation 2143 to the dihedral group gives a group of order 16 with exactly ten orbits. Adjoining only 1324 or only 2413 gives seven orbits in each case. This recovers the reported number under a smaller group, although I cannot determine which calculation the source used.

## Reproduction

Run `python magic/main.py` from the parent directory with standard Python 3.10 or later. It verifies [results.json](results.json), including every mask weight at orders three and four for associated matrices, and all 53,130 weight-five masks at order five for both classes. The order-five counts are 12 ordinary and 74 associated. Use `python magic/main.py --write` to regenerate the file. A four-character hexadecimal word lists selected cell indices in row-major order from zero. A sixteen-character pairing key gives the index of the partner of each cell.
