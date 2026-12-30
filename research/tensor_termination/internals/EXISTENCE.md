# Complete alternating normal magic squares exist exactly in orders at least four

[Construction and checker](construct.py) · [Finite checks](construct.json) · [Classification](REPORT.md)

In [Section 12 of his classification of fourth-order magic squares](https://arxiv.org/html/2601.06131v1), Kenichi Takemura asks whether complete alternating magic squares exist in higher orders. I give explicit starting squares and a border that preserves a linear dependence among columns of an entrywise exponential. This answers the existence question for all positive orders. I have not established priority.

A **normal magic square** of order $n$ contains the integers $1,\ldots,n^2$ once each, with every row, column and both long diagonals summing to $n(n^2+1)/2$. For each permutation $\sigma$ let $s_\sigma=\sum_i M_{i,\sigma(i)}$. Complete alternation means
$$\sum_\sigma\operatorname{sgn}(\sigma)s_\sigma^m=0\qquad\text{for every }m\ge1.$$

**Theorem.** For every integer $n\ge4$ there is a completely alternating normal magic square of order $n$. There is none for $1\le n\le3$.

## 1. A dependence that survives enlargement

For $n\ge2$ define the polynomial
$$G_M(z)=\det[z^{M_{ij}}]=\sum_\sigma\operatorname{sgn}(\sigma)z^{s_\sigma}.$$
The constant term of $G_M(e^t)$ as a series in $t$ is zero because there are equally many permutations of each sign. Its derivatives at zero are the alternating power differences. Thus complete alternation is equivalent to $G_M$ vanishing identically. Equivalently, the even and odd permutation sums have the same multiset. I use the determinant over the rational function field in $z$.

Consider two disjoint, fixed lists of column indices $C$ and $E$, with $|E|=2|C|>0$. Require in every row $i$ the multiset identity
$$
\{M_{ij}:j\in E\}=
\biguplus_{j\in C}\{M_{ij}-1,M_{ij}+1\}.
\tag{1}
$$
The endpoints can be permuted in a different way in each row. Writing $V_j$ for the $j$th column of $[z^{M_{ij}}]$, this implies
$$
\sum_{j\in E}V_j=(z+z^{-1})\sum_{j\in C}V_j.
$$
Consequently $G_M=0$. Adding a constant to every entry preserves (1), as does complementing all entries of any one row by $x\mapsto P-x$. Both facts will be used in extending an existing square.

## 2. The five starting squares

All column numbers in the proof start at one. Each displayed matrix can be checked for normality and the magic equations by direct addition.

**Order four.** Use
$$M_4=\begin{pmatrix}
1&7&14&12\\9&15&4&6\\8&2&13&11\\16&10&3&5
\end{pmatrix}.$$
The rows of its transpose have the form $(x,y,17-y,17-x)$. After dividing the corresponding exponential row by $z^x$ it is $(1,U,V,UV)$ with $U=z^{y-x}$ and $V=z^{17-y-x}$. In the first two rows $U=z^8$, and in the last two $V=z^{-1}$. Thus the nonzero coefficient vector of $(U-z^8)(V-z^{-1})$ in this basis annihilates the four rows. See also the [construction of all sixteen fourth-order classes](magic/REPORT.md).

**Orders five and seven.** Use
$$M_5=\begin{pmatrix}
2&4&11&23&25\\
22&24&15&1&3\\
7&9&13&17&19\\
16&8&21&14&6\\
18&20&5&10&12
\end{pmatrix},$$
$$M_7=\begin{pmatrix}
40&38&35&7&44&5&6\\
26&24&1&48&9&46&21\\
16&14&3&43&30&41&28\\
39&37&36&4&12&2&45\\
10&22&47&8&49&20&19\\
27&25&11&34&13&32&33\\
17&15&42&31&18&29&23
\end{pmatrix}.$$
Take $(a,b,c,d)=(1,5,2,4)$ for $M_5$ and $(2,4,1,6)$ for $M_7$. On each row the entries in columns $a,b$ are the two entries in columns $c,d$ shifted by $-2,+2$ respectively, in either order. Thus
$$V_a+V_b=z^{-2}V_c+z^2V_d.$$
These two orders do not require a border.

**Order six.** The following square satisfies (1) with $C=(6)$ and $E=(2,4)$.
$$M_6=\begin{pmatrix}
22&13&26&15&21&14\\
2&27&24&29&1&28\\
4&34&5&32&3&33\\
12&18&17&20&25&19\\
35&11&16&9&30&10\\
36&8&23&6&31&7
\end{pmatrix}.$$
One center column and two endpoint columns will suffice for every larger even order.

**Order nine.** Here $C=(5,1)$ and $E=(4,7,8,2)$.
$$M_9=\begin{pmatrix}
56&57&13&54&53&15&52&55&14\\
32&19&72&21&20&71&33&31&70\\
65&64&22&34&35&24&36&66&23\\
26&58&38&27&59&37&25&60&39\\
8&9&47&67&68&46&69&7&48\\
50&10&63&12&11&62&49&51&61\\
41&3&81&1&2&80&42&40&79\\
74&73&4&75&44&6&45&43&5\\
17&76&29&78&77&28&18&16&30
\end{pmatrix}.$$
Two centers allow the four endpoints to be redistributed between the columns. With one center the two endpoints would differ from it by $+1$ and $-1$ on every row. The column sums would require equally many choices of each sign in either endpoint column, impossible in odd order. This explains the change in construction.

## 3. Adding a border while keeping (1)

Let the new order be $N=n+2$ and put $P=N^2+1$, $L=2N-2$. Add $L$ to the old square and put it in the center of the new one. The unused integers are the complementary pairs $\{i,P-i\}$ for $1\le i\le L$. A signed label $+i$ places the high entry $P-i$, and $-i$ places the low entry $i$. Twice the deviation from the new mean $P/2$ at label $+i$ is $w(i)=P-2i$, and the opposite sign negates this value.

In clockwise order from the upper left, the corner labels are $+x,+y,-x,-y$. For the interiors of the top and left sides choose respectively the signed lists
$$
+A,\ -B \qquad\text{and}\qquad +C',\ -D.
$$
Here $A,B,C',D$ are disjoint sets of positive labels partitioning $1,\ldots,L$ together with $x,y$. Each side interior has $N-2$ labels. Complete the bottom interior by pointwise complementation of the top in the same columns and the right interior by pointwise complementation of the left in the same rows.

Every interior row and column is now correct since the shifted old square has new mean $P/2$ and the two new entries sum to $P$. Both diagonals are correct by the opposite corners. The last conditions are the top and left sums. Writing $w(S)=\sum_{i\in S}w(i)$, they are
$$
w(x)+w(y)+w(A)-w(B)=0,\qquad
w(x)-w(y)+w(C')-w(D)=0.\tag{2}
$$
The two opposite sides then sum correctly too. This use of complementary pairs is a standard feature of [bordered magic squares](https://arxiv.org/abs/math/0305271).

For each old center column reserve three consecutive labels of one sign in the top interior. Place their middle entry above that center and the two ends above two unused designated endpoint columns. Fill all other positions of each interior side in any order. The bottom entries obey the same rule by complementation. All inner rows obey (1) on the shifted columns. It remains to solve (2) with one such triple in even orders and two disjoint triples in odd orders.

### Even target order $N=2m+2$, $m\ge3$

Here $L=4m+2$. Start with the row of this table for $b=2$ if $m$ is even and $b=3$ otherwise. The row $b=2$ is used as an arithmetic template for even $m$. Our even induction starts at order six.

| $b$ | $x$ | $y$ | $A$ | $B$ | $C'$ | $D$ |
| ---: | ---: | ---: | --- | --- | --- | --- |
| 2 | 1 | 2 | 9 | 3,4,5 | 6,10 | 7,8 |
| 3 | 1 | 2 | 4,14 | 3,5,6,7 | 8,11,13 | 9,10,12 |

In each row the top and the left have equal counts of both signs, including corners. For either side the sums of the positive and negative label indices also agree. This proves (2) independently of $P$.

Put $r=(m-b)/2$. Shift **all** template labels up by $4r$, including $x,y$, keeping their signs. Both equalities persist. The remaining labels form $4r$ pairs $\{i,L+1-i\}$, $1\le i\le4r$. Add $r$ pairs to each of the four sets, using the sign of that set. Each added pair has the same sum of indices, so the two sides remain balanced. Their interiors now have $2b+4r=2m$ entries. The consecutive triple in $B$ survives the uniform shift.

### Odd target order $N=2m+1$, $m\ge5$

Here $L=4m$. Take
$$
\begin{aligned}
x&=4m,\quad y=2,\\
A&=\{3m+1,\ldots,4m-1\},&
B&=\{1\}\cup\{m+1,\ldots,2m-1\},\\
C'&=\{2m+1,\ldots,3m\},&
D&=\{3,\ldots,m\}\cup\{2m\}.
\end{aligned}
$$
These partition the available labels with the corners. Each interior has $2m-1$ entries. Including corners, the number of positive labels exceeds the number of negative labels by one on each of the top and left sides. Direct summation gives
$$
x+y+\sum A-\sum B=x-y+\sum C'-\sum D=2m^2+2m+1=P/2,
$$
which proves (2). The intervals in $A$ and $B$ each contain $m-1\ge4$ consecutive labels. Reserve one triple from each.

The two inductions cover every even order from six and every odd order from nine. The three remaining positive cases were supplied explicitly.

## 4. Lower orders and verification

In order one the only entry gives first moment one. In order two equal rows and columns in the sense of their sums force repeated entries on a diagonal. In order three the eight oriented normal squares all have signed second moment of absolute value 144. The finite check chooses two disjoint ordered triples of sum 15, forces the last row by the column equations and checks both diagonals and distinctness. This finishes the proof.

The [read-only replay](construct.py) verifies the small cases, the multiset equations and normality for every order from 4 through 101. It checks the two border equations separately through order 500. Independently of the displayed dependencies, it expands signed permutation histograms by subsets of used columns through order 13. The cancellation proof for all orders is the induction above.

Run the following in this directory to produce a square of order 17 and its zero-based column certificate.

~~~text
python -B construct.py 17
~~~

The special order-four certificate is the two-row-type argument in Section 2. For orders five and seven the output gives the four shifted columns, and otherwise it gives the center and endpoint columns of (1). The [other construction](magic/REPORT.md) for multiples of four uses blocks and can be applied independently.
