# Minimum branch lengths and actual Collatz growth

[Affine closure](COLLATZ.md) · [Calculation](pressure.py) · [Histograms](pressure.json)

The full binary section closure for $T_{3,1}$ is free on three generators. To determine how much of it the controller uses, I count the least time required for each translation at a prescribed slope. This gives another characterization of the arithmetic growth exponent.

## 1. Time as a cost on translations

Let $N_k$ count the actual high-tail functions at time $k$. For a branch with $h$ odd steps at zero-based times $i_1<\cdots<i_h$, write $T^k(2^kz+r)=3^hz+d$. Then
$$d\equiv 2^{-k}\sum_{j=1}^h 2^{i_j}3^{h-j}\pmod{3^h},\qquad 0\le d<3^h.$$
Every parity word exists by the [branch proof](../classification/COLLATZ_CLASSIFICATION.md). Reading backwards set $t_1=k-i_h$, then take successive differences of adjacent odd times in reverse order. The gaps are positive with sum at most $k$. Every unused step can be placed as an initial even step. Thus the residue equals
$$\sum_{j=1}^h 3^{j-1}2^{-(t_1+\cdots+t_j)}\pmod{3^h}.$$

Let $c_h(d)$ be the minimum total cost $\sum t_i$ producing that residue, infinite if impossible. At $h=0$ there is one empty choice of cost zero. Then
$$
c_h(d)=\min_{\substack{t\ge1\\2^td\equiv 1\bmod 3}}
\left(t+c_{h-1}\left(\frac{2^td-1}{3}\bmod 3^{h-1}\right)\right).
$$
A multiple of three cannot occur for $h>0$. Every unit occurs with cost at most $4h$. Of the first four exponents, two satisfy the congruence modulo three. Their powers differ by a factor of four, so at most one produces 1 modulo nine. Choose the other to keep the next argument a unit. At $h=1$ the next argument is just the empty residue. Consequently
$$N_k=1+\sum_{h=1}^k\#\{d\bmod 3^h:c_h(d)\le k\}.$$
For fixed $h\ge1$ the offsets at every time $k\ge4h$ occupy precisely the $2\cdot3^{h-1}$ units.

## 2. An exact limit

Define $P_0(x)=1$ and
$$P_h(x)=\sum_{3\nmid d,\ 0\le d<3^h}x^{c_h(d)}\quad(h\ge1).$$
Let $\lambda_h>1$ be the unique root of $P_h(1/\lambda_h)=1$. Then
$$\boxed{\displaystyle\lim_{k\to\infty}N_k^{1/k}=\lim_{h\to\infty}\lambda_h=\sup_{h\ge1}\lambda_h.}$$

Fix one minimum-cost word for each residue. Concatenate a block of $h$ backward gaps with a block of $j$ gaps. Reduction modulo $3^h$ recovers the first residue and hence its chosen gaps. Subtract that first contribution, divide by $3^h$ and undo its known power of two to recover the second. Different pairs give distinct residues and the minimum combined cost is at most the sum. For $0<x<1$ this proves $P_{h+j}(x)\ge P_h(x)P_j(x)$.

For $x>1/\sup_h\lambda_h$ with $x<1$ some $P_m(x)>1$. For $h=qm+r$ the bound $P_h(x)\ge P_m(x)^q P_r(x)$ tends to infinity, so $\lambda_h>1/x$ eventually. Thus the roots converge to their supremum. For $0<x<1/\sup_h\lambda_h$ take $y$ strictly between them. Then $P_h(x)\le(x/y)^hP_h(y)\le(x/y)^h$. The supremum is finite because $c_h\ge h$ and there are at most $3^h$ terms. These estimates give the radius of convergence of
$$\sum_{k\ge0}N_k x^k=\frac{1}{1-x}\sum_{h\ge0}P_h(x).$$
The root test and existence of the limit in the [branch theorem](COLLATZ.md) prove the claim. Monotonicity of the roots was not needed.

## 3. Two sweeps per level

Doubling permutes the units in a single cycle modulo $3^h$, since 2 has order six modulo nine and the binomial expansion gives $v_3(2^{2\cdot3^j}-1)=j+1$. On this cycle let $E(y)=c_{h-1}((y-1)/3)$ for $y\equiv1\bmod 3$ and infinity otherwise. The equation becomes
$$c_h(d)=1+\min(E(2d),c_h(2d)).$$
No minimum needs more than one tour, since the same exits recur with larger cost. Starting at infinity and walking backwards twice gives each vertex a full tour of possible exits. This takes $O(3^h)$ table operations including earlier levels, with integer indices of $O(h)$ bits. The implementation uses a byte sentinel of 255 only through level 14, where every finite minimum is at most 56.

The [exact check](pressure.py) computes all 3,188,646 unit costs at $h=14$. The largest is 33, attained three times. At that level
$$1.844000946\le\lambda_{14}<1.844000947.$$
The endpoints are checked by clearing denominators and comparing integers. The analytic entropy bound in [the affine analysis](COLLATZ.md) gives a stronger lower bound on the limiting rate than this particular finite level. These histograms instead provide exact saturation times at every tested slope. Direct iteration over all $2^k$ standard input prefixes through $k=14$ checks the total counts independently and the actual offset sets at odd counts through eight.

[Applegate and Lagarias](https://websites.umich.edu/~lagarias/doc/applegateI.pdf) study the related inverse trees for the $3x+1$ problem. The quantity here is the minimum decision length realizing a translation residue over all possible input tails. No inverse-depth estimate for a given positive orbit or claim of novelty follows.
