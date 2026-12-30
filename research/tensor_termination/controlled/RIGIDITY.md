# A rigidity theorem for digit rankings

[Classification](REPORT.md) · [Classical application](COLLATZ.md) · [Checks](verify.py)

Let $q\ge2$ be any fixed integer radix. A real function $f$ of all finite digit words has **bounded concatenation defect** if
$$|f(uv)-f(u)-f(v)|\le D$$
for a constant $D$. Empty words and internal zero runs are included. Write $R(n)=f(\operatorname{digits}_q n)$ using canonical most-significant-first digits. Reversing every word preserves the hypothesis. Adding a bounded correction to any such score does too.

**Theorem 1.** Let $a_0,\ldots,a_s$ be positive integers and $b_0,\ldots,b_s$ fixed integers, with $s\ge1$. Assume for each $j>0$ that
$$(a_j/a_0)^u\ne q^v\qquad(u\ge1,\ v\in\mathbb Z).$$
If for every sufficiently large integer $m$ there is at least one $j>0$ with
$$R(a_jm+b_j)\le R(a_0m+b_0)+C,$$
where $C$ is fixed, then there is a real $\mu$ with
$$\boxed{f(w)=\mu |w|+O(1)\quad\text{uniformly on all words}.}$$
Neither the choice of $j$ nor the score must be computable. In particular, if the score differs by an unbounded amount from every multiple of length, then for every fixed error threshold there are arbitrarily large $m$ where **all** the alternatives increase the score by more than that threshold.

The proof has three steps. First I glue arbitrary blocks into common inputs to replace the changing choice by a fixed convex combination. Then I replace the score up to bounded error by a function harmonic under adding one random letter at either end. Finally the effect of multiplying the input by $a_j$ on Fourier frequencies makes a nonzero fluctuation impossible.

## 1. From a choice of branches to one comparison

Let $W_k(x)$ be the first $k$ radix-$q$ digits of the fractional part of $x$, using half-open intervals. Set
$$v_j(k,x)=f(W_k(a_j x))-f(W_k(a_0 x))\quad(j>0).$$
I claim there are fixed weights $p_j\ge0$, $\sum p_j=1$, and a constant $C_1$ with
$$\sum_j p_j v_j(k,x)\le C_1\qquad(k\ge1,\ 0\le x<1).$$

To see this, put $A=\prod_{i=0}^s a_i$ and choose a fixed buffer length $r$ so large that
$$q^r>2A(3+\max_i|b_i|).$$
Partition $[0,1)$ into equal cells of length $1/(Aq^k)$. All the digit blocks $W_k(a_i x)$ are constant on each cell. For the midpoint $y$ of the cell containing $x$, use the length-$(k+r)$ block representing $\lfloor q^{k+r}y\rfloor$, with leading zeros as needed.

Choose any finite list of these blocks of possibly different lengths. Concatenate them after a sufficiently large fixed leading integer $P$ to form $m$. In $a_i m+b_i$ the low-side carry into each block is an integer $c$ with $|c|\le a_i+|b_i|$. Indeed if there are $l$ lower positions of value $z$, then $c=\lfloor(a_i z+b_i)/q^l\rfloor$. The block output modulo its width is $a_i\lfloor q^{k+r}y\rfloor+c$. Its first $k$ digits are the prescribed $W_k(a_i x)$, since
$$\left|\frac{\lfloor q^{k+r}y\rfloor+c/a_i}{q^{k+r}}-y\right|
\le (2+\max_i |b_i|)q^{-k-r}<1/(2Aq^k).$$
The prefix from $P$ stays positive and has bounded length. Taking $P$ large also ensures the original comparison applies.

The score difference for the whole word therefore differs from the sum of its selected block differences by at most $C_2 n+C_3$ for $n$ blocks, by the bounded defect and fixed buffer length. At least one coordinate of the average of the $n$ vectors is at most a fixed constant $C_1$. Repetitions and rational approximation give this for every finite convex combination. The convex hull misses the open orthant $(C_1,\infty)^s$. Separating these convex sets gives a nonzero linear functional bounded above on the hull by its infimum on that orthant. Its coefficients must be nonnegative, so normalizing gives the claim.

## 2. Removing the mean and boundary effects

Let $X_k$ be a uniform word of length $k$. Then $m_k=\mathbb E f(X_k)$ satisfies $|m_{k+l}-m_k-m_l|\le D$. By subadditivity of $m_k+D$ and superadditivity of $m_k-D$, $m_k/k$ tends to a number $\mu$ and $|m_k-k\mu|\le D$. Put $f_0(w)=f(w)-\mu|w|$.

Average $\mathbb E f_0(X_i w Y_j)$ over $0\le i,j<N$ using independent uniform words. These averages differ from $f_0(w)$ by at most $4D$. Take a common subsequential limit on the countable set of words and subtract its value at the empty word. The resulting function $F$ differs from $f_0$ by a bounded amount and satisfies
$$F(\varepsilon)=0,\qquad
F(w)=q^{-1}\sum_d F(dw)=q^{-1}\sum_d F(wd).$$
Indeed averaging an extra letter shifts one averaging index by one and the boundary error vanishes. The functions $F$ and $f_0$ both have bounded defect. The comparison from Section 1 still holds for $F$ with an adjusted constant.

Write $U_a h(x)=h(ax\bmod 1)$ on the unit interval with Lebesgue probability, and $F_k(x)=F(W_k(x))$. Each $U_a$ is an isometry on every $L^p$ used below. The averaged difference
$$Z_k=\sum_{j>0} p_j U_{a_j} F_k-U_{a_0} F_k$$
has integral zero and is uniformly bounded above. Hence $\|Z_k\|_1=O(1)$. Right harmonicity makes $F_k$ a martingale with increments bounded by a constant $M$ by the bounded defect. Orthogonality gives $\mathbb E F_k^2\le kM^2$ and expansion of $(F_{k-1}+\Delta_k)^4$ gives
$$\mathbb E F_k^4\le\mathbb E F_{k-1}^4+6M^2\mathbb E F_{k-1}^2+4M^3\mathbb E|F_{k-1}|+M^4.$$
The term linear in $\Delta_k$ vanishes conditionally. Thus $\|F_k\|_4=O(\sqrt k)$, and the same bound holds for $Z_k$. Interpolation gives
$$\|Z_k\|_2\le\|Z_k\|_1^{1/3}\|Z_k\|_4^{2/3}=O(k^{1/3}).$$

For vectors of equal Hilbert norm, proximity to their convex average forces proximity to every positively weighted term. Here
$$
\sum_j p_j\|U_{a_j}F_k-U_{a_0}F_k\|_2^2
=-2\langle Z_k,U_{a_0}F_k\rangle=o(k).
$$
Fix any index $j$ of positive weight. The two corresponding vectors differ by $o(\sqrt k)$.

## 3. The frequency argument

Let $P$ be the adjoint of $U_q$ on $L^2$, so $Ph(x)=q^{-1}\sum_{d=0}^{q-1}h((x+d)/q)$. Define
$$\psi_l=F_l-U_qF_{l-1}\qquad(l\ge1).$$
Left harmonicity gives $P\psi_l=0$. Right harmonicity gives $\mathbb E(\psi_{l+1}\mid W_l)=\psi_l$. The bounded defect bounds $\psi_l$ uniformly, because it is the change on prepending one letter. Thus these are a bounded martingale with $L^2$ limit $\psi$ and $P\psi=0$. For completeness, orthogonality of the increments and bounded second moments make the martingale Cauchy in $L^2$, so $\psi_l$ is the conditional expectation of its limit.

Since $U_q^i\ker P$ and $U_q^j\ker P$ are orthogonal for $i\ne j$, telescoping yields
$$
F_k=\sum_{i=0}^{k-1}U_q^i\psi_{k-i},\qquad
\left\|F_k-\sum_{i=0}^{k-1}U_q^i\psi\right\|_2^2
=\sum_{l=1}^k\|\psi_l-\psi\|_2^2=o(k).
$$
Set $S_k=\sum_{i<k}U_q^i\psi$ and write $a=a_j,b=a_0$. Section 2 implies $\|U_a S_k-U_b S_k\|_2=o(\sqrt k)$.

The Fourier coefficients of $\psi$ at multiples of $q$, including zero, vanish since $P\psi=0$. Index the remaining coefficients by nonzero signed integers $m$ with $q\nmid m$. Call two frequencies equivalent if their ratio is an integer power of $q$, allowing negative exponents. Each class has exactly one such representative. For each fixed positive integer $a$ define
$$\theta_a(m)=am/q^{v_q(am)},\qquad v_q(z)=\max\{i:q^i\mid z\}.$$
The map $\theta_a$ is injective even in composite radix, since the same factor $a$ cancels in any equality of frequency classes.

On the frequency class represented by $\theta_a(m)$, the function $U_a S_k$ has coefficient $\widehat\psi(m)$ at exactly the $k$ indicated positions $amq^i$, $0\le i<k$, with zero elsewhere on that class. If there is no $b$-preimage of this class, the squared difference already contributes $k|\widehat\psi(m)|^2$. If there is a preimage $m'$, the two lists overlap in $k-O_m(1)$ positions. By Parseval and the preceding $o(k)$ bound, a nonzero coefficient forces a preimage $m'$ and $\widehat\psi(m')=\widehat\psi(m)$.

Iterating would give an infinite sequence of equal nonzero coefficients. A repeated index would imply $(a/b)^u=q^v$ for some $u>0$, excluded by hypothesis. Square summability therefore forces $\psi=0$. Hence all $\psi_l$ vanish and $F_k=0$ identically on each of its positive-measure digit cylinders. Undoing the bounded corrections proves the theorem.

## 4. Scope and precedents

The multiplicative hypothesis is necessary. In base two the digit sum is unchanged on doubling and differs from every multiple of length by an unbounded amount. The finite list of alternatives is also essential to the argument. No uniform conclusion about a search with arbitrarily long delays follows.

The harmonic averaging is related to [Björklund and Hartnick on quasimorphisms](https://msp.org/gt/2011/15-1/gt-v15-n1-p04-p.pdf), here proved directly on the free monoid. [Drmota's work on joint distributions of additive digit functions](https://www.impan.pl/shop/publication/transaction/download/product/83506) and [the martingale and transfer-operator approach to expanding maps](https://www.math.uh.edu/dynamics/school/school2014/2014-summer-school-notes.pdf) are relevant background. The argument above uses neither a normal limit theorem nor statistical assumptions on arithmetic trajectories. I have not established novelty.
