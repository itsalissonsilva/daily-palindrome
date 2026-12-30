# Short hits at prescribed widths

I use **dense** in the profinite sense. A set of positive seeds is dense if it intersects every residue class modulo every positive integer. I require a nonpalindromic seed when testing reverse-and-add, and I count the first visit to a palindrome. In particular I exclude inputs that would have stopped at time zero.

## Width bound

Use the [progression construction](../../reports/progressions.md) with $M=Dm$, $\gcd(m,b)=1$, $D\mid b^k$, $k\ge1$ and $H=\lfloor L/2\rfloor$. Let $N_b(m)$ be the smallest length of a block of base-$b$ digits, leading zeros allowed, whose values cover every residue modulo $m$ when consecutive nonzero digits are forbidden. Put $N_b(1)=0$.

**Theorem.** Every class modulo $M$ contains a nonpalindromic seed of width $L$ hitting in one or two additions whenever

$$
H\ge k+2+N_b(m).
$$

For $m>1$ take $t=\lceil\log_b m\rceil$ and let $r$ be the least positive integer with $3bt(15/16)^r\le1$. Then

$$
N_b(m)\le\min\{2m-3,\,2rt\}.
$$

Thus for fixed $b$ the dependence on the part of the modulus coprime to $b$ goes from linear to $O_b(\log m\log\log m)$ as $m$ grows. The bound applies to composite moduli. I do not know whether the second logarithm can be removed.

**Embedding the block.** Fix the required $k$ low digits and the highest digit 1. Set the pair at positions $k,L-1-k$ to $0,b-1$ to force unequal digits. Place the block in the next $N_b(m)$ low positions starting at $k+1$. Its increments are multiplied by the unit $b^{k+1}$ modulo $m$. Set every remaining pair other than the two outside digits to sum to $b-1$, respecting any prescribed low digit. The block partners and the center follow these rules.

* If the units digit is below $b-1$, put zero opposite the block and at the center. Every sum is below $b$. In this case a shorter unrestricted block of $t$ digits also suffices.
* Otherwise put $b-1$ opposite every block digit and $\lfloor b/2\rfloor$ at an odd center. The mirror sums are $b-1+z_i$, with symmetric $0\le z_i<b$, $z_0=1$ and no adjacent nonzero entries. The last block position is at most $H-2$, leaving a zero before the possible center mark. Every column sends a carry. In the new width the exterior digits are zero and one, and the other mirror sums are $z_i+z_{i-1}<b$. Thus the first output fails the palindrome test and the second passes.

All digits outside the block can be fixed before determining its target residue. The free complementary pairs therefore give at least $b^{H-k-1-N_b(m)}$ distinct witnesses under the displayed width condition.

## Proof of the residue bound

The elementary bound follows by allowing digits zero and one at $m-1$ alternate positions. Each unit increment enlarges the current set of sums until it covers the group, since no proper nonempty subset is invariant under translation by a generator.

For the shorter asymptotic bound choose $n=2rt$ and independent fair bits $e_0,\ldots,e_n$. At position $j$ use an independent uniform digit in $0,\ldots,b-1$ if $(e_j,e_{j+1})=(1,0)$, and use zero otherwise. Denote the resulting number by $X$. This rule excludes consecutive nonzero digits. It also makes selection events independent at positions of the same parity.

For a nonzero frequency $a\bmod m$ let $x_j$ be the representative of $ab^j/m\bmod1$ in $[-1/2,1/2)$, and write

$$
c_j=bx_j-x_{j+1}\in\mathbb Z.
$$

If $c_j\ne0$ then $|x_j|\ge 1/(2b)$. The absolute Fourier factor of a selected uniform digit there satisfies

$$
\left|\frac1b\sum_{d=0}^{b-1}\exp(2\pi i d x_j)\right|
\le \frac1{b\sin(\pi/(2b))}\le\frac1{\sqrt2}.
$$

The last inequality follows by concavity of sine on $[0,\pi/4]$. Let $s$ count the nonzero $c_j$ in all $n$ positions. At least $s/2$ lie on one parity. Conditional on the bits the digit factors multiply. Discarding the factors on the other parity and averaging over the independent selections on the chosen parity gives

$$
|\mathbb E\exp(2\pi i aX/m)|\le(3/4+1/(4\sqrt2))^{s/2}
\le(15/16)^{s/2}.
$$

For one block of $t$ positions write $s_t(a)$ for its number of nonzero coefficients, starting at phase $a/m$. The coefficient word identifies $a$, since

$$
b^t x_0=\sum_{j=0}^{t-1}b^{t-1-j}c_j+x_t.
$$

The possible values of the left side have spacing at least one, and $x_t$ lies in a half-open interval of length one. Only frequency zero has an all-zero word. Each $c_j$ has at most $b$ nonzero choices since $|c_j|<(b+1)/2$.

Apply Hölder's inequality to the sum over nonzero frequencies of the product of the $2r$ block bounds. Each block starts with the frequency multiplied by a power of $b$, a permutation of these frequencies. Thus

$$
\begin{aligned}
\sum_{a=1}^{m-1}|\mathbb E\exp(2\pi i aX/m)|
&\le\sum_{a=1}^{m-1}(15/16)^{r s_t(a)}\\
&\le (1+b(15/16)^r)^t-1\\
&\le e^{1/3}-1<1.
\end{aligned}
$$

Fourier inversion now gives every residue probability at least $(2-e^{1/3})/m>0$. This argument uses no independence across blocks.

## Extremal moduli

There are three different optimization problems here.

**The original binary switches.** For $m>1$ the original construction needs all $m-1$ switches exactly when $m$ divides $b^2-1$ or $b^2+1$. Indeed, after removing a common unit the switch increments are successive powers of $q=b^2$. If $q\equiv\pm1$ the sums of $n$ switches form a consecutive interval of size $n+1$ before reduction. Otherwise the first two switches give four distinct sums $0,1,q,1+q$ and every additional switch adds at least one residue until coverage. This is an extremal statement about the prescribed switches.

**The nonadjacent block.** The exact lengths $N_b(m)$ are computable by retaining one representative per residue and last-digit status, either zero or nonzero. Both statuses may append zero, while only a zero may append a nonzero digit. The [experiment](results.json) records maximizers among $m\le256$ coprime to each $2\le b\le16$. An unconditional lower bound follows by counting allowed words. Their number obeys $A_0=1$, $A_1=b$ and $A_j=A_{j-1}+(b-1)A_{j-2}$, so $A_{N_b(m)}\ge m$. The full classification of worst moduli for this larger family remains open here.

**Two infinite families of sharp block lengths.** For $d\ge2$ and $b\ge2$,

$$
N_b(b^d+1)=2d,\qquad
N_b(b^d-1)=
\begin{cases}
2 & (b,d)=(2,2),\\
2d & b\ge3,\ d\text{ even},\\
2d-1 & \text{otherwise}.
\end{cases}
$$

Split a block as $X+b^dY$ with $0\le X,Y<b^d$. First take $d$ odd. Let $P=(b^{d+1}-1)/(b+1)$ and $Q=b^d-1-P$. These are the maximum values of nonadjacent words of lengths $d$ and $d-1$, obtained by filling alternate positions from the highest down. Indeed the highest possible digit dominates all lower positions combined, after which the next position must be zero. Within $d$ places, $P$ uses the even indices and $Q$ the odd indices.

Modulo $b^d-1$, let $X$ use the even positions and $Y$ the odd positions. The boundary is valid because the units digit of $Y$ is zero. Their sum can be any $d$-digit block, and $2d-1$ positions suffice. With only $2d-2$ positions the largest possible sum is bounded by $P+(b^{d-1}-1)/(b+1)$. Subtracting this from $b^d-2$ gives $((b-1)b^{d-1}-2b)/(b+1)$, positive except for $b=2,d=3$. In that case equality would require adjacent ones at the block boundary. The residue $b^d-2$ is therefore missing.

Modulo $b^d+1$, at length $2d-1$ the difference $X-Y$ lies in $[-Q,P]$, an interval of only $b^d$ integers. All are realized with the previous split, since $X+(Q-Y)$ fills all $d$ positions independently. Length $2d$ also permits the opposite split, with $X$ using odd positions and $Y$ even ones. This realizes $[-P,Q]$ with a zero at the top of $X$. The union covers the missing residue because $P\ge Q+1$. These examples require asymptotically twice $\log_b m$ places for the specified nonadjacent block.

Now take $d$ even. The maxima become $P=(b^{d+1}-b)/(b+1)$ on odd positions and $Q=b^d-1-P$ on even positions. The same interval obstruction applies modulo $b^d+1$ at length $2d-1$. At length $2d$ use $X$ even and $Y$ odd to realize $[-P,Q]$. For the missing residue $Q+1$ use $X$ odd and $Y$ even, which without the boundary restriction realizes every value in $[-Q,P]$. Since $Q+1\equiv0\bmod b$ and the low digit of $X$ is zero, the low digit of $Y$ must also be zero. Thus this representation respects the boundary.

Modulo $b^d-1$ the split with $X$ even and $Y$ odd always suffices at length $2d$. Suppose $b\ge3$. To realize $b^d-2$ at length $2d-1$ requires the exact sum $X+Y=b^d-2$, since $Y<b^{d-1}$. Its digits above the units place are all $b-1$ and the units digit is $b-2>0$. No position in both words can be nonzero, since the next higher position would then have two zeros and could produce at most one, while the top position is unavailable in $Y$. Thus the digits must alternate between $X$ and $Y$ without carries. Starting with the top digit of $X$ forces the bottom digit of $Y$ to be nonzero, violating the boundary.

For $b=2$ every representative from zero through $2^d-2$ has a zero bit. Assign each run of ones alternately to $X$ and $Y$, starting the top run at the top in $X$ and the bottom run at the bottom in $X$ whenever these ends are occupied. A zero separates the runs, so these choices are compatible. This uses at most $2d-1$ positions and respects the boundary. If $d\ge4$, at length $2d-2$ the maximum possible sum is at most $(2^{d+1}+2^{d-1}-4)/3<2^d-2$. For $d=2$ the two positions give exactly zero, one and two.

**Actual binary hits for powers of two.** For $M=2^k$, $k\ge1$, every class contains a nonpalindromic width-$L$ seed hitting in at most two steps **if and only if** $H\ge\max(k,2)$.

For sufficiency choose the leading bit one, and complement every low bit other than the units bit across the mirror. The pair at index one is unequal. With units zero use center zero and no carries. With units one use center one if present, so only the two ends and possibly the center have mirror sum two. These positions are nonadjacent, which proves the two-step claim.

For necessity a one-digit input is already a palindrome. At widths two and three every odd binary word is palindromic. At width four the three-bit suffix 001 forces 1001. For $H\ge3$ prescribe $H+1$ bits by placing ones in positions $H-1,H$ for even length, or only at $H$ for odd length, with all lower bits zero. This also works at length five with the odd prescription. The middle causes a carry, so no unchanged-width output can be palindromic. If there is overflow, the low output digit is one and the next low digit would need to equal the top original column's output. Indeed, the outer sum is one and overflow forces a carry into that high column, producing zero there. The next low digit would therefore be zero. But the second low input digit is zero and the opposite digit at most one. A sum of zero would then also prevent the required carry from passing through that opposite column. Thus a palindrome at step one is impossible. The first output is odd, so its next sum is even and ends in zero. This excludes step two. A longer prescribed suffix can only restrict the choices further.

## A second digit map

Let $W_b$ sum the digits, with target $\{1,\ldots,b-1\}$. For every fixed modulus **every class at every sufficiently large width contains an input reaching that target within two iterations**. The time bound is sharp, since an input of width at least two ending in $b-1$ already has digit sum at least $b$.

For residue $a$ use the same fixed low digits and a leading 1. Put $g=\gcd(m,b-1)$ and $h=m/g$. Starting at position $k$, reserve $h-1$ disjoint adjacent pairs, initially $(1,0)$ from low to high. Replacing one by $(0,1)$ changes the integer by $(b-1)b^i$ and preserves the digit sum. Dividing the increments by $g$ gives generators modulo $h$, so the switches cover every multiple of $g$ modulo $m$.

Choose $1\le c\le g$ congruent to $a$ modulo $g$. Take the least $S=cb^j$ with $j\ge0$ and $S$ at least the current digit sum. At any width with enough unused positions, distribute the missing sum in digits of at most $b-1$. The resulting number equals its digit sum modulo $g$ since $b\equiv1\bmod g$. Thus the switches can correct the remaining difference modulo $m$, preserving the low digits. Now $W_b(W_b(x))=c$. There are finitely many classes, so their width thresholds have a common maximum. Changing the target to $\{1\}$ for $b>2$ destroys density since digit summation preserves the residue modulo $b-1$.

## Checks and context

Run `python main.py --check` in this folder. The script tests each class modulo 1 through 64 in bases 2 through 16, using both parities at the constructive width for reverse-and-add and the first width allocated by the digit-sum construction. I obtained 53,296 first hits at one step and 9,104 at two, plus 31,200 digit-sum witnesses. Among the 2,268 coprime base and modulus pairs in the block experiment, the decimal maximum of seven places occurs precisely at 199 and 201. The script also enumerates all actual one- and two-step hits at the small widths stored in the JSON. No timed-out trajectory enters these counts.

The Fourier argument is related to the affine walks of [Chung, Diaconis and Graham](https://fanchung.ucsd.edu/mypaps/fanpap/88walks.pdf) and the distribution of [integers with missing digits](https://www.sciencedirect.com/science/article/pii/S0022314X98922296). The random selectors here impose a constraint between neighboring digits. A lower bound for mixing in another walk would not imply a lower bound for coverage of every residue. The [digital root](https://mathworld.wolfram.com/DigitalRoot.html) provides the standard terminal predicate for the second example. I make no priority claim for these bounds.
