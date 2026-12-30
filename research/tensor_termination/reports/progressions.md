# Short reverse-and-add trajectories in every arithmetic progression

I asked whether a congruence condition could keep a seed away from palindromes, since multiples of an odd offset already give such an obstruction for a shortcut map. For reverse-and-add there is a construction in the opposite direction. In decimal, for instance, the last three digits of 196 agree with those of $100196$, yet $100196+691001=791197$. A class that forces an initial carry needs a second argument.

## Theorem

Fix a base $b\ge2$ and a modulus $M\ge1$. Write $M=Dm$ where every prime divisor of $D$ divides $b$ and $\gcd(m,b)=1$. Choose any $k\ge1$ such that $D\mid b^k$. At every width $L$ with

$$
H=\lfloor L/2\rfloor\ge k+2m,
$$

**every residue class modulo $M$ contains at least $b^{H-k-m}$ nonpalindromic inputs of width $L$ whose first palindrome occurs within two additions.** The time bound two is sharp in every base. I do not claim the width bound is optimal.

### Setting the residue

Number the digits $0,\ldots,L-1$ from the units end and put $\bar i=L-1-i$. Take the representative $0\le r<M$. Fix the low $k$ digits to those of $r\bmod b^k$, padded to $k$ places. Every remaining choice will preserve the residue modulo $D$. Put 1 at the highest digit, and reserve $(d_k,d_{\bar k})=(0,b-1)$ to ensure that the input is nonpalindromic.

Use the following $m-1$ low positions as switches, with none needed for $m=1$.

$$
I=\{k+1+2j:0\le j<m-1\}.
$$

Each switch initially has low digit zero. I will choose its high partner in a moment. Changing a switch to 1 increases the integer by $b^i$, a unit modulo $m$. Subset sums of these increments cover all residues modulo $m$. Indeed start with $\{0\}$. For each increment $u$ replace the current set $S$ by $S\cup(S+u)$. If this fails to increase the size then $S+u=S$. Since $u$ generates the additive group, any such nonempty set is already the whole group. At most $m-1$ increments suffice. Thus once the other digits are set, the switches give the required residue modulo $m$ and hence modulo $M$.

At every pair other than the outer pair and the switches use $d_{\bar i}=b-1-d_i$. This is consistent with the reserved unequal pair. All $H-k-m$ low positions outside the fixed digits, reserved pair and switches can be chosen independently, giving the lower bound. Distinct choices remain distinct after setting the switches.

### When the units digit is below $b-1$

Put zero at every high partner of a switch and at the center if there is one. Every mirror sum is at most $b-1$, even after setting the switches. The addition therefore has no carries and gives a palindrome. The input was nonpalindromic, so the first hit is at step one.

### When the units digit equals $b-1$

Put $b-1$ at every high partner of a switch. At an odd center put $\lfloor b/2\rfloor$. Every mirror sum now has the form

$$
s_i=b-1+z_i,\qquad z_i\in\{0,1\},\qquad z_{\bar i}=z_i,\qquad z_0=1.
$$

The two outside marks, the selected switches and their reflections, and possibly the center are the only positions with $z_i=1$. None are adjacent. The first switch is at least two columns from the end, consecutive switches are two apart and the last possible switch is at most $H-3$. These facts leave room at either parity of the width.

The outside sum $b$ starts a carry, and every subsequent column passes or renews it. The normalized output has width $L+1$ and digits

$$
y_0=0,\qquad y_i=z_i\quad(1\le i<L),\qquad y_L=1.
$$

It cannot be a palindrome. Its new outer pair sums to 1, and the remaining pairs satisfy

$$
y_i+y_{L-i}=z_i+z_{i-1}\le1,\qquad 1\le i<L.
$$

This uses the shifted reversal after overflow. It also covers a doubled center. The second addition has no carries, even for $b=2$, and yields a palindrome. This proves the bound for all choices of the switches.

### Sharpness

Consider nonpalindromic seeds ending in the written digits $1,(b-1)$, a single class modulo $b^2$. The leading digit is positive, forcing overflow. For $b\ge3$ the second mirror sum lies in $[1,b]$, excluding both values allowed by the [overflow criterion](../reverse_add/notes.md). In binary the odd input has an even sum with its reversal, so the output ends in zero. Thus one step never suffices for these nonpalindromic seeds. In decimal $1019\to10120\to12221$ illustrates the second step.

## Consequences for avoidance certificates

An infinite set $S$ that avoids palindromes at every time cannot contain an entire tail of any arithmetic progression. More strongly, suppose membership at width $L$ depends only on $n\bmod M_L$, with the accepted classes chosen separately at each width. If $S$ contains any element at that width, the theorem forces

$$
\lfloor L/2\rfloor< k_L+2m_L,
$$

where the parameters come from $M_L$ as above and $k_L$ is chosen as small as possible subject to $k_L\ge1$. In particular a fixed modulus fails, even with exact width supplied. For a test that knows only the last $j$ digits and the width, $M_L=b^j$ gives $m_L=1$. For $j\ge1$ at least $\lfloor L/2\rfloor-1$ low digits are necessary at each occupied width. Arbitrary tests that also read the leading digits or the interior are outside this bound.

For suffixes alone there is a sharper elementary bound because a hit at time zero also defeats an invariant. Given the last $H$ digits of any width $L\ge2$, if the units digit is nonzero, reflect the suffix and fill any center with zero to make a palindrome. If the units digit is zero, take the high digit 1 and every other unspecified digit zero. All mirror sums are then below $b$, so the first addition gives a palindrome. Thus any occupied width in a safe set determined by its width and a suffix requires **more than half the digits**.

The reverse-and-add map strictly increases every positive integer. Any nonempty forward-invariant set is therefore infinite. By [Cobham's theorem](https://research.ibm.com/publications/on-the-base-dependence-of-sets-of-numbers-recognizable-by-finite-automata), a set recognized by finite automata in two multiplicatively independent integer bases is eventually periodic. Consequently **no nonempty palindrome-free forward invariant for reverse-and-add can be recognized in two such bases**. The base used to define the arithmetic map is fixed here. Only the encoding of the proposed invariant changes.

For comparison the [shortcut criterion](../collatz/notes.md) characterizes precisely when an infinite avoidance set for $T_{a,1}$ can be recognized in two independent bases. The binary seed 22 and the shortcut cycle through 13 both avoid their respective targets despite the absence of an infinite eventually periodic certificate in either example. Failure of this method cannot decide the orbit of 196.

## Independent checks and scope

The [construction](../experiments/progressions.py) stores one subset for each reachable switch sum and tests the resulting integer using ordinary division and reversal. For every base 2 through 16, every modulus 1 through 32, every residue and the first covered even and odd widths, the [15,840 constructed seeds](../experiments/progressions.json) gave 13,720 first hits at step one and 2,120 at step two. The largest tested width was 131. The finite run tests one seed per triple of base, modulus and residue at each width. The multiplicity and the conclusions at all larger widths follow from the proof.

The carry-free implication and the overflow criterion have [prior treatments](../reverse_add/notes.md). I used the latter only for sharpness. The [earlier workspace argument, Claim 1.2](../../agent_results/2026-12-14_2135_antigravity/01-invariants.md) fills residues coprime to the decimal base using a free block. Here I allow base factors in the modulus and prescribe the carries so that even an incompatible low digit gives a short hit. A targeted search for arithmetic progressions, residue classes and short reverse-and-add trajectories did not establish priority for this result. The construction gives no estimate of the chance that a specified trajectory reaches one of these inputs.
