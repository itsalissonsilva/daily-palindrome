# Ordered Collatz blocks and first coefficient crossings

[Checks](check.py) · [Results](results.json) · [Earlier regular return test](../../controlled/RETURNS.md)

I use the positive shortcut map $T(2z)=z$, $T(2z+1)=3z+2$. I find that two alternating power differences recover a whole parity word, including its length, from a particular integer matrix. I then use exact congruences for repeated pieces of a word to test first descent. The result applies to words built with at most 43 instructions, each of which may copy an arbitrarily long earlier substring with overlap. The numerical threshold uses published computations indicated below.

## 1. What the two diagonal entries leave out

Read $w$ from left to right in time order, with 1 for an odd input. Let $k=|w|$, $h=|w|_1$ and $t_1<\cdots<t_h$ be the zero-based positions of its ones. Use the matrices
$$
B_0=\begin{pmatrix}1&0\\0&2\end{pmatrix},\qquad
B_1=\begin{pmatrix}3&1\\0&2\end{pmatrix},\qquad
B(w)=B_{w_{k-1}}\cdots B_{w_0}=
\begin{pmatrix}3^h&C_w\\0&2^k\end{pmatrix}.
$$
The denominator here is fixed to $2^k$. Multiplication gives
$$
C_w=\sum_{r=1}^h 3^{h-r}2^{t_r},\qquad
T^k(n)=\frac{3^h n+C_w}{2^k},\qquad
n\equiv-3^{-h}C_w\pmod{2^k}.
$$
The congruence characterizes the inputs exactly. Indeed each branch extension chooses one of two lifts because the coefficient of the unread variable after $k$ steps is odd. Every word therefore has one input class, necessarily the displayed one. The argument also applies to signed integers. See [Bernstein and Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf) for parity coordinates.

The commutator $B_1 B_0-B_0 B_1$ has just one nonzero entry, a 1 at the upper right. Consequently moving an odd step one place later by replacing $10$ with $01$ at position $j$ increases $C$ by $2^j3^b$ where $b$ counts the later ones outside the pair. The sharp bounds at fixed $(k,h)$ are
$$
3^h-2^h\le C_w\le 2^{k-h}(3^h-2^h).
$$
The two extremes put all the ones first and last respectively. At fixed $(k,h)$ even $C_w\bmod 2^k$ distinguishes all $\binom{k}{h}$ words by the input congruence. This count concerns the affine numerator acting on the **original input**. After substitution of the specific residue class the [remaining affine actions](../../residuals/COLLATZ.md) can coincide.

### Alternating power differences

For [Takemura's alternating power difference](https://arxiv.org/abs/2601.06131), the two permutation sums of this matrix are $s=3^h+2^k$ and $C=C_w$, and the signed moment at degree $m$ is $P_m=s^m-C^m$.

**Proposition 1.** Every nonempty block has first appearance degree one. The pair $(P_1,P_2)$ is a complete invariant of the chronological word, even across different positive lengths. Neither the first appearance degree nor the value of $P_1$ by itself suffices.

If $C=s$, then $n=-1$ satisfies the input congruence. Its orbit is constant at $-1$, so the word must consist entirely of ones, with $C=3^k-2^k\ne s$. Thus $P_1\ne0$, and $P_2/P_1=s+C$ recovers both $s$ and $C$ given $P_1=s-C$. For two words sharing these values, the input residues are both $-C/s$ modulo their respective powers of two, since $s$ is odd and agrees with the numerator slope modulo each denominator. The shorter word must be a prefix of the longer one. Every extension strictly increases $s$, proving equality. The words $00$ and $01$ both give $P_1=5$.

For an explicit decoder, bound the length by $2^k<s$, follow the parity orbit of any representative of $-C/s$ modulo the largest candidate power of two and stop when the strictly increasing sum equals $s$. Check the reconstructed matrix for membership. This completeness uses the stated matrix normalization and the arithmetic of the two branches. It gives no completeness result for general square matrices.

## 2. Exact decision on each block

For a first coefficient crossing at time $k$, require
$$
\rho_j=3^{h_j}/2^j>1\quad(0<j<k),\qquad \rho_k<1,
$$
where $h_j$ counts the ones in the first $j$ positions. Every proper positive prefix then raises the input. The endpoint lies strictly below $n$ precisely when
$$
n>\frac{C_w}{2^k-3^h}.
$$
Intersecting the complementary interval with the input congruence and $n\ge2$ lists all failures in that word. These threshold tests concern the actual map on integers. For example the words $11100$ and $11010$ both first cross at step five with multiplier $27/32$. Their translations in the numerator are 19 and 23. The least positive representatives are 23 and 11 respectively, and both descend. The difference in thresholds matters when a proposed controller is evaluated on an entire interval before the congruence check.

Terras's coefficient stopping time conjecture asserts that no first crossing fails for $n\ge2$. Even this assertion would leave open whether every start has a crossing. The [earlier regular return test](../../controlled/RETURNS.md) concerns rules all of whose accepted paths must obey a common progress requirement. Here the first crossing is an additional arithmetic test on a completed word.

## 3. An unbounded family of ordered words

A phrase either writes one bit or copies $L\ge1$ consecutive bits beginning at an earlier position $i$ of the same word. If writing starts at $j>i$, overlap is allowed, so the copy continues periodically with period $j-i$ for as long as requested. I count phrases in any such description, independently of how the positions and lengths are encoded.

**Theorem 2.** Every first coefficient crossing from $n\ge2$ with a description in at most 43 phrases gives strict descent. More generally, for each fixed phrase budget only finitely many failures are possible, and they can all be determined effectively.

This permits arbitrary lengths and unbounded numbers of odd runs. For instance one can write $110$, repeat it by overlap and then append zeros up to the first crossing. Each $110$ increases the coefficient by $9/8$, and all its internal prefixes increase it as well. The theorem allows copies of any earlier segment and changes of copying position. [De Jesús, Sections 4 and 5](https://hexagonmath.org/pdf/2611.00459v3#page=7) treats the repeated $110$ family and an initial square, and gives a result for at most 81 odd runs. I use the same congruence principle at arbitrary interior positions. The numerical argument below relies on [Rozier and Terracol, Corollary 5.4 and Proposition 6.3](https://arxiv.org/pdf/2502.00948), including their prior computational verification. I have not repeated that computation.

### A bound that also covers exact cycles

Write $x_j=T^j(n)$ and $A=\log_2(n+1)$. For an ordinary copy from $i$ to $j$ with $x_i\ne x_j$, equality of the next $L$ parity bits gives
$$
2^L\le |x_j-x_i|<(3/2)^j(n+1).
$$
The last estimate follows by iterating $T(x)+1\le(3/2)(x+1)$. Hence with $\mu=317/200>\log_2 3$ the next boundary satisfies
$$
j+L\le\mu j+A.\tag{1}
$$
A literal satisfies this too.

Suppose there is a failure. Stop counting at the start of the first copy with $x_i=x_j$, or at the end of the word if there is no such copy. Denote this position by $m$. In either case there is a failure with seed $N\ge n$ and crossing time $K\le m$. In the second case take the original failure. In the first case the segment from $i$ to $j$ is a cycle whose minimum $N$ is at least $n$, because all its inputs precede the first crossing. Its full multiplier is below one by the fixed point equation with positive translation. A positive cycle must contain an odd step. Starting at the minimum gives a crossing within one lap with no descent. This reduction avoids assuming distinct iterates.

For any failure $(N,K)$ write $H$ for its odd count and $\Lambda=K\log 2-H\log 3>0$, with natural logarithms. Dividing the translation formula by $3^H$ yields
$$
N\Lambda<N(e^\Lambda-1)\le\frac13\sum_{r=1}^H \rho_{t_r}^{-1}\le H/3 .
$$
Here the prefix multipliers refer to this failure and $\rho_0=1$. A failure requires $K\ge2$. Rhin's bound in the cited Proposition 6.3 gives $\Lambda\ge K^{-13.3}$, so
$$
A\le\log_2(N+1)<14.3\log_2 K.
$$
By (1) a budget of $s$ implies $K\le m\le A(\mu^s-1)/(\mu-1)$. Since $K/\log_2 K$ increases unboundedly for $K\ge3$, this gives an effective finite bound, obtainable by doubling. To enumerate failures one can now bound $n$ by $N<K^{14.3}$ and bound $m$ by the same recurrence. Simulate each bounded seed through that bound. If no crossing has occurred, only a repeated state could still contribute. In that case each further lap multiplies the coefficient by a fixed factor below one, so simulation to the crossing terminates. The phrase constraint on any resulting finite word can be checked by trying every split. This proves the finiteness and decision claim without the computational starting range.

### Reducing a budget of 43 to 130 bits

The published verification gives $N>2.8\cdot10^{19}$. I give exact constants for the remaining reductions to separate them from this input. Let $\theta=\log_2 3$ and put
$$
p=10439860591,\qquad q=6586818670,\qquad B=2\cdot10^{11}.
$$
We have $\gcd(p,q)=1$ and $0<p-q\theta<1.5\cdot10^{-11}$. If $K<p$, then $H<q$ since $q\theta>p-1$. Using $|Kq-Hp|\ge1$ gives $\Lambda>0.69(1-q\cdot1.5\cdot10^{-11})/q$. Consequently $N<H/(3\Lambda)<2.8\cdot10^{19}$, impossible. This recovers the crossing length bound also given by De Jesús.

A failing word must begin with $\ell\ge2$ ones followed by a zero. The initial 0 or 10 cases descend immediately at their crossings. We have $2^\ell\mid n+1$ by iterating the odd branch, hence $\ell\le A$. The first zero is necessarily a literal, and the initial ones require at least two phrases. Replace those ones by a literal and one overlapping copy. This preserves the budget. Its first copy compares $x_0$ and $x_1$, which are different. With at most 40 further phrases,
$$
K\le m\le\mu^{40}(A+1)+A(\mu^{40}-1)/(\mu-1).
$$
At $K=B$ even substituting $14.3\cdot38$ for $A$ gives a right side below $B$. Monotonicity of $K/\log_2 K$ excludes every $K\ge B$.

For $a=1193652440098$ and $b=753110839881$ we have $\gcd(a,b)=1$, $b>B$ and $|a-b\theta|<2\cdot10^{-13}$. The same argument gives
$$
\Lambda>0.69(1-B\cdot2\cdot10^{-13})/b,\qquad n+1\le N+1<2^{77}.
$$
Thus $\ell\le76$. The first five phrases must cover at least 130 bits. Indeed if the fifth ended by 129, at most 38 further applications of (1) could give
$$
m\le129\mu^{38}+77(\mu^{38}-1)/(\mu-1)<p.
$$
An earlier exact copy or an earlier end would likewise contradict $m\ge p$. The two rational estimates for $\theta$ are checked by summing 120 terms of $2\sum_{j\ge0}u^{2j+1}/(2j+1)$ for $u=(z-1)/(z+1)$ with $z=2,3$. The omitted tail is bounded by $2u^{241}/(241(1-u^2))$.

### Exhausting the remaining prefixes

Both bits have appeared after the first three phrases, so a later literal can be treated as a length-one copy. For every $2\le\ell\le76$, choose a source for the fourth phrase in $1^\ell0$. If it reaches bit length 130 the prefix is determined. Otherwise choose its ending boundary $j<130$ and any source $0\le i<j$ for a fifth phrase that continues to length 130.

For the exact calculation use $h_j$ as before and set
$$
c_j=-\sum_{t<j,\ w_t=1}2^t3^{-h_{t+1}}\pmod{2^{130}}.
$$
For the last copy put $u=2^{j-i}3^{h_i-h_j}$. The copied interval $[i,j)$ contributes $c_j-c_i$, and each further repetition multiplies this by $u$. Hence the entire 130-bit input residue is
$$
c_j+(c_j-c_i)u/(1-u)\pmod{2^{130}}.
$$
The denominator is odd and all terms past the required length vanish modulo $2^{130}$. This gives one test per choice, regardless of the copied length. Among 3,000 fourth-phrase completions and 20,568,425 fifth-phrase choices, **none** has least nonnegative input residue below $2^{77}$. This contradicts the seed bound and proves Theorem 2.

## Reproduction and limits

Run the following from the directory containing this report.

~~~text
python -B check.py
~~~

The default check recomputes [results.json](results.json) without writing. It verifies the scale inequalities, compares the repeat formula with direct parity iteration on every source in every binary prefix of lengths one through nine, and exhausts the indicated copies. The word rows give length, number of different matrices, number of first crossings and number of failing seeds. They check all words through length 14.

The threshold 43 is a proved budget under the stated published inputs. The calculation gives no matching failing example at any larger budget. It also does not bound how many phrases are required for an arbitrary trajectory, and it does not prove universal termination.
