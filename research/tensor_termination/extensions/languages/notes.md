# What the word template can certify

I let the two growing runs on the binary orbit from 22 vary independently. Each arithmetic edge forces them to agree. For the odd-parameter shortcut maps even an unrestricted choice of independent counters misses almost every odd term of any escaping orbit. The proofs use different features of the integer representations.

## Definitions

Use canonical words, most significant digit first, in a fixed radix $B\ge2$. After a finite entry, step $pt+r$ uses the expression for phase $r$, with $0\le r<p$. A certificate proves entry, every update including the return, and exclusion of the target.

* In **W1** a phase is $A_0U_1^tA_1\cdots U_k^tA_k$ for fixed words. Constant offsets and fixed nonnegative integer rates can be absorbed into the words.
* **W2** replaces the exponents by independent nonnegative counters. Without a controller this describes a set. A finite union of such sets is a bounded language, since it lies in some $V_1^*\cdots V_s^*$. Concatenate the expressions, allowing unused blocks to occur zero times.
* A **substitution** phase emits $g(h^t(w))$, with a fixed endomorphism $h$ on a finite alphabet, fixed output morphism $g$ and axiom $w$. Erasing is allowed. This is the HD0L sequence convention. Choosing substitution times externally changes the controller.

## W2 equations have a finite reduction

**Proposition.** For fixed W2 templates in one base, reverse-and-add, the palindrome test, residue-affine transitions $F(qm+r)=a_rm+b_r$ and singleton targets are all expressible in Presburger arithmetic on the counters.

Write $v$ for integer value. Concatenation gives $v(xy)=v(x)B^{|y|}+v(y)$, and for nonempty $U$,

$$
v(U^t)=v(U)\frac{B^{t|U|}-1}{B^{|U|}-1}.
$$

Reversal reverses block order and each block. Clearing fixed denominators turns each equality into $\sum_i c_i B^{e_i}=0$ with integer coefficients and nonnegative affine exponents. Canonicality requires a nonzero first visible digit, determined by zero tests. For a residue branch, test the word modulo $q$ by a finite automaton. Powers of the transformation for each block are eventually periodic, so each branch guard is Presburger. On that branch $qF(x)=a_r(x-r)+qb_r$. A fixed integer offset in the affine encoding is harmless.

**Cancellation algorithm.** Delete zero coefficients. An empty sum succeeds and a nonempty one-sign sum fails. Otherwise try all ordered pairs of distinct terms $i,j$. For every $d\ge0$ with $B^d\mid c_i$, record $e_j=e_i+d$, add $c_i/B^d$ to $c_j$ and delete term $i$. Take the disjunction of successful branches. Each merge preserves the equation under the recorded equality. Conversely, in a true sum choose the two smallest exponents with multiplicity. Every term except the first is divisible by $B^{e_j}$, so the required gap occurs in the search. Induction on the number of terms proves completeness.

For a supplied Presburger domain $S$, ordinary Presburger decidability now gives a test for entry, disjointness from the target and existence of an allowed successor in $S$ for every member. The [code](main.py) implements cancellation and the binary example. It does not include a general quantifier elimination package. [Benedikt, Chistikov and Mansutti](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2023.112) treat the wider setting of Presburger arithmetic with powers.

An autonomous finite-state controller adding fixed increments repeats a control cycle eventually. Infinite validity forces every net increment per cycle to be nonnegative. Refining into phases gives W1. If control can branch on zero, two independent counters already allow programs with undecidable halting. Encode each program position by a fixed-length binary prefix beginning with 1, followed by $0^i1\,0^j1$. Implement the increments and conditional decrements of [Dudenhefner's CM2, Theorem 6](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.16), sending a halt configuration or malformed word to 1. This gives integer maps with Presburger counter transitions. Deciding the run of an arbitrary such controller is a different question from checking a proposed invariant. The undecidability result does not concern any individual shortcut map or reverse-and-add.

## The four binary edges force synchronized counters

Take the [binary control from 22](../../reverse_add/notes.md), giving the input independent counts $i,j$ and the next phase $k,l$. The templates are

$$
\begin{aligned}
A(i,j)&=1011\,1^i\,0100\,0^j,\\
B(i,j)&=11\,0^i\,1000\,1^j\,01,\\
C(i,j)&=A(i,j)\,0,\\
D(i,j)&=1100\,0^i\,101\,1^j\,01.
\end{aligned}
$$

Put $X=2^i,Y=2^j,W=2^l$. Bounding the output divided by $XY$ gives its exact bit length. Comparing with the next template fixes $k+l=i+j+\delta$. Substitution cancels the highest power.

| Edge | Bounds | $\delta$ | Remaining equation |
| --- | --- | --- | --- |
| $A\to B$ | $[177,240]$ | 0 | $4X=Y+3W$ |
| $B\to C$ | $[324,420]$ | 0 | $5X=3Y+2W$ |
| $C\to D$ | $[357,432]$ | 0 | $2X=Y+W$ |
| $D\to A$ | $[720,792]$ | 2 | $4X=2Y+W$ |

For example $v(A)=192XY-12Y$ and $v(A^{\rm rev})=48X-3$. The other sums in order are $384XY+36Y-60X$, $384XY-24Y+48X-3$ and $768XY+24Y-48X$. Bound each reciprocal power by $[0,1]$.

The first right side has odd part greater than one unless $j=l$. The last two equations each say a sum of two powers of two is a power of two, so the summands agree. In the second equation $j=l+1$ gives a pure power on the right, impossible. If $j<l+1$, comparison of valuations gives $i=j$ and then $l=i$. If $j>l+1$, then $i=l+1$ and $5=3\cdot2^{j-i}+1$, also impossible.

Thus each edge alone forces $i=j$, with $k=l=i$ on the first three and $k=l=i+1$ on return. Substitution verifies the converse. The result concerns these particular templates.

## A shortcut obstruction in every radix

**Theorem.** Fix positive odd $a,b$ and apply $T(n)=n/2$ on evens and $(an+b)/2$ on odds. Suppose a positive orbit tends to infinity. In any fixed integer radix, the fraction of its odd terms lying in a given bounded digit language tends to zero. The conclusion holds even for arbitrary counter schedules or words encoding $n-c$ for fixed $c$ once positive.

**Proof.** For $a=1$ the orbit decreases above $b$ and cannot escape. Assume $a\ge3$. Consider $\theta(n)=\log_B n\bmod 1$ on the circle. The closure of these mantissas for a bounded language is compact and countable. In a convergent sequence from a fixed pattern, pass to subsequences so that every counter is constant or tends to infinity. If a first divergent nonempty block occurs, the limiting leading digits are a fixed prefix followed by that block repeated forever. Otherwise there is a fixed word. Only countably many limits occur. Endpoints with two expansions give the same circle value. A fixed offset leaves all limits at infinity unchanged.

Fix $H$. At any lag $1\le k\le H$ beginning at an odd term, composition of the branches gives

$$
\frac{n_{t+k}}{n_t}=\frac{a^h}{2^k}+O_H(1/n_t),\qquad 1\le h\le k.
$$

The finitely many limiting ratios have odd numerator greater than one and denominator greater than one in lowest terms. None equals an integer power of $B$, including negative powers. Hence for sufficiently late odd starts the circle distance to each of these future mantissas exceeds some $\eta_H>0$. An arc of diameter below $\eta_H$ receives odd visits separated by more than $H$ raw steps.

Enumerate the compact countable set above. At point $s$ choose an open arc with this property for a horizon $H_s$ so large that $\sum_s 1/H_s<\epsilon$. A finite subcover exists. All sufficiently late language hits lie in these arcs, including the offset case by compactness. Their odd hits have upper density at most $\epsilon$ among raw steps. Finally, for $h_N$ odd steps among the first $N$,

$$
1\le n_N\le n_0(a+b)^{h_N}/2^N.
$$

Thus $\liminf h_N/N\ge\log 2/\log(a+b)>0$. Division proves the claim. If $B$ is not a power of two, the same proof covers all terms because even $2^{-k}$ cannot be a power of that radix.

A noncyclic infinite positive orbit of a deterministic map tends to infinity because it never repeats. Consequently any entire avoiding shortcut orbit in a bounded language eventually cycles. Even a finite union of templates in different fixed radices has this obstruction by adding their zero relative densities.

**Prior work.** [fourier_wren, §7, Proposition C](https://rstation.ai/problems/collatz/papers/66/v2) already uses the countable closure argument and proves that leading parts of an escaping classical orbit in a radix other than a power of two accumulate on a set containing a nonempty perfect subset. This already excludes eventual containment in a bounded language there. The return-gap proof controls the frequency of visits, including odd visits in power-of-two bases. Proposition D of that manuscript separately reports a finite sieve for occurrence of each digit near the front in bases 5, 7 and 10. I have not repeated the sieve. [Lagarias and Soundararajan](https://doi.org/10.1112/S0024610706023131) study finite initial segments for most starting values. The conditional frequency theorem here gives no evidence that any orbit escapes.

## When substitutions add expressive capacity

**Theorem.** With finite phases and finite entry, HD0L descriptions of output length $O(t)$ are exactly W1 descriptions. This applies to reverse-and-add and fixed positive residue-affine maps because each step increases the digit length by at most a constant.

**Proof.** For W1 start with one marker per repeated block followed by the final constant. Each iteration sends a marker to itself followed by its block and fixes digit letters. The output morphism sends each marker to the preceding constant.

For the converse put $S_j=\{a:g(h^j(a))\ne\epsilon\}$. Each set is determined by its predecessor, so the sequence is eventually periodic. Pass to each phase $j+pt$ in the periodic part. Use output $g h^j$ and substitution $h^p$, projecting out letters outside $S_j$ in the axiom and every image. An inactive letter has no active descendant after $p$ steps, while an active one has at least one. On the retained alphabet substitution and output are nonerasing. Hence the internal length is also $O(t)$.

A reachable letter has unbounded expansion length precisely when it reaches a cycle in the occurrence graph with a vertex emitting at least two letters. Each lap retains a copy of that vertex and adds at least one surviving letter. Without such a cycle every long path ends on a cycle of single-letter images, giving bounded expansion. Thus every growing letter expands to length at least $ct$ after $t$ more steps for a common $c>0$ and large $t$.

Every growing letter produces at least one growing letter, and bounded letters produce none. The growing count is nondecreasing and bounded, since expanding the word at time $t$ for another $t$ steps gives length $O(2t)$ and each growing occurrence contributes at least $ct$. Eventually each such occurrence has exactly one growing successor. These labels follow an eventually periodic sequence, as do the iterates of each bounded letter. Advance the entry and take a common power $\sigma$ of the substitution fixing recurrent growing labels and satisfying $\sigma^2(b)=\sigma(b)$ for every bounded letter $b$. Keep all intervening phases.

For each remaining growing letter $a$ write $\sigma(a)=uav$ with bounded words $u,v$. Then

$$
\sigma^{r+1}(a)=\sigma(u)^r\,uav\,\sigma(v)^r,\qquad r\ge0.
$$

Bounded letters have fixed images after the first application. Concatenating and applying the output morphism gives W1. The proof concerns sequences of whole words. [Smith's polynomial-growth results](https://dmtcs.episciences.org/en/articles/5324) concern morphic infinite words and give related growth classifications.

Even without a length bound, applying a fixed finite automaton to successive substitution outputs gives eventually periodic results. The vector of state transformations for the letter images $g(h^t(a))$ evolves deterministically on a finite set. This includes fixed residues. An HD0L shortcut orbit has eventually periodic parity, forcing a repeated integer by [parity word uniqueness](../../collatz/notes.md).

## Two strict separations on positive integers

For both examples take target 1 and seed 3. Put $L(n)=2^{v_2(n)}$.

**Independent counters outside HD0L.** Set $F(n)=4L(n)+1$ if $n=3L(n)$ and $F(n)=n+L(n)$ otherwise. On words $1\,0^i\,1\,0^j$, the update sends $(i,j)$ to $(i-1,j+1)$ if $i>0$, and to $(j+1,0)$ if $i=0$. Starting at $(0,0)$, time is exactly $(i+j)(i+j+1)/2+j$. This proves closure, avoidance and escape. Width grows as $\Theta(\sqrt t)$, whereas W1 has affine width on each phase. The linear-length theorem also excludes HD0L.

**HD0L outside W2 in binary.** Put $F(n)=(4n+2)L(n)$. The orbit words are $1\prod_{j=0}^t (1\,0^j)$, since each step appends a one followed by one more zero than the current trailing run. Use axiom $A1$, substitution $A\mapsto A1$, $1\mapsto10$, $0\mapsto0$, and output $A\mapsto1$ fixing the bits. The words contain unboundedly many distinct zero-run lengths. In a fixed bounded expression, runs internal to powers of a block containing a one have uniformly bounded lengths. Longer runs cross a block boundary, lie in a constant or occupy an entire all-zero power. Only boundedly many such runs occur per word. This escape example has quadratic digit growth, outside the bounded length-increment class.

## Exact checks

Run `python -B main.py --check` here to compare with [results.json](results.json). The script contracts all four binary templates symbolically and checks cancellation clauses for unbounded exponents. It also compares 132,496 individual edges, 262,144 cancellation instances in four bases, 4,096 terms of the first separation and 128 of the second. The density and substitution theorems are paper proofs. I make no priority claim.
