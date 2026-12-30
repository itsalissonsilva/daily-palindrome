# What unbounded growth rules out for classical Collatz

[Classification](REPORT.md) · [Return synthesis](RETURNS.md) · [Coverage](COVERAGE.md) · [First descent calculation](AFFINE.md)

I use $T(2z)=z$ and $T(2z+1)=3z+2$ with target 1, on positive integers. Every shortcut step on an odd input includes the obligatory first halving. This convention preserves the question of reaching 1. The results concern three different objects, the two-variable orbit relation, the transformation from input digits to parities, and the score at a selected return.

## 1. There is no synchronized finite envelope even on terminating starts

For each $k\ge2$ set
$$
m=3^{k-1},\qquad u=(2^m+1)/3^k,\qquad n_k=2^k u-1 .
$$
These are positive integers. Starting from $2\equiv-1\bmod3$, cubing at each stage gains a factor of three in the divisibility of $2^m+1$. In fact if $v=2^m\equiv-1\bmod3$ then $v^2-v+1=3\bmod9$, so the gain is exactly one. The number $u$ is odd.

Induction on the first $k$ steps gives
$$
T^i n_k=3^i2^{k-i}u-1\quad (0\le i\le k).
$$
Each input before time $k$ is odd and greater than 1. The last value is $2^m$, which reaches 1 after $m$ halvings. Thus $n_k$ has an explicitly terminating orbit with peak
$$
P_k=2^m=(3/2)^k(n_k+1)-1>(3/2)^k n_k.
$$

| $k$ | Start | Peak | Steps to 1 |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 8 | 5 |
| 3 | 151 | 512 | 12 |
| 4 | 26,512,143 | 134,217,728 | 31 |

**Theorem 1.** In every integer base $q\ge2$, no synchronized relation $E(x,y)$ can have both of the following properties, even if imposed only on the displayed starts.

* The fiber at each $n_k$ is finite.
* That fiber contains the peak $P_k$.

Indeed the [finite-fiber length argument](RAY.md) bounds the excess output length of any synchronized relation by a constant at every input having a finite fiber. It suffices to pump a loop in the extra high output digits while the input is padded. This bound implies $y/x$ is uniformly bounded for positive $x,y$, contrary to the formula for $P_k$.

In particular no synchronized automaton in any one common base can describe exact reachability, even if it is allowed arbitrary answers on nonterminating starts. This applies both to stopping at 1 and to continuing through the cycle $1,2$. It also excludes a synchronized peak function and any synchronized finite-valued overapproximation of reachable values valid on terminating starts. A synchronized change of input and output coordinates with synchronized inverse would compose back to such a relation. More generally bounded additive distortion of both digit lengths still contradicts the length bound for a finite-valued envelope in the new coordinates.

The same obstruction applies to a proposed implementation by the [one-coordinate theorem](RAY.md) that uniformly records every visited value with synchronized entry and decoding and finite decoded fibers at these starts. A single Collatz step and each fixed finite number of steps do have synchronized graphs, by fixed-coefficient arithmetic. The issue arises when the number of steps is unrestricted. This proves nothing about regularity of the unary set of starts reaching 1.

For comparison, [Dhiman and Pandey](https://arxiv.org/abs/2602.06066) study nondefinability in the multiplier radix for a family including the classical map. The proof here uses the classical terminating family to test all radices and one-sided finite envelopes. The length estimate is the local form of [Khoussainov, Nies, Rubin and Stephan, Proposition 3.1](https://www.cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitations.pdf#page=4).

## 2. Changing to parity coordinates does not give a finite reader

On infinite low-first binary streams, write $Q(n)$ for the parity stream of $n,Tn,\ldots$ without stopping. The first $k$ output bits are a permutation of the input prefixes of length $k$, by the [parity bijection](RETURNS.md). This makes $Q$ a homeomorphism of binary streams conjugating $T$ to the one-sided shift. See [Bernstein and Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf).

For $0\le r<2^k$ write
$$T^k(2^k z+r)=3^{h(r)}z+C_r,\qquad C_r=T^k(r),$$
using $T(0)=0$. The section of $Q$ at $r$ is the function $z\mapsto Q(3^{h(r)}z+C_r)$. Since $Q$ is injective, the number of different continuation functions is exactly the number of different affine pairs, not merely the $k+1$ possible multipliers. The [earlier growth proof](../residuals/COLLATZ.md) gives exponential growth. At depth ten there are 438 different continuations among 1,024 prefixes. A finite reader of the synchronous graph of all paired prefixes would have finitely many continuation languages, a contradiction.

Restricting these prefix pairs to starts that ultimately terminate does not remove a single pair. For $h>0$, $C_r$ is a unit modulo 3. The last odd step gives residue 2 modulo 3 and subsequent halvings preserve nondivisibility. The exact divisibility calculation in Section 1 gives 2 order $2\cdot3^{h-1}$ modulo $3^h$, by induction on $h$, so its powers run through every unit. Choose arbitrarily large $j$ with $2^j\equiv C_r\bmod 3^h$ and take $z=(2^j-C_r)/3^h$. For $h=0$ there is no congruence restriction. These starts follow the desired prefix and reach a power of two. They can be taken so large that the first $k$ steps avoid 1.

Nor can another continuous conjugacy $H$ to the shift have a finite-state digit implementation with fixed bounded anticipation. Otherwise $QH^{-1}$ would commute with the shift, and its first bit would depend on a bounded initial window by compactness. Commutation applies that same window rule at every position. Composing with $H$ would give $Q$ a finite-state implementation with bounded anticipation. Its equal-length prefix graph would be regular by buffering and guessing the fixed extra digits, which contradicts the continuation count. This argument concerns continuous stream conjugacies. It does not exclude nonlocal symbolic or arithmetic descriptions.

## 3. Adaptive choices within a fixed horizon

Consider $R(n)=f(\operatorname{digits}_q n)$ bounded below and unbounded above, with $|f(uv)-f(u)-f(v)|\le D$ on every pair of digit words. A bounded correction on canonical words can always be extended by zero elsewhere and absorbed into the defect.

**Theorem 2.** For every fixed positive integer $K$ there are arbitrarily large $n$ with
$$R(T^j n)>R(n)\qquad(1\le j\le K).$$
Thus even a controller allowed to inspect all $K$ candidate values and make an arbitrary choice cannot force nonincrease at every sufficiently large start.

Suppose instead that a nonincreasing choice always exists above some threshold. Restrict the input to $n=2^K M-1$. Each candidate is $3^j2^{K-j}M-1$, and each slope ratio $(3/2)^j$ is multiplicatively independent of every integer radix. The [finite-alternative rigidity theorem](RIGIDITY.md) therefore forces
$$R(n)=\mu\log_q n+O(1),\qquad \mu>0.$$
Now start on the terminating family of Section 1 with $k>K$. Make successive nonincreasing choices while at least $K$ initial odd steps remain. Every selected point stays above the original start and the last selected time exceeds $k-K$. The ratio to the original start is at least $(3/2)^{k-K}$. This contradicts the bounded error formula with nonincreasing endpoint scores as $k$ grows. The hypothesis in this proof concerns all sufficiently large starts, since the rigidity argument uses full progressions. The final contradiction uses terminating starts only.

The class includes the following examples.

* Real digit weights and weighted counts of fixed finite windows, in any fixed radix. Only a bounded number of windows cross a join. Arbitrary bounded boundary corrections are allowed.
* Max-plus products of a finite digit alphabet of square matrices whose entries are **all finite**, with fixed finite initial and final weights. To join two optimal paths adjust the end of the first to the start of the second. This changes only a final transition and boundary charges by bounded amounts. Cutting an optimal joined path proves the reverse bound. Empty words contribute a fixed constant.
* Logarithms of strictly positive ordinary matrix products evaluated between fixed strictly positive vectors. At a join write the scalar as a dot product of the two intermediate vectors. Every component of the left vector is a uniformly positive fraction of its sum, by the last positive matrix and the finite alphabet, also allowing the empty product. Thus the dot product is comparable by fixed constants to the product of separate scores before taking logarithms.

For a positive integer-valued matrix score a strict decrease at some step within $K$ for every large start already forces unboundedness. On large powers of two one can chain arbitrarily many such drops before reaching the small region. Taking logarithms then gives the contradiction. Zeros in ordinary matrices and forbidden transitions in max-plus matrices can destroy the join estimate. The theorem does not cover arbitrary weighted automata.

[An online manuscript on binary scores](https://rstation.ai/problems/collatz/papers/208) gives a stronger time scale for its binary window and valuation class. [Work on ternary windows](https://rstation.ai/problems/collatz/papers/189/v1) studies a different drift condition. My argument here uses a fixed horizon, all integer radices and an assumption on joining words. No priority claim is made.

## 4. Beyond bounded horizons

The [regular return theorem](RETURNS.md) removes the bound on the waiting time when all accepted segments of a finite observation rule must be sound. The [one-counter construction](COVERAGE.md) gives a uniform drop on a density-one family with genuinely unbounded waits. It certifies progress on actual trajectories and leaves universal crossing open.

For a given odd start, a separate [first-run criterion](AFFINE.md) decides exactly whether the first odd run and its immediately following halvings already give descent. If $n+1=2^k t$ with $t$ odd and $n>1$, put $r=\lceil k\log_2(3/2)\rceil$. The answer is positive precisely when $3^kt\equiv1\bmod 2^r$, with first descent at time $k+r$. No forced step is used in this criterion. The modified programs elsewhere in that chapter are separate examples.
