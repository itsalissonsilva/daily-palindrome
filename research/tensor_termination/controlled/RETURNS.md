# A decision test for regular Collatz returns

[Classification](REPORT.md) · [Rigidity proof](RIGIDITY.md) · [Optimal readers](COVERAGE.md) · [Other classical consequences](COLLATZ.md)

Use the shortcut map
$$T(2z)=z,\qquad T(2z+1)=3z+2$$
on positive integers. The terminal state is 1. I extend the formula through 1 when defining traces. A **return** is a nonempty finite segment selected by a controller as a place to compare ranks. It need not revisit the initial value. The selection rule can leave starts uncovered, and it can allow several returns from one start. Every allowed return has to satisfy the comparison.

## 1. Exact scope of the test

Fix an integer $M\ge1$. A rule reads the parities of the successive inputs to $T$, and it may also read the residues of the visited values modulo $M$, including the endpoint. Any regular language of these observations is allowed. A finite set of controller labels can specify which rule applies at entry and which label is returned. A fresh segment starts its own reader at that next label. A finite list of moduli can be combined using their least common multiple.

A score in radix $q\ge2$ has the form
$$R_p(n)=f(\operatorname{digits}_q n)+E_p(n),\qquad |E_p(n)|\le D_0,$$
where $p$ is the label, $f$ is common to the labels and
$$|f(uv)-f(u)-f(v)|\le D$$
on all digit words. Require the scores to be bounded below and unbounded above. A comparison is sound if for every sufficiently large starting value, **every** selected return $(p,n)\to(r,T^k n)$ satisfies $R_r(T^k n)\le R_p(n)$, unless it already visits 1. The threshold is common to all lengths and labels. A fixed finite exceptional target works as well.

Form a finite automaton for the parity words of all **feasible concatenations** of one or more such returns, with matching labels and observations. Trim it to the states on accepting paths. Assign an even edge factor $1/2$ and an odd edge factor $3/2$. Eliminate empty transitions first.

**Theorem 1.** The following are equivalent.

1. A sound comparison exists in this class for some radix.
2. Every directed cycle of the trimmed automaton has product strictly below one.
3. One can compute positive rational weights $W_p(n)$ depending only on $p$ and $n$ modulo a fixed integer, and a constant $\delta>0$, such that the scores $\log(W_p(n)n)$ decrease by at least $\delta$ on every selected return from every sufficiently large start.

In particular the positive answer works for **every** radix. The weights can be scaled to give integer ranks $W_p(n)n$ with strict descent. Testing simple cycles needs only integer comparisons $3^h<2^k$ for $h$ odd letters in $k$ steps. Polynomial-time cycle detection is also possible by maximizing products on closed walks of lengths up to the state count. This concerns the size of the constructed automaton.

The criterion decides existence of a ranking for a specified family of returns. Coverage of the starts by those returns is a different question.

## 2. Why feasibility is regular

For a word $w$ of $k$ parities containing $h$ ones, its starting values form one class modulo $2^k$. Along that class
$$T^k n=\lambda(w)n+\beta(w),\qquad \lambda(w)=3^h/2^k.$$
At each step changing the next unconstrained binary digit toggles the next parity since the remaining multiplier is odd. This proves the bijection by induction and gives a finite decoding table from any fixed number $s$ of successive parities to the current residue modulo $2^s$. This is the finite version of the [Bernstein and Lagarias parity conjugacy](https://websites.umich.edu/lagarias/doc/bernstein.pdf).

There is a small construction for the feasibility automaton. Increase $M$ to $\operatorname{lcm}(M,2)$ if necessary and lift all guards. Compile each return reader into edges between finite states, with boundary states for the controller labels. An edge consumes one step and can test the parity and both the old and new residues. The last step of a segment can nondeterministically enter its designated boundary state when acceptance is possible. Use fresh internal states for each reader. Thus a nonempty path between boundary states describes a concatenation. All boundary states are possible starts and ends.

Take the product of the states with $r=n\bmod M$. For a source residue $r$ the only possible next residues are
$$T(r)\bmod M,\qquad (T(r)+M/2)\bmod M,$$
where $T(0)=0$ in this calculation. Keep the edges meeting their guards. Trim to vertices reachable from a boundary and able to reach a boundary. Isolated boundaries may stay. If a literal nonempty-word reader is desired, duplicate initial states to require at least one step before acceptance.

Every path of length $k$ in this graph is realized on a full progression $n=2^k M z+r_0$ for some $r_0$. Indeed, at length zero start with the given residue class. If the claim holds after $i$ steps with $h$ odd, the current value varies by $3^h M$ per unit of $z$. The parity is fixed and the next value varies by an odd multiple of $M/2$. Splitting $z$ by parity gives exactly the two allowed successor classes, each with the required new input period. Thus local compatibility suffices for arbitrary finite paths. All visited values have positive integer leading coefficients in the final parameter, so arbitrarily large realizations avoid any fixed finite target through all the cuts.

## 3. Necessity

Suppose some feasible return contains an odd step. Fix one realization pattern on a progression as above. Bounded label corrections and the sound comparison give the one-alternative hypothesis of the [digit rigidity theorem](RIGIDITY.md). The ratio of its two leading coefficients is $3^h/2^k$ with $h,k>0$. Every positive power has both numerator and denominator greater than one in lowest terms. It cannot equal an integral power of any integer radix, including a negative power.

Consequently $f(w)=\mu|w|+O(1)$ uniformly, with $\mu>0$ by the two bounds on the score. Equivalently
$$R_p(n)=\mu\log_q n+O(1)$$
uniformly in $p,n$. For any fixed feasible concatenation choose realizations so large that every cut is above the comparison threshold. The nonincrease inequalities telescope **without** accumulating an error at each cut. Comparing just the initial and final scores now bounds the ratio of final to initial values by one constant independent of the chosen concatenation. Letting the starting value tend to infinity bounds $\lambda(w)$ by that same constant on the whole language.

A cycle with product greater than one on an accepting path could be pumped arbitrarily often, contradicting this bound. A nonempty cycle cannot have product exactly one since $3^h\ne2^k$ for $k>0$. If no return contains an odd step, all cycles already have product below one. This proves necessity, including the empty-language case.

## 4. Constructing the weights

Use the trimmed residue graph of Section 2. Choose a rational $a>1$ close enough to one that multiplying every edge factor by $a$ still leaves all simple cycles strictly contracting. At each vertex $u$ let $W_u$ be the maximum rescaled product along paths starting there, including the empty path. Deleting cycles shows a simple path attains it. For every edge $u\to v$ of factor $\lambda$,
$$a\lambda W_v\le W_u.$$
All weights are rational. At boundaries write $W_p(n)=W_{(p,n\bmod M)}$. The controller therefore needs no further residue refinement.

Put $w=\min W_u$, $B=\max W_u$, and $Y=W_u n$. Each edge adds either zero or $1/2$ to its linear part, hence $Y'\le a^{-1}Y+B/2$. After any nonempty allowed path
$$Y_{\rm end}\le a^{-1}Y_{\rm start}+C,\qquad C=\frac{B}{2(1-a^{-1})}.$$
For $n>C/(w(\eta-a^{-1}))$ with $\eta=(1+a^{-1})/2$, this gives $Y_{\rm end}\le\eta Y_{\rm start}$. Taking logarithms gives the uniform decrease. Since $\log n$ differs from $\log(q)$ times canonical digit length by a bounded amount, this is a score of the required type. The same estimate bounds all intermediate numerical excursions relative to the starting value on any selected concatenation.

The [synthesis code](returns.py) tries $a=1+2^{-j}$ for successive $j\ge1$, computing maximum rescaled products for paths of length at most $i$ by iteration. Stabilization by the vertex count gives the inequalities directly. Strict contraction of the original cycles guarantees a successful trial. A rejecting certificate is a closed walk with too many odd edges. The code reports the residue graph's integer weights, comparison ratio and a sufficient threshold in each positive example. A separate finite check can lower this threshold.

### Termination of the selected dynamics

View each completed return as an edge of a new transition system. An entry with no return stops. This is a mathematical relation and does not charge time for failed attempts to find a return. From a literal input one can construct its finite reachable graph on successful paths under the positive test, since every intermediate $Y$ is at most $Y_0+C$. Enumerate the bounded controlled vertices, impose the terminal convention, and compute reachability between successive boundary visits. This decides both weak and strong termination of this system. From **all** boundary labels and all inputs, existence of an infinite sequence of returns reduces to finding a directed cycle visiting a boundary in $Y\le C$. Indeed an infinite concatenation has a repeated boundary configuration by boundedness. Taking a maximum around the resulting cycle gives $Y_{\max}\le a^{-1}Y_{\max}+B/2$, and every such cycle supplies an infinite sequence. This is a decision procedure even when the affine multiplier on the unread digits is unbounded over inputs.

A monitor that keeps running while waiting for an accepted prefix has an additional possible divergence, namely waiting forever. The selected dynamics omits it. The coverage obstruction below prevents using the finite theorem alone to certify all classical trajectories.

### Extension to other odd multipliers

The same proof works for a finite collection of positive integer rules $2z+d\mapsto a_e z+b_e$ with positive **odd** $a_e$, finite controller labels, residue guards and a common digit score up to bounded corrections. Use edge factors $a_e/2$ and replace $1/2$ in the error estimate by $\max_e|b_e-d a_e/2|$. Local feasibility uses oddness exactly as before. If any feasible segment uses $a_e>1$, its slope has an odd numerator greater than one and a power of two in the denominator, so rigidity applies. Otherwise every cycle contracts already. This extends the decision theorem for rankings and for successful concatenations. The all-ones coverage obstruction below uses the actual classical odd branch.

## 5. Applications

**Parity alone, one entry label.** Every binary word can occur. Every accepted return can therefore be repeated any finite number of times. The criterion simplifies to
$$\boxed{\text{every accepted word }w\text{ satisfies }3^{|w|_1}<2^{|w|}.}$$
Necessity follows by repetition. For sufficiency an expanding cycle in the trimmed single-return reader could be pumped until an accepted word violated the inequality. All its cycles contract, so the maximum factor over nonempty accepted words is attained among finitely many simple paths or simple returns to the starting state. It is strictly below one. The suffix estimate from Section 4 bounds the additive term uniformly, so $n$ itself strictly decreases above a fixed threshold. This proves sufficiency directly. An automaton can instead test the language of concatenations as in Theorem 1.

**A four-state reader on actual classical steps.** Accept an even step immediately, or accept an odd step followed by an even step. Reject two initial odd steps. These four states are the initial state, the state after one odd step and the two sinks. At an accepted odd-even pair $n\equiv1\bmod4$ and $T^2 n=(3n+1)/4<n$ for $n>1$. Even inputs above 1 also decrease. Coverage is $3/4$. For every $J\ge1$ and $z\ge1$, the input $4^J z+1$ admits $J$ successive odd-even returns and ends them at $3^J z+1$. Thus even this small reader has pending multipliers as large as desired on real nonterminal trajectories.

**A compensated increase.** At one label accept a single odd step only when $n\equiv1\bmod4$, and accept a single even step at every even $n$. The odd step ends at an even integer, so two odd steps cannot be consecutive in a feasible concatenation. The product per odd-even pair is $3/4$. The weights $W(n)=7/4$ for odd $n$ and $1$ for even $n$ give strict decrease for all selected steps above 2. Permitting odd steps at every odd integer adds the expanding all-ones cycle. The test then excludes every score in the class, in every radix.

**Coverage obstruction.** Suppose the trimmed automaton for feasible concatenations has $S$ states. No accepted word can begin with $S$ ones. Otherwise some state repeats during that prefix, giving an expanding cycle. In particular the rule misses the entire cylinder
$$n\equiv-1\pmod{2^S}$$
as first entries, apart from any separate finite terminal convention. For an empty language take $S=1$. These inputs have density $2^{-S}$ and include arbitrarily large [explicit terminating examples](COLLATZ.md). The same argument works using a smaller automaton for the feasible single returns, whose slopes are bounded by Section 3. This rules out even density-one coverage by a fixed sound finite reader. The [coverage calculation](COVERAGE.md) quantifies the cost of approximating it and gives a one-counter rule attaining density one.
