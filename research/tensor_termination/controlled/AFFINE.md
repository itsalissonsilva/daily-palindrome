# Affine control with unbounded suffix actions

[Verification](affine/check.py) · [Results](affine/results.json) · [Earlier section calculation](../residuals/COLLATZ.md)

I can decide termination for a class of finite control programs even when the multiplier acting on the unread digits grows exponentially. The test uses the change in the value of the integer, which also accounts for the digits consumed. At the boundary where the product of the slopes is one, I keep the residue of a weighted integer to decide which cycles can actually repeat.

For the shortcut Collatz map I obtain a sharp first descent test through the first odd run and the even run that follows it. A related program that forces halvings after fixed excursions terminates from every input at the smallest reset count giving uniform contraction. The proof of the uniform statement uses an explicit lower bound for linear forms in logarithms.

## 1. A finite test including neutral cycles

Take a finite control set, positive integers and total rules
$$
F_p(2z+d)=(q_e,a_e z+b_e),\qquad e=(p,d),\quad d\in\{0,1\}.
$$
The coefficients are integral, $a_e\ge1$, and every output is positive. Thus $b_e\ge1$ for $d=1$ and $a_e+b_e\ge1$ for $d=0$. Each control has a regular terminal set $H_p$ in canonical binary. Check it at time zero and after every step. For the analysis I extend the dynamics through terminal configurations using the same rules.

At any chosen depth $m\ge0$, write $D=2^m$ and make a graph with vertices $u=(p,n\bmod D)$. Insert the actual transitions on representatives $1\le n\le 2D$, retaining parallel edges. Adding $2D$ to the source changes the output by $a_eD$, so this gives exactly the individual edges. Write
$$
n'=\alpha_e n+\beta_e,\qquad \alpha_e=a_e/2,\quad \beta_e=b_e-d a_e/2.
$$

**Theorem 1.** Suppose every directed cycle has product of the $\alpha_e$ at most one. For this class one can decide whether a given start reaches its terminal set and whether every positive start in every control does. Every unrestricted trajectory is eventually periodic or, in each phase of a finite cycle, eventually an increasing arithmetic progression. Time to the finite region or a repeating residue cycle is $O(1+\log n)$. When the terminal sets are finite, any finite stopping time is also $O(1+\log n)$. For regular sets the corresponding bound is $O(n)$ and can be attained.

**Weights.** It suffices to test simple cycles. Let $v_u$ be the maximum product along paths from $u$, including the empty path. Deleting a cycle never decreases the product, so a simple path attains the maximum. Scaling these rationals by twice a common denominator gives positive even integers $w_u$ with $w_v\alpha_e\le w_u$ on $u\to v$. Conversely multiplying these inequalities around a cycle proves necessity for such weights. In the coordinate $y=w_u n$ the update is
$$
y'=\lambda_e y+c_e,\qquad
\lambda_e=w_v\alpha_e/w_u\le1,\qquad c_e=w_v\beta_e\in\mathbb Z.
$$
Call an edge tight when $\lambda_e=1$ and strict otherwise. Each cycle of tight edges has $\prod a_e=2^{\text{length}}$, so all its multipliers must be powers of two.

**Which tight cycles repeat.** Take $M=2D\operatorname{lcm}_u w_u$. A node is a vertex $u$ and a class of $y\bmod M$ consistent with $y=w_u n$ and the specified residue of $n$. Every node contains arbitrarily large starts, and its class determines $n\bmod 2D$, hence the actual edge and the next vertex. For a tight edge keep the unique successor with residue $y+c_e\bmod M$. Leave a strict edge without a successor in this auxiliary graph, since division may require an additional bit.

Each directed cycle of this partial function repeats for every positive member of any of its nodes. One lap adds $\delta=\sum c_e$, a multiple of $M$. If $\delta$ were negative, iteration would violate positivity. Zero therefore gives periodic trajectories and positive drift gives arithmetic progressions in every phase. Conversely a trajectory using tight edges forever must reach such a cycle.

**Finite region.** Let $L$ count nodes, $C=\max(0,\max c_e)$ and $\lambda_*$ be the largest strict factor, using zero when none exists. Until the run enters a tight cycle, successive strict outputs are separated by at most $L$ steps, as is the first strict output from the start. Across any such segment, the last step is strict and
$$
y_{\rm end}\le \lambda_* y_{\rm start}+LC.
$$
Thus after $j$ segments the bound is $\lambda_*^j y_0+LC/(1-\lambda_*)$. Once $y$ at a segment boundary is at most
$$
R=1+\left\lfloor LC/(1-\lambda_*)\right\rfloor
$$
it stays at most $R$ at successive boundaries and at most $R+LC$ between them. This proves the logarithmic entry bound, including the case $\lambda_*=0$. In a cycle containing a strict edge the maximum of the strict outputs is itself at most $LC/(1-\lambda_*)$. Consequently enumerating the transitions within $w_u n\le R+LC$ finds every cycle of this kind. Any one avoiding the terminal sets disproves universal termination.

**Terminal tests on a tight cycle.** Fix a starting node on the cycle and let $s_i$ be the partial sums of $c_e$ before phase $i$, including $s_0=0$. Among its positive members $y$, form the set $U$ for which at some phase $i$ of one lap
$$
y+s_i=w_{u_i}n_i,\qquad n_i\in H_{p_i}.
$$
These are regular tests. The equation with fixed coefficients uses bounded carries on low-first binary words, and projection after padding the shorter word gives the required set. This uses the usual closure properties of [automatic presentations](https://www.cs.ox.ac.uk/people/vince.barany/BGRsurvey.pdf). With zero drift check whether $U$ contains the entire node. With positive drift split the node modulo $\delta$. A class has all starts terminating exactly when its intersection with $U$ is infinite, since every start visits every later member of that class at successive lap boundaries. For a particular start check the intersection at or above that start. Emptiness, inclusion and infinitude are decidable by finite automata. A single chosen node per cycle suffices for universality since every phase visits it.

This finishes the decision procedure. For the time estimates, an infinite regular set of positive integers contains a sequence with bounded ratios between consecutive terms, obtained by repeating a nonempty loop in an accepted canonical word. In each infinite class just considered the next hit therefore costs at most $O(1+y)$ steps. For a finite intersection all hits in that class have a fixed upper bound. Before reaching the cycle, $y$ grows at most by $C$ per step, so the asserted bounds follow. The rule $n\mapsto n+1$ stopped at powers of two needs $2^j-1$ steps from $2^j+1$ for $j\ge1$.

For finite targets the all-start test simplifies. Any tight cycle contains sufficiently large starts to avoid the targets in every phase forever. Otherwise only the bounded cycles need inspection. This argument quantifies over **all controls and positive inputs**. It does not decide whether a specified infinite source subset reaches a bad cycle.

### Small checks at the boundary

Keep the even branch $2z\mapsto z$, stop at 1 and vary the odd branch. The last two rows require more than the original control graph to pass the slope test.

| Odd output | Depth used | Behavior |
| --- | ---: | --- |
| $2z+1$ | 0 | Every odd value is fixed. |
| $2z+2$ | 0 | The next value is even. Every input reaches 1. |
| $2z+3$ | 0 | Odd values increase by two. |
| $4z+2$ | 1 | Every odd value returns in two steps. |
| $4z+4$ | 2 | Two halvings after an odd step give $z+1$. Every input reaches 1. |

## 2. A characterization of uniform contraction

For the full dynamics the following are equivalent.

1. There are $K>0$ and $0<\rho<1$ with $n_t\le K\rho^t n_0+K$ for every input, control and time.
2. For some $h\ge1$ every realizable path of length $h$ has slope product strictly below one.
3. At some finite residue depth every graph cycle has slope product strictly below one.

For the first implication choose $h$ with $K\rho^h<1$. A path of length $h$ realized at $n$ has the same branch decisions at $n+2^h j$ for every $j\ge0$, since each step loses at most one bit of congruence. Dividing by the initial size and letting $j$ grow bounds the product by $K\rho^h$. For the second implication take depth $h$. Along any abstract path of $h$ edges, a real input in its first vertex agrees with the successive representative inputs modulo $2^{h-i}$ at time $i<h$. It therefore uses the prescribed branch, even if the final refined vertex differs. Repeating a graph cycle of length $l$ abstractly $h$ times gives $l$ consecutive blocks each with product below one. Finally if all graph cycles are strict, no tight cycle exists in the lift of Theorem 1. Every $L$ consecutive steps then include a strict step. Iterating $y_{t+L}\le\lambda_*y_t+LC$ gives the first condition. The same reasoning proves that in any successful nonexpansion test, absence of lifted tight cycles is equivalent to uniform contraction, since an actual tight cycle allows arbitrarily large nondecreasing lap values.

Depth search gives a semidecision in general. With **all multipliers odd**, depth zero decides uniform contraction. Indeed for each prescribed path of $h$ branch decisions there is one class of inputs modulo $2^h$. After $i$ decisions the remaining variable $z$ in $n=r+2^i z$ has coefficient $A_i=\prod_{j<i}a_j$ in $n_i$. Its oddness allows exactly one choice of the next bit of $z$ for either desired parity. This extends the classical [parity conjugacy](https://websites.umich.edu/lagarias/doc/bernstein.pdf) argument to finite control. A cycle of product at least one can now repeat to any finite length along sufficiently large inputs, contradicting condition 1. With odd coefficients equality to one is impossible on a nonempty cycle.

The same path calculation decides a different question about the residual actions $z\mapsto A_i z+B_i$ on unread digits. With odd multipliers these actions are unbounded over all starts exactly when some control cycle contains $a_e>1$. Repeating that cycle gives unbounded $A_i$, even with finite targets, since at any fixed horizon all intermediate values grow with the initial lift. Otherwise all products are bounded by a simple path maximum $P$. For $0\le r<2^i$ the constant term is bounded in absolute value by
$$
P+P\max_e|\beta_e|\sum_{j=0}^{i-1}2^{-j}\le P(1+2\max_e|\beta_e|).
$$
Here each additive term is multiplied by the slope product of its remaining subpath. This leaves finitely many integer coefficient pairs. In particular a cycle can force exponential growth of the action on the unread input and uniform contraction of the physical integer at the same time.

For odd multipliers one can also compute the best exponential rate. Let $\mu$ be the largest geometric mean of the slopes on a simple cycle, and suppose $\mu<1$. Divide each slope by $\mu$ and apply the same maximum path construction to the rescaled graph. It bounds every product on $t$ steps by $B\mu^t$ for a constant $B$, so the contribution of the additive terms is bounded by $B\max_e|\beta_e|/(1-\mu)$. Thus $\rho=\mu$ is admissible in condition 1. A maximizing cycle repeated any number of times has arbitrarily large input witnesses by the parity argument. Taking the leading coefficient on those progressions excludes every smaller rate.

## 3. Exact excursions and forced halvings

Let $a\ge3$ be odd. Perform $k\ge1$ shortcut steps of $T_{a,a-2}$, then $r\ge0$ forced floor halvings, repeating with a phase counter and stopping at 1. For $a=3$ the active part is exactly classical Collatz in the shortcut convention. A forced halving on an odd number changes that dynamics. Shifting to $x=n+1$ gives total positive rules with targets $\{1,2\}$, where the extra target represents zero. During the active part use
$$
x\mapsto\begin{cases}
ax/2& x\text{ even},\\
(x+1)/2& x\text{ odd}.
\end{cases}
$$
Each reset uses $\lceil x/2\rceil$. The largest slope of a block is $\lambda=a^k/2^{k+r}$, attained on $2^k\mid x$. From Section 2 uniform contraction holds precisely when $\lambda<1$.

**Theorem 2.** Suppose $\Delta=2^{k+r}-a^k>0$, and set $\tau=\lceil3/2^k\rceil$. Every input in every phase terminates exactly when
$$
\Delta\tau\ge 2^r.
$$
The complete list of nonterminal cycles, measured at the start of the active part, consists of the fixed block inputs
$$
x=2^k t,\qquad \tau\le t\le\left\lfloor(2^r-1)/\Delta\right\rfloor .
$$

Indeed, on a surviving block with an odd active input $u\ge3$, that step attains at most $(u+1)/(au)\le4/(3a)$ of the maximal factor. Every other active step is bounded by $a/2$, hence after the resets the output is at most $\lceil 4\lambda x/(3a)\rceil<x$ for $x\ge3$. The active inputs are all even exactly when $x=2^k t$, since $a$ is odd. The full block then gives
$$
\left\lceil a^k t/2^r\right\rceil=x-\left\lfloor\Delta t/2^r\right\rfloor.
$$
In the equality case the intermediate values are all at least $x$, so these are genuine surviving cycles. Every other block stops or strictly decreases. Any initial phase reaches a block boundary or stops.

For example $a=7,k=1,r=2$ gives slope $7/8$ and still admits $4\to14\to7\to4$ in shifted coordinates. One reset beyond the minimum for contraction always suffices, since then $\lambda<1/2$ and every surviving block gives at most $\lceil\lambda x\rceil<x$.

The pending multiplier in the terminating cases is unbounded. Starting with $x=2^{(k+r)J}t$ for any $t\ge3$, the first $J$ blocks follow the even branches and the value at boundary $j\le J$ is $a^{kj}2^{(k+r)(J-j)}t$. At $j=J$ the multiplier on the remaining variable is $a^{kJ}$. Every one of these branches survives through its stated horizon. Even if powers of two can be shifted separately, infinitely many odd parts remain. Fixing $t=3$ and increasing $J$ also shows that the logarithmic stopping time bound of Theorem 1 is sharp.

## 4. Sharp threshold for the classical multiplier

Write $r_k=\lceil k\log_2(3/2)\rceil$. The smallest reset count for uniform contraction is $r_k$. I show it already gives strict descent at **every** surviving block, including the rounding in the reset. This establishes termination even for a sequence of blocks with arbitrary positive $k$ chosen anew and $r\ge r_k$. If $r<r_k$, arbitrarily many consecutive blocks can strictly increase on the even shifted inputs above. This rules out any bounded horizon for descent in block values at those parameters. It leaves universal termination below the threshold undecided here.

**Gap estimate.** Put $r=r_k$, $s=k+r$, $\theta=\log_2 3$ and $d=s-k\theta\in(0,1)$. For $k\ge2$ it suffices to prove
$$
1-3^k/2^s\ge 2^{-k}.
$$
For $k=1$ the factor $\tau=2$ gives equality in Theorem 2. I use the following finite certificate together with a logarithmic lower bound.

* For $1\le k\le63$ take $s$ to be the binary length of $3^k$ and check $(2^s-3^k)\tau\ge2^{s-k}$ by integer arithmetic.
* Let $K=10^{12}$, $m=157337933342942527$ and $N=99269183511505125$. The checker verifies $\gcd(m,N)=1$, $K<N<2^{59}$ and $|N\theta-m|<1/(2K)$. For $64\le k\le K$ we have $|sN-km|\ge1$, hence $d>1/(2N)$. Concavity gives $1-2^{-d}\ge d/2>2^{-k}$. To certify the rational inequality I bound $\log z$ for $z=2,3$ by the first 120 terms of $2\sum_{j\ge0}u^{2j+1}/(2j+1)$ with $u=(z-1)/(z+1)$ and remainder between zero and $2u^{241}/(241(1-u^2))$, then divide the resulting intervals.
* For $k>K$ use [Matveev's bound as stated by Ddamulira, Gómez and Luca, Theorem 2](https://arxiv.org/pdf/1707.07519#page=4) for the nonzero $3^k2^{-s}-1$ in degree one with $B=2k$ and both height bounds $A_i=2$. Since $s\le2k$ and $1.4\cdot30^5\cdot2^{4.5}\cdot4<10^{10}$, this gives
$$
\log(1-3^k/2^s)>-10^{10}(1+\log(2k))>-k\log 2 .
$$
The last inequality holds at $K$ by $\log(2K)<30$ and $\log 2>1/2$, and the difference increases thereafter.

**An exact application without changing classical Collatz.** For any odd $n>1$, write $n+1=2^k t$ with $t$ odd. There are exactly $k$ initial odd steps, ending at $3^k t-1$. Write $j=\nu_2(3^k t-1)$. Strict descent below $n$ before or at the end of this first even run occurs exactly when
$$
j\ge r_k,\qquad\text{equivalently}\qquad t\equiv 3^{-k}\pmod{2^{r_k}}.
$$
When it occurs the first descent time is exactly $k+r_k$. Indeed at any $0\le i\le j$ the actual shifted value after $k+i$ steps is $(3^k t-1)/2^i+1$. For $i<r_k$ this exceeds $2^k t$ since $3^k>2^{k+i}$. At $i=r_k$ all resets in the proof are lawful halvings and the gap estimate gives strict descent. The earlier odd steps all increase.

In this one-run calculation, equality after the even run would already amount to a one-cycle, covered by Steiner's result as discussed by [Simons and de Weger, Section 1](https://www.impan.pl/shop/publication/transaction/download/product/82263?download.pdf=). I used the gap estimate because the forced resets in Section 3 also round inputs where those divisions are inexact. Failure of the congruence leaves the later odd runs to be analyzed. Arbitrarily long initial increases, for example at $2^k-1$ with $k\ge2$, also exclude uniform contraction for the unmodified map at every finite residue depth. None of these statements proves classical termination.

## Reproduction

From the controlled directory run

~~~text
python -B affine/check.py
~~~

The default run recomputes the examples and compares them byte for byte with [results.json](affine/results.json). It implements the finite target checks for the displayed programs, verifies the rational interval certificate, checks 240 schedules on 245,784 block inputs and checks 1,525 first runs through $k=256$. These tests cover concrete examples of the graph construction. The regular terminal extension is proved above, and the large exponent estimate uses the cited theorem.
