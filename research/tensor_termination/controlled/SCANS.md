# Fixed-width scans with unbounded pending actions

[Report](REPORT.md) · [Two adjustable fields](BOUNDARY.md) · [Read-only replay](scans/check.py)

A scan keeps its bit width $L$ until it stops or returns. At width $L$ its positions are $0\le x<N=2^L$. High zeros are data, for instance under a protected delimiter. There are finitely many controls. Each live vertex $(p,x)$ offers finitely many edges

$$
(p,x)\longrightarrow(q,x+c\bmod N)
$$

with signed constants from a fixed finite set, guarded by regular predicates on the entire padded word. Regular terminal vertices have no outgoing edges and may carry a return label. Every other vertex has a successor. A terminal entry costs zero steps. Width zero gives one position. No assumption bounds the sum of the increments.

**Uniform theorem.** The following relations are effectively regular on equal-width binary words read in parallel, over all widths at once.

* Reachability of an indicated controlled position, and first return to a specified exit label and output word.
* Weak termination, meaning at least one terminating path, and strong termination, meaning every path terminates.
* Existence of an infinite path and unboundedness of the lengths of finite paths to an indicated exit. These are distinct tests.

Consequently all these properties are decidable for a single start and under existential or universal quantification over any supplied regular set of starts. Projection permits a variable endpoint. For instance a system can have unboundedly many iterations on the full collection of widths while terminating strongly at every width.

## 1. Reading a graph of $2^L$ positions in $L$ digits

Build one product automaton for the guards and terminal tests, reading high bits first. Its state colors each position in the line $0,\ldots,N-1$. Mark the queried positions, allowing coincidence. Over this colored finite line, each edge is definable by testing its source color and taking a fixed number of cyclic successors or predecessors. This works even if a jump wraps several times.

Reachability is definable in monadic second-order logic on the line. Quantify one set of positions per control and require the endpoint to belong to every tuple of sets containing the source and closed under edges. The actual reachable set proves the converse. A nonempty return to a vertex uses one edge and then ordinary reachability. An infinite path exists exactly when a reachable vertex has such a return, by finiteness at each width. Finite paths to a specified exit have unbounded lengths precisely when this vertex can also reach that exit. For one direction repeat the circuit before taking the exit. For the other, a path with at least $|P|N$ edges must repeat a controlled position. The [finite-word MSO theorem](https://courses.grainger.illinois.edu/cs498mv/fa2018/MSOonWords.pdf) therefore gives a finite automaton on the colored line.

To avoid expanding that line, take its automaton's transition monoid. For every guard state $s$ and subset $J$ of query marks store the monoid value $V(s,J)$ of the current level below $s$ with just those marks present. At depth zero the level consists of the single color $s$ carrying all marks in $J$. Read the query coordinates **low bit first**. If $D$ consists of the marks whose next bit is one, update simultaneously by

$$
V'(s,J)=V(\delta(s,0),J\setminus D)\ V(\delta(s,1),J\cap D).
$$

The new digit is the most significant digit of the level just built. It divides that level into two consecutive halves, proving the update by induction. At the root use the initial guard state and all marks. The table takes only finitely many values. Leading zeros in the original numerical order must be processed, since they double the size of the graph. This construction uses the level recurrence related to [automatic sequences and uniform morphisms](https://cs.uwaterloo.ca/~shallit/Talks/cant22-m.pdf). It also works under any uniformly synchronous bijective change of coordinates with regular inverse, by translating guards and endpoints. For example complementing alternate bit positions conjugates the signed odometer to ordinary increment. The construction also accepts any fixed number of immutable equal-width tracks read by the guard automaton in parallel with the moving field. In each update the next external bits enter both child transitions unchanged. Allowing two tracks to move independently changes the answer, as the [two-field reduction](BOUNDARY.md) shows.

## 2. Deciding whether the lifted pending exponent is bounded

For an initial regular set, write $m$ for the **integer** sum of increments from entry to an arbitrary finite prefix. Thus $y=x+m\bmod N$ only specifies a residue. There is an algorithm returning the exact supremum of $|m|$, including infinity. Take zero for an empty initial set.

First compute the regular relation of reachable pairs $(x,y)$ with allowed entry. The smaller cyclic distance $d(x,y)=\min(z,(-z)\bmod N)$, with $z=(y-x)\bmod N$, has a regular graph by ordinary carry, borrow and comparison. Project onto the distance field and remove high zeros. If this regular language is infinite, the distances and therefore $|m|$ are unbounded. Otherwise let $K$ be the largest distance and $C=\max |c|$, using zero for empty sets.

For $N>2K+C$ all reachable integer prefix sums lie in the disjoint intervals $kN+[-K,K]$. They start in the central interval and cannot cross a gap greater than $C$. Thus $|m|=d(x,y)$ on those widths. Use the same regular-language computation restricted to these widths to find their exact maximum. There are only finitely many smaller widths. At each, a reachable directed cycle of nonzero integer sum makes the answer infinite. Otherwise repeated vertices can be removed without changing the sum. Enumerating simple paths from allowed starts suffices to compute the remaining maximum. A test of residues alone would miss a repeated wrap on a single small width.

This theorem concerns all prefixes in one fixed-width scan. If the same physical register is used again after a push or pop, the integer coordinate may change meaning.

### A width-by-width dichotomy for worst time

**Corollary.** On any regular set of entries, partition widths effectively into three ultimately periodic sets. In the first, some execution is infinite. In the second, every duration is bounded by one constant independent of width. In the third the maximum time at width $L$ lies between $c\,2^L$ and $|P|2^L$ for a computable $c>0$. Empty entry sets receive maximum zero.

The first width set is regular after projection onto lengths. On the remaining widths take a high-first DFA of $Q$ states for the **padded** distance language above, before removing high zeros. Let $D_L$ be the largest admitted distance at length $L$, or zero if none. If $D_L<2^Q$, the controlled vertices reachable from each start fit in at most $|P|(2^{Q+1}+1)$ possibilities. Strong termination excludes repetition. This is the second set.

If $D_L\ge2^Q$, its word has at least $Q$ digits after its first 1. Those digits contain a loop of length $b\le Q$ along the accepting computation. If there were $Q^2+Q$ or more leading zeros, their run would enter a cycle of length $a\le Q$ within $Q$ steps. Delete $b$ laps of that cycle and insert $a$ extra laps of the lower loop. Acceptance and total length are preserved, but the first 1 moves earlier, contradicting maximality. Thus $D_L\ge2^{L-Q^2-Q}$. Reaching that distance takes at least $D_L/\max(1,C)$ steps. The upper bound follows by counting vertices. This third width set is regular by asking for some distance at least $2^Q$ and projecting to lengths. Unary regular languages are ultimately periodic. The dichotomy concerns the maximum over all allowed entries at a width. It need not describe every individual run.

In particular, under strong termination an unbounded worst time cannot have strictly intermediate polynomial growth on all widths. A common finite bound, when one exists, can be minimized by testing for paths of each fixed length up to the supplied bound via regular composition.

## 3. Exact time readers

**General scans.** The [implementation](scans/check.py) uses interval composition in place of translating logic to automata. Subdivide fixed jumps into single moves with auxiliary controls if needed, charging the original step once. Dummy states follow finite chains. For a segment record paths from either end in each control, or the marked source, to either outgoing boundary, any terminal, a marked terminal or a reporting sink accessible at zero cost from every vertex. This last sink measures the lengths of arbitrary prefixes. Only boundary crossings connect adjacent segments.

For each allowed pair retain the shortest and supremal length, permitting an infinite upper end. Union takes the smaller lower end and larger upper end. Concatenation adds endpoints. An empty relation is separate. To eliminate an internal vertex, join each incoming path to each outgoing path with zero or more returns at that vertex. If a positive return exists the upper end is infinite. Otherwise repeating contributes nothing. This is exact by cutting paths at successive visits. Join the two halves along their common boundary and finally identify the outer outgoing ports with the opposite incoming ports for cyclic wrap. Source and reporting edges are one-way. The same level recurrence works with these weighted summaries.

For unit costs an infinite upper end at the arbitrary-prefix sink detects an infinite execution. For an exit it detects arbitrarily late finite hits of that exit. Capping each finite endpoint at one retains all these Boolean questions. Uncapped, the recurrence takes $O(L+1)$ arithmetic operations for a fixed controller and query format. Each finite endpoint fits in $O(L+1)$ bits by the simple-path bound on the corresponding interval graph. This is a fixed-size nonlinear update on integer registers.

**Deterministic scans.** A stronger representation is possible here. On the terminating domain the elapsed time is the number of reachable live vertices, since a repeated vertex would prevent a hit. Intersect reachability with the regular terminating domain and the live test. For each control take a deterministic automaton on the pair $(x,y)$ for this relation. For each input bit of $x$ sum its two transition matrices over the possibilities for the corresponding bit of $y$. The resulting ordinary nonnegative integer matrix product counts the accepted endpoints. Sum the readers over controls. This gives the exact first-passage time with a zero extension off the terminating domain, whose separate flag distinguishes immediate hits. The use of counting automata follows the approach of [Charlier, Rampersad and Shallit](https://arxiv.org/abs/1102.3698).

### A single choice can break linear time representation

**Separation.** There is a strongly terminating scan with one nondeterministic choice whose shortest and longest times both fail to admit any finite ordinary real matrix reader on input digits.

Use words of width $2n$ with $n\ge1$. From zero choose one of two controls in a single stationary step. Sweep positions in increasing order, charging one step per position. From the all-ones word wrap to zero and enter a terminal control. A selected position takes an additional stationary step before advancing, implemented by a separate control. Odd widths and width zero can stop immediately. Arbitrary internal starts still finish by the next wrap.

Read the position in bit pairs. Multiply the labels of $00,01,10,11$, respectively $1,1,\mathrm i,0$. The product takes only five values, so these are regular guards. One sweep selects value 1 and the other selects $-1$. Their counts $a_n,b_n$ satisfy

$$
a_n-b_n=\Re((2+\mathrm i)^n),\qquad a_n+b_n=(3^n+1)/2,
$$

by summing the products and by counting the nonzero products with an even number of factors $\mathrm i$. The two durations are $1+4^n+a_n$ and $1+4^n+b_n$. A linear reader on $0^{2n}$ satisfies a constant-coefficient recurrence by Cayley-Hamilton. Since the sum of the durations satisfies one, such a reader for either extremum would give a recurrence for $|\Re((2+\mathrm i)^n)|$.

Write $\theta=\arg(2+\mathrm i)$. The ratio $\theta/\pi$ is irrational, since otherwise $2\cos(2\theta)=6/5$ would be a rational algebraic integer. Dividing a purported recurrence by $(\sqrt5)^n$ and using the density of $n\theta$ modulo $2\pi$ gives an identity

$$
\sum_{j=0}^d c_j(\sqrt5)^j|\cos(t+j\theta)|=0
$$

for all $t$. At a zero of the $j$th cosine just that term has a derivative jump, forcing $c_j=0$ for every $j$. This contradiction proves both failures. The absolute-value obstruction is also covered by [Byszewski, Graff and Ward, Lemma 4.7](https://doi.org/10.1112/blms.12531). A regular selector of the faster branch on these inputs would have ultimately periodic choices. The same irrational rotation visits both signs infinitely often along every arithmetic progression, ruling this out too.

## 4. Returning to a stack

Allow a prefix rule to invoke a scan on the older protected field $Z$. During the call the width stays fixed. Require each finite return to supply a label and a field $Y$ belonging to a specified finite library $Y=f(Z)$ for which the outer [finite-return theorem](../classification/RETURN_ALGEBRA_EXTENSION.md) applies. Identity alone suffices. For length-preserving synchronous library actions this interface is checkable by regular inclusion against the union of their graphs. A label may also stop the whole system.

For each label and action intersect the actual return graph with $Y=f(Z)$ and project onto $Z$. The resulting regular guard enables exactly that outer macro step. Every divergent call is represented by a separate option to enter a live self-loop. Thus every finite macro execution expands to a real execution, and an infinite one either realizes a divergent call or concatenates infinitely many finite calls. Require an actual entry step per invocation to exclude infinitely many zero-step invocations. Conversely cutting a real execution at returns gives precisely these alternatives. Strong and weak termination therefore transfer, even when the pending sum inside a scan has no uniform bound. For arbitrary internal starts, separately apply the scan relations from every internal control and compose each possible exit with the outer regular success or failure predicate. The library obligation is needed for calls from outer entries. An internal start only needs its first exit tested against that predicate.

**Deterministic timing for identity returns.** Suppose the outer system uses ordinary finite-control prefix replacement, regular suffix tests and identity returns, and terminates universally. Each annotated head has a finite deterministic computation until it exposes the old suffix or stops. The annotated child graph is acyclic, so the list of calls and literal prefix extensions within one such computation has a uniform finite bound. Each call duration on a fixed prefix followed by the original suffix has an ordinary linear reader by §3, with the fixed prefix absorbed into the reader. Summing those costs and the fixed outer charges gives a reader for the contribution of that annotated head. Stopping can be followed by free cleanup of the rest.

To sum over original positions, a weighted reader checks the unique consistent suffix annotations, propagates the unique exit control from each preceding head and selects one position whose contribution to evaluate. It runs that head's reader on the remaining suffix while still checking annotations. Sum over the single selected position, including a bottom marker if used. This yields an ordinary nonnegative integer reader for total time. It does not assert a max-plus linear time bound. The general decision transfer above needs neither determinism nor this timing refinement.

Allowing arbitrary automatic output relations between scans would exceed the argument. The [two-counter odometer construction](../residuals/ODOMETER.md) changes the stored mask on return and alternates scans with length changes. Each individual fixed-width scan is decidable. Passing the changed mask into the next computation is what defeats unrestricted composition.

## 5. Replayed examples

The deterministic example stops at position zero in control $P$. Elsewhere advance one place unless the field has no adjacent ones. On such a field take the detour $(P,x)\to(A,x-1)\to(B,x)\to(P,x+1)$, always modulo $N$. The visit to zero in any intermediate control is live. Starting from 1 at width $L\ge1$ takes

$$
2^L+2F_{L+2}-3
$$

steps, since $F_{L+2}$ words of length $L$ have no adjacent ones, including zero, with $F_0=0,F_1=1$. The integer sum of movements is $2^L-1$. At width 100 the exact time is 1,267,650,602,082,974,785,882,861,203,725.

In the mixed example also allow direct advance and an immediate exit at every nonzero $P$ position. Add a move to a permanent trap at $x=N/2$ and a stationary self-loop in $P$ at $x=N/4$, where these positions exist. For entry in $P$ the exact classifications are

| Property | Condition |
| --- | --- |
| Weak termination | Always |
| Strong termination | $x=0$ or $2x>N$ |
| Exit at $y$ | $y=0$ or $0<x\le y$ |
| Unbounded finite hitting times | $0<4x\le N$ |

An exit at zero is the original hit. Between a quarter and a half of the width's numerical range, excluding the quarter and including the half, an infinite trap is accessible but all finite hits have bounded times.

Run `python -B scans/check.py` from the parent directory. The [output](scans/results.json) stores both finite readers. Each transition column uses $x$-bit plus twice $y$-bit, low digits first. Outputs are weak, strong, exit at $y$, and unbounded finite hitting times in that order. Closing the transition tables gave 14 and 49 states, without minimization. Equality with the claimed formulas was checked over all widths by finite products of 49 and 83 reachable states. The script also compares the uncapped times for 1,365 ordered pairs per example through width five with direct iteration of reachable configuration sets, evaluates widths 10, 50 and 100, and counts all paired-digit labels through nine pairs. The finite runs verify the constructions on those controls. The general statements above are proofs. I make no priority claim.
