# From Takemura's moments to closed walks

[Classification](REPORT.md) · [Oriented census](orientations.csv) · [Results](walks.json) · [Pairing audit](pairings.json)

One can use a square to match each row to a distinct column, or use the column of one step as the row of the next. In the latter interpretation the indices are states and the entries are transition weights. The difference is visible in the coefficients of a single determinant.

## 1. A fourth moment for the internal classes of normal squares

Write
$$
E_M(t)=[\exp(t M_{ij})],\qquad D_M(z,t)=\det(I-zE_M(t)),\qquad
K_4(M)=\left.\frac{d^4}{dt^4}D_M(1,t)\right|_{t=0}.
$$
Exponentiation acts on each entry. The identity lies **outside** that operation. For [Takemura's alternating power differences](https://arxiv.org/abs/2601.06131), the $m$th derivative of $\det E_M(t)$ at zero gives the signed $m$th moment. This determinant is the top coefficient in $z$ up to $(-1)^n$. Expanding by principal minors gives
$$K_4(M)=\sum_{\emptyset\ne S\subseteq\{1,2,3,4\}}(-1)^{|S|}
\sum_{\sigma\in\operatorname{Sym}(S)}
\operatorname{sgn}(\sigma)\left(\sum_{i\in S}M_{i,\sigma(i)}\right)^4.$$
These 64 terms can be evaluated with integers. The proper subsets allow states that are absent from a return. Keep the sign and the original entries $1,\ldots,16$.

An oriented normal magic square here uses each of those integers once, has common line sum 34 and retains its given row and column order. Write $M\sim N$ if
$$N=P M P^{-1}\quad\text{or}\quad N=P M^{\mathsf T}P^{-1}$$
for one permutation matrix $P$. These operations relabel the state set at both ends and optionally reverse every arrow. We compare magic endpoints, since arbitrary relabeling can change the anti-diagonal. Transposition preserves closed walks in aggregate. It can change a specified start and exit problem.

**Exhaustive theorem at order four.** The following are equivalent on all 7,040 oriented normal squares.

1. $M\sim N$.
2. Every length has identical histograms of total weights on rooted closed walks, summed over the possible roots.
3. $D_M(z,t)=D_N(z,t)$.
4. $K_4(M)=K_4(N)$.

There are **296 classes**. Relabeling and reversal preserve walks, the equivalence of 2 and 3 is proved for general graphs below, and 3 implies 4 directly. The last implication is a finite exhaustive proof. Sort the states by increasing diagonal entry, possible uniquely by distinctness. Take the lexicographically lesser of that matrix and its transpose. These are canonical keys for the stated relation. The [enumerator](walks.py) finds 296 keys, 296 integers $K_4$ and exactly 296 joint pairs. This proves injectivity on the quotient. The sum of the signed histograms of the four principal three-by-three determinants also separates the 296 classes, as does the collection of simple directed cycle histograms by length. The [results](walks.json) include the joint counts and the fifth moment of the three-by-three coefficient. No such completeness is claimed for arbitrary matrices.

When the direction of time must be retained, use the bit $[M_{12}<M_{21}]$ after diagonal sorting, before taking the lesser key. Transposition always toggles it, giving **592 classes** under simultaneous relabeling alone.

### How much moment information is necessary?

| Order | One signed derivative at $z=1$ | Every coefficient in $z$ and every derivative through this order |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 76 | 83 |
| 3 | 254 | 259 |
| 4 | **296** | **296** |

Even arbitrary processing of the full data through order three cannot separate all classes. For example these two diagonally sorted comparison keys agree to order three as polynomials in $z$.
$$
\begin{pmatrix}1&11&16&6\\14&8&3&9\\7&13&10&4\\12&2&5&15\end{pmatrix},
\qquad
\begin{pmatrix}1&12&7&14\\13&8&11&2\\16&5&10&3\\4&9&6&15\end{pmatrix}.
$$
Their fourth derivatives at $z=1$ are 1,069,486 and 851,758. Sorted keys need not themselves satisfy the second diagonal equation. This proves minimality of order four within the stated derivative hierarchy. Centering the entries before taking derivatives can change the result.

### Comparison with Takemura's classification

| First appearance | Dihedral representatives | Groups by absolute first value within degree | Full signed histograms | Classes up to relabeling and transpose | Pairs under the order-32 group |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 240 | 11 | 48 | 120 | 60 |
| 4 | 624 | 39 | 50 | 168 | 156 |
| Infinite | 16 | 1 | 1 | 8 | 4 |
| Total | 880 | 51 | 99 | 296 | 220 |

The first two numerical columns reproduce [Takemura, Sections 6 and 7](https://arxiv.org/html/2601.06131v1). The third retains the signed multiplicity at every permutation sum. Allowing an overall negative identifies some of the 99 histograms, leaving 82. In order four the reversing permutation has even sign, so the signed histogram survives every dihedral transformation. Reversing a single index changes the identification between source and destination states.


## 2. Why the classes organize into 112 pairs and 18 quartets

A square comes with a choice of which states are opposite. After relabeling, the possible opposite-state matchings are the three fixed-point-free involutions on four letters. With identity they form the Klein four-group $V$. Put
$$s_g=\sum_i M_{i,g(i)},\qquad g\in V.$$
The four matchings partition the sixteen cells, so $\sum_g s_g=136$. Identity and at least one other matching have sum 34. If a third does, so must the fourth. Thus the number of admissible opposite-state matchings is **one or three**.

For each $g$ with $s_g=34$ change the target index by $g$, forming $M P_g$. Its diagonal now has sum 34. There is another admissible matching, so simultaneous relabeling puts it back in magic orientation. This move permutes the four $s_h$ by group multiplication. Simultaneous relabeling normalizes $V$, and transposing $M P_g$ gives a matrix simultaneously conjugate to $M^{\mathsf T}P_g$. Thus the classes reached are independent of the chosen representative. Repeating the operation brings in no further classes.

Distinct allowed $g$ give distinct classes. With all entries distinct, equality under cell permutations forces equality of the induced cell maps. In a simultaneous relabeling between $M P_g$ and $M P_h$ the row index forces the permutation to be identity, then the column index forces $g=h$. A transpose exchanges row and column dependence, which cannot agree with separate row and column permutations. The resulting components are pairs or quartets with every two vertices in a component connected.

Each dihedral square gives two different $K_4$ values according to which of its two diagonals closes paths. Their unordered pair is invariant under the order-32 transformations described by [Gaspalou](https://www.gaspalou.fr/magic-squares/order-4.htm). Simultaneous permutations commuting with ordinary reversal $J$ give eight cell permutations. Transposition doubles that group and allowing target reversal doubles it again. Distinctness gives 32 squares per orbit. Every labeling of a particular opposite-state matching as $J$ differs by the centralizer of $J$. Transposition and target reversal account for the remaining choices. The [group enumeration](walks.py) independently verifies that the unordered pair distinguishes all 220 group orbits.

Consequently there are $7040/32=220$ edges. For $p$ pair components and $q$ quartet components,
$$2p+4q=296,\qquad p+6q=220,\qquad (p,q)=(112,18).$$
The [audit](pairings.py) finds 60 pairs in degree three, 48 pairs and all 18 quartets in degree four, and four pairs with identically vanishing APD. Thus the 16 completely alternating representatives retain distinctions as controllers. The [earlier pairing analysis](../magic/notes.md) concerns pairs of complementary **cell values**, a different object from matchings of four state indices.

## 3. The general transfer calculation

On a finite directed multigraph with integer or rational edge weights $w_e$, let
$$W_{ij}(t)=\sum_{e:i\to j}e^{tw_e},\qquad D(z,t)=\det(I-zW(t)).$$
Missing edges contribute zero. Multiple edges are counted separately. A common denominator converts rational weights into integer exponents of a formal variable. The general identity
$$-\log D(z,t)=\sum_{k\ge1}\frac{z^k}{k}\operatorname{tr}(W(t)^k)$$
follows by differentiating in $z$, expanding the formal inverse by a geometric series and using $D(0,t)=1$. This is the determinant formula of [graph zeta functions](https://warwick.ac.uk/fac/sci/maths/people/staff/mark_pollicott/p3/zeta-function-survey-final.pdf#page=11). Each trace counts exactly the closed walks of length $k$ with a marked starting time and specified total weight. Distinct exponentials are linearly independent, for instance by their derivatives at zero and a Vandermonde matrix. This proves the equivalence used in Section 1. It also gives a finite test for the infinite collection of closed-walk counts on arbitrary finite graphs.

For an entry and an exit, use the corresponding entry of $(I-zW)^{-1}$, retaining its numerator. Outgoing edges at a terminal must be removed for a first hit. The determinant alone loses endpoint information. For instance every acyclic graph has $D=1$ however many source to exit paths it contains.

### Extreme cycle means survive all cancellations

Write $D=1+\sum_{k>0,s}d_{k,s}z^k e^{ts}$. The permutation expansion lists disjoint collections of simple cycles, with sign $(-1)^{\#\text{cycles}}$. For a nonempty collection $s/k$ is a length-weighted average of its cycle means. Let $\mu_+$ be the largest simple cycle mean. Among the cycles attaining it take the shortest length $l$. The coefficient at $(l,l\mu_+)$ is the **negative number** of such shortest cycles, since a disjoint union attaining this mean would require at least two cycles each of length at least $l$. The same proof applies to the minimum. Hence
$$
\mu_-=\min_{d_{k,s}\ne0}\frac sk,\qquad \mu_+=\max_{d_{k,s}\ne0}\frac sk
\quad(k>0).
$$
An empty nonconstant support is equivalent to acyclicity. The entire polynomial along the upper boundary is the determinant $\det(I-zA_+)$ of the adjacency matrix restricted to edges on maximizing cycles. To see this, subtract $\mu_+$ from each weight. Maximum adjusted path totals from each vertex are attained on simple paths since all cycles are nonpositive. Calling these totals $h_i$ gives $w_{ij}-\mu_++h_j-h_i\le0$. Every edge of every maximizing cycle is tight. Any cycle using only such edges is therefore maximizing. This proves the boundary assertion, and the minimum follows by negating weights.

With vector weights the convex hull of the normalized nonconstant support equals the convex hull of the cycle averages. Apply the same test to each scalar linear functional, observing that the shortest maximizing cycles all have the same sign even if a projection identifies exponents. The span of the total vectors consequently recovers the rank used for commuting dilation blocks in the [growth theorem](GROWTH.md) when the weights are prime exponent vectors of slopes.

### What the average determines

On a strongly connected component with a cycle, the possible limiting averages of infinite walks fill $[\mu_-,\mu_+]$. Delete cycles from a finite walk to leave a bounded simple remainder, giving both limiting inequalities. For an intermediate value spend the appropriate proportions of time on minimizing and maximizing cycles. In stage $j$ use lengths proportional to $j$, rounded to whole laps, with fixed connecting paths between the cycles. The $O(j)$ accumulated rounding and travel cost through stage $j$ is negligible against order $j^2$ steps. A partial stage has negligible length too. In a general graph take the union of these intervals over reachable recurrent components, since a walk eventually stays in one. A global convex hull could include averages in a gap between components that cannot communicate.

All cycles have common mean $c$ in a strongly connected component exactly when $w_{ij}=c+h_i-h_j$. Indeed, after subtracting $c$, all path totals between two fixed vertices agree by appending a common return. Taking the path total to a root as $h_i$ proves the formula. In this case every length-$k$ total differs from $kc$ by a bounded endpoint correction. Otherwise walks with no limiting average can be constructed by alternating ever longer stays on the two extreme cycles, each stay dominating all past time.

## 4. A termination problem on which complete alternation loses the answer

Use the following two actual normal magic squares. The second reverses the columns of the first.
$$
M=\begin{pmatrix}1&7&14&12\\9&15&4&6\\8&2&13&11\\16&10&3&5\end{pmatrix},
\qquad
N=\begin{pmatrix}12&14&7&1\\6&4&15&9\\11&13&2&8\\5&3&10&16\end{pmatrix}.
$$
Both have identically zero APD, so observing all its orders leaves them together. Their values of $K_4$ are 3,122,428 and 3,373,552 respectively. The intervals of mean entry weights are $[1,15]$ and $[2,16]$. In $M$ the 16 is off the diagonal, and every use of it requires lower weights on the return. In $N$ it is a loop.

To test how much this matters, I use an integer counter $x>0$ and charge the same cost 31 at every step. At vertex $i$ choose any next vertex $j$ and apply
$$x\longmapsto\max(0,x+2M_{ij}-31).$$
Stop at zero. This is a controller I define for comparison. It is distinct from multiplying by $M$ or using $M/34$ as a transition matrix. The factor two lets an integral cost separate the two cycle means strictly.

For $M$ every cycle has negative total, so every path from every positive input terminates. For $N$ the last vertex has a loop gaining one per visit, so there are escaping paths from that vertex even starting at 1. Both unrestricted affine path families have linear growth of distinct translations. Both matrices have a completely vanishing original alternating determinant. The difference in strong termination comes from where the large entries can be repeated.

### Exact decision for every finite one-counter graph of this form

Use arbitrary integer edge increments and assume every vertex has an outgoing edge while the counter is positive. For a finite walk $w$ define $m(w)$ as the minimum of its prefix totals including zero, and $s(w)$ as the final total. For a source $v$ the following tests classify every positive $x$.

* **Some path stops.** If a negative cycle is reachable, the answer is always yes. Travel to it and repeat, stopping earlier if necessary. Otherwise take the maximum of $-m(w)$ over all simple paths starting at $v$. Exactly the inputs at most this maximum admit a hit, since removing a nonnegative cycle from a prefix ending at a hit cannot raise its final total.
* **Some path survives forever.** Minimize $1-m(wc)$ over simple stems $w$ from $v$ followed by a simple cycle $c$ of nonnegative total based at the stem endpoint. Exactly the inputs at least this minimum survive under some choices. An empty list gives infinity. One safe traversal permits perpetual repetition. Conversely process an infinite positive path in time order, deleting every negative simple cycle as soon as it closes. Deleting it raises the remaining counter. If a nonnegative simple cycle appears, the reduced stem and that cycle supply the witness. If all deleted cycles are negative, their integral losses are unbounded while the remaining simple stem has bounded weight, impossible.
* **Some path escapes.** Use the same minimum restricted to positive cycles. The same proof deletes nonpositive cycles. If all deleted cycles are nonpositive the counter on the original path has a uniform upper bound.

In particular all positive inputs at all vertices terminate strongly exactly when the largest cycle mean is negative. The [implementation](thresholds.py) checks the first two threshold rules at all four starts in each of the 592 directed classes. In the [full census](thresholds.json), 5,152 orientations have strictly negative maximum drift at cost 31, 224 have zero maximum and 1,664 have positive maximum. All admit a terminating choice from every input. The 224 neutral cases admit indefinite survival for sufficient initial counter values, with no escape.

### Relation to Collatz and affine residuals

Instead of additive integer increments, label a numerical affine step $x\mapsto a_e x+b_e$ with $\log a_e$ for $a_e>0$. Equivalently keep the prime exponent vector of $a_e$ and compare rational products. Negative maximum log slope is exactly the strict cycle criterion of [the regular return theorem](../controlled/RETURNS.md) on its feasible graph. For classical shortcut Collatz use a vector label $(1,d)$ with $d$ the current parity. Its total $(k,h)$ has multiplier $3^h/2^k$.

On a single state allowing both parities, the transfer polynomial in length $z$ and odd count $u$ is $1-z(1+u)$. This detects the two extremes, but paths with equal length and odd count have different translations. The [ordered Collatz calculation](collatz/REPORT.md) recovers the word from two alternating moments of the normalized affine product. For arbitrary finite affine graphs, the [commutation and growth test](GROWTH.md) detects exactly when distinctions of this kind give exponential growth.

## 5. Reproduction

The [enumeration](walks.py) uses the earlier [normal-square generator](../magic/main.py). It retains the two orientations of time, checks Newton's identities against direct rooted walks of lengths one through four for every sorted directed key, and compares the moment test with direct permutation orbits. The [CSV](orientations.csv) gives all 7,040 orientations. Orbit numbers are local to lexicographically ordered generator representatives. Orientation 0 is the generated square, 1 its column reversal, followed by successive quarter turns and their column reversals. Each class ID is local to its own column. Use the signed integer $K_4$ to compare across implementations.

Run the [combined replay](verify.py) to include the component counts and counter tests. The new quantities in this chapter are derived here. I have not established priority.
