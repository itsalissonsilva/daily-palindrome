# How large can an individual action become?

[Classification](REPORT.md) · [Growth in the number of actions](GROWTH.md) · [Cycle means](TRANSFER.md)

I distinguish the number of different actions from the magnitude of their coefficients. Even in one dimension these quantities can grow at opposite rates.

Suppose a finite directed multigraph carries rational affine updates $x\mapsto a_e x+b_e$. Count all finite prefixes from a given set of vertices, using every edge word permitted by the graph. Write $f_\pi(x)=A_\pi x+B_\pi$. Consider
$$
L(n)=\max_{|\pi|\le n}(1+|A_\pi|+|B_\pi|).
$$
This is a magnitude in the ordinary absolute value. It does not measure bit complexity. I first give the classification for strictly positive slopes, then specify how a reset can erase an expanding direction.

## 1. Positive slopes

Trim unreachable vertices. Let $\mu$ be the largest cycle mean of $\log a_e$, taking $-\infty$ when there are no cycles. It can be compared to zero by rational products. The following list is exhaustive.

| Cycle test | Size |
| --- | --- |
| $\mu<0$ | Bounded, with exponential loss of dependence on the initial value |
| $\mu=0$, all unit-product closed walks have zero translation | Bounded, with a persistent dependence on some words |
| $\mu=0$, some unit-product closed walk has nonzero translation | $\Theta(n+1)$ |
| $\mu>0$ | $\Theta(\exp(\mu n))$ |

To see the last line, deleting cycles after dividing the slopes by $\exp\mu$ bounds every length-$k$ multiplier by $C\exp(\mu k)$. Iterating a maximizing cycle up to the budget gives the matching lower bound, since a fixed path to it has nonzero multiplier. The offset is a sum of edge offsets multiplied by suffix products, bounded by a geometric sum of the same order. Negative $\mu$ instead makes the sum uniformly bounded. Acyclic graphs have bounded path length.

For the neutral case, define $w_v$ as the maximum product on paths starting at $v$, including the empty path. Removing cycles shows it is attained on a simple path. In the coordinates $y=w_v x$ an edge $u\to v$ becomes
$$
y'=\lambda_e y+c_e,\qquad \lambda_e=w_v a_e/w_u\le1,\qquad c_e=w_v b_e .
$$
Every unit-product cycle uses only edges with $\lambda_e=1$. On that subgraph, test zero total of $c_e$ around all cycles, equivalently existence of vertex potentials on each strongly connected component by [the path argument](TRANSFER.md). A nonzero closed sum gives linear growth by repetition and linear is already an upper bound. If all are zero, any unbroken sequence of equality edges contributes a bounded translation since cycles can be removed. Between these sequences strict edges contract by a common factor below one. A geometric sum bounds the total. In this case there still exists a cycle whose slope product is one, so its repetitions never erase a difference between two inputs.

For negative nonzero slopes the two-copy construction of the [affine theorem](GROWTH.md) changes signs without changing magnitudes. The neutral test must be applied after this change. For example $x\mapsto 1-x$ has a bounded two-step orbit, although summing its unsigned translation repeatedly would predict growth.

## 2. Resets and point inputs

A reset sends every point to its own constant. Split at the last reset as in the growth proof. A suffix after the reset has to be tested for the size of its orbit from this **one point**, since an expanding fixed point can remain motionless. The following procedure also applies to a specified initial value without any resets.

Use the positive-slope graph after the sign reduction. At a vertex the set of attainable values is either empty, a singleton or contains at least two values. This distinction is computable by propagating actual values, retaining at most two distinct witnesses at each vertex. Sending two witnesses along an injective edge gives two distinct witnesses at its destination. A discarded third value cannot change any downstream classification. At convergence every edge from a singleton has sent its sole value and every edge out of a vertex with two has already forced two. This proves completeness, including cycles.

All vertices with two witnesses form a forward-closed subgraph. Before entering it, the trajectory has only finitely many possible values. Apply Section 1 to this subgraph and the finitely many entry values. If it is empty, the size is bounded. The upper estimates need no change. For a positive-mean cycle at a two-witness vertex, at least one of the two attainable points differs from its unique fixed point. Iterating that cycle on this witness attains the exponential lower bound. A neutral cycle with nonzero translation grows linearly from every entry. This proves the classification for point inputs and hence for the last-reset split as well. Take the largest order of growth across the finitely many pieces. The maximum exponential rate for point orbits uses the two-witness subgraph, which can exclude a formally expanding component.

## 3. Independent growth and magnitude

| Allowed repeated maps on one state | Number of distinct functions in the ball | Maximum ordinary magnitude |
| --- | --- | --- |
| $x\mapsto2x$ | Linear | Exponential |
| $x\mapsto x+1$ | Linear | Linear |
| $x\mapsto x/2$ | Linear | Bounded |
| $x\mapsto x/2$ or $(x+1)/2$ | Exponential | Bounded |
| $x\mapsto2x$ or $2x+1$ | Exponential | Exponential |
| $x\mapsto x+1$ or $x\mapsto x/2$ | Exponential | Linear |

**Joint classification.** In the finite graph model with every prefix allowed, the only impossible combinations are bounded variety with unbounded magnitude. Every positive polynomial degree occurs with each of the three magnitude regimes. To realize degree $d$, take $d$ successive phases with identity connectors in one direction only. At phase $i$ permit an arbitrary number of repetitions of a dilation centered alternately at 0 and 1. For bounded magnitude take slope $1/2$ throughout. For exponential magnitude take slope 2 throughout. For linear magnitude replace the first contracting phase by a unit translation. Staying in this phase attains linear magnitude, and all later phases preserve a linear upper bound. Each construction has degree $d$ by the block calculation, since every adjacent pair of surviving dilation centers differs. The table realizes all three magnitude regimes at exponential variety. Finitely many functions automatically have bounded coefficients.

If the controller is required to be a single strongly connected component with positive slopes, the polynomial case is more restricted. All returns commute, so the chart is either a translation chart of degree one with linear magnitude, or a common-center dilation chart, with magnitude bounded or exponential according to the maximum cycle product. Every degree $d\ge1$ in the dilation case is realized by $d$ distinct prime slopes or by their reciprocals. In particular a polynomial degree above one with linear magnitude witnesses the need for separate recurrent components in this model.

For physical shortcut Collatz, all finite parity words occur and the maximal multiplier is $(3/2)^n$. Thus the physical branch transformations have exponential variety and exponential maximum magnitude. The transformations achieving the largest finite growth can require different starting values at successive horizons. The magnitude calculation alone cannot establish escape from any one seed.
