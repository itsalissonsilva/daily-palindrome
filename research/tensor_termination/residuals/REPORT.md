# Residual algebras, controlled contraction and arithmetic growth

Fourth investigation · 28 December 2026 · [Previous classification](../classification/CLASSIFICATION.md)

**An infinite cyclic residual group already suffices to simulate two zero-tested counters.** Its ball contains $2k+1$ elements, its Gelfand–Kirillov dimension is one and its contracting nucleus contains three elements. The rule table can use a single mandatory invertible binary action. The simulation also uses regular tests and bounded prefix edits. Low growth and contraction together therefore leave room for undecidable termination.

I obtain a positive classification by keeping track of where the controller stores transformations. If their pending lengths stay uniformly bounded, the older suffix admits a finite return calculation even when the whole residual group is infinite. Each proposed bound can be decided. Whether some bound exists is already undecidable from a single seed.

The classical shortcut map fits differently than the commuting description suggests. Its head actions generate powers of $z\mapsto3z+2$. Taking sections introduces $3z$ and $3z+1$, producing a **free monoid on three generators**. The subgroup of affine transformations generated after adjoining inverses is metabelian. The actions realized by arithmetic histories form a third counting problem.

## 1. A classification scheme to use on a new map

| Question | Invariant or test | What an answer establishes |
| --- | --- | --- |
| Which actions are available? | State the digit order, padding, terminal domain, allowed generators and regular tests. Close the actions under section and composition | The residual monoid of this presentation |
| How fast do expressions grow? | Count distinct actions in a word ball and specify how sections are charged. Record relations, free submonoids, and finite level quotients | Algebraic growth and the cost of distinguishing actions |
| What does a linear observation preserve? | Compare the formal monoid algebra with its action on word vectors and on simultaneous inputs | Whether the proposed linear representation loses independent directions |
| What is left after reading digits? | Test a finite nucleus or a block contraction witness | Whether old transformations simplify under exposure |
| What does the controller retain? | Bound the control action and the individual stored tags. Test overflow on the reachable stack language | Whether the bounded representation yields a finite return procedure |
| How much is actually realized? | Count actions on arithmetic branches, keeping the terminal convention fixed | Growth specific to the dynamics and input encoding |

These questions apply independently. The rows below show why a single increasing hierarchy of difficulty would give wrong predictions.

| System | Residual structure | Contraction | Outcome under the specified controller |
| --- | --- | --- | --- |
| Finite section closure | Bounded balls | Automatic | [Finite returns](../classification/RETURN_ALGEBRA_EXTENSION.md) |
| Ordinary binary addition with both directions, expanding three-control table | $\mathbb Z$, linear | Three elements in the nucleus | Least pending radius 4, universal termination |
| Same operations, alternating signs | $\mathbb Z$, linear | Same | Radius 1, periodic nontermination |
| Same operations available, scan to zero | $\mathbb Z$, linear | Same | Unbounded radius over widths, universal termination in up to $2^L-1$ steps |
| Same operations, two counters | $\mathbb Z$, linear | Same | Universal termination $\Pi^0_2$-complete |
| Base $-2$ action, one mandatory generator | $\mathbb Z$, linear after sections | Three elements | Same hardness, even with the single action |
| Contracting radix-six example | Free on two generators | Yes | Formal exponential growth, quadratic single-input operator growth |
| Shortcut $T_{1,1}$ | Nonnegative translations | Yes | Two possible arithmetic tail actions after each positive decision depth |
| Shortcut $T_{3,1}$ | Free on three generators | No | Exponentially many arithmetic tails, universal termination unresolved |
| Shortcut $T_{5,1}$ | Free on five generators | No | A positive fraction of branches remain distinct, avoiding cycles exist |

## 2. Exact meaning of growth

Write $g(dZ)=g(d)(g|_d)(Z)$. With finitely many finite-state generators, take $Q$ to contain their sections and the identity. Products act from right to left. I charge one for each generator factor and allow free further sectioning. Since $(fg)|_d=f|_{g(d)}g|_d$, the ball is $B_k=Q^k$ with shorter expressions padded by identity. Define
$$\beta_{\rm sec}(k)=|B_k|,\qquad d_{\rm res}=\limsup_{k\to\infty}\frac{\log\beta_{\rm sec}(k)}{\log k}.$$
These are the ball count and dimension for the **formal** algebra. Every infinite finitely generated monoid has at least $k+1$ elements in this ball, since one plateau would force stabilization. Linear growth in the counter construction therefore has the smallest possible unbounded polynomial degree.

For an actual controller and initial set $X$, one can separately count distinct pending names in the control and individual tags seen through $k$ steps. With one generator per step, their union lies in $B_k$. Indeed the sum of the word lengths of all these names in a configuration increases by at most one per step, by the section rule and subadditivity. The ordinary counter scans can visit $k+1$ successive distinct tag powers on a sufficiently wide legal seed. Thus even linear growth of reachable pending names over all starts permits the simulation. Multiple names stored at different positions and the positions of the data digits still matter.

For a field $K$, let $T_g[w]=[g(w)]$. The operator dimension $\dim\operatorname{span}\{T_g:g\in B_k\}$ can be strictly smaller. A contracting free example has
$$|B_k|=2^{k+1}-1,\qquad \dim\operatorname{span}\{T_g:g\in B_k\}=\binom{k+2}{2}.$$
The operator algebra in this example is not finitely presented. Applying the same program to $k$ simultaneous inputs restores full linear independence at radius $k$, and fewer inputs do not suffice. In contrast the distinct affine maps in a Collatz ball separate on one sufficiently long input and give independent operators. The [growth chapter](GROWTH.md) gives the proofs, sharp finite-level stopping tests, treatment of finite presentations, polynomial examples and intermediate growth.

## 3. Controlled contraction as a decision test

A digit has a stored tag $h$ acting on the word above it. Let $g$ be the pending action in control and let $t$ be the new action selected by the rule. When exposing stored digit $d$, the operation left for the older suffix is
$$b=t(g|_d)h.$$
If the replacement is empty, $b$ goes into control. Otherwise it goes on the last written digit and the control resets to identity. Contraction applies only to $g|_d$. Repeatedly rewriting a guard can accumulate an arbitrarily large $h$.

For a proper computable subadditive length with $L(g|_d)\le\alpha L(g)+C$, $\alpha<1$, the [contraction theorem](CONTRACTION.md) gives two ways to certify a bound.

1. Solve finite inequalities assigning lengths to control and tag types. Each update must accommodate $\alpha P+Q+C+L(t)$ from the old control budget $P$ and old tag budget $Q$. With positive constants this particular test is equivalent to spectral radii below one for all independent row selections.
2. Given any candidate $R$, run the exact overflow test. To read regular tests through arbitrarily many stored tags use all actions of length at most $B=\max(R,(C+R)/(1-\alpha))$ in the suffix summary. This set is finite and closed under taking one section followed by one tag. A pushdown reachability test decides whether any reachable update exceeds $R$.

If the bound holds, compute a dependency graph on reachable annotated heads, including the possible returns of earlier siblings. With $N$ heads the resulting criterion is
$$\text{universal strong termination from the source}\iff J_R^N=0.$$
This extends the finite global closure method to an infinite ambient monoid. A failed unsigned estimate can reflect cancellation. Failure for every $R$ concerns this particular representation. A scanner that counts up to zero gives a direct example of universal termination outside it.

[The radius proof](RADIUS.md) shows why searching indefinitely for the correct bound cannot be a general algorithm. The same chapter reports the 441-table experiment at radius four. Of these, 43 terminate universally and 298 admit an infinite path within the verified bound. The remaining 100 overflow, so this test has no verdict on their termination.

### How a single bit stores two counters

A word $0^i1\,0^j$ between a guard and delimiter stores counters $i,j$. Push or pop a low zero to change $i$. To increase $j$, push a zero, then subtract one repeatedly from the field until the next power of two. This takes $2^i$ subtractions and restores the original position of the 1 in a longer field. To decrease positive $j$, add up to the next power of two, then remove one low zero. These scans take arbitrary time without consuming the higher word.

The [odometer proof](ODOMETER.md) implements both directions by a single signed-binary generator. It checks arbitrary internal starts as well as legal instructions. This gives the all-input hardness result, and also an escaping seed with no regular inductive invariant under a fixed implementation. The group is abelian, finitely presented, contracting, has no free subsemigroup on two generators, and has effective finite quotients. At level $L$ it acts cyclically with order $2^L$. Its entire radius-$k$ ball is distinguished exactly when $2^L\ge 2k+1$. These properties coexist with the decision lower bound because the controller can keep introducing actions at the same position.

## 4. Application to Collatz

The low-bit arithmetic identity is $T_{3,1}(2z+1)=3z+2$. For binary sections
$$[A,c]|_d=[A,\lfloor(Ad+c)/2\rfloor]$$
where $[A,c]$ means $z\mapsto Az+c$. Taking sections gives $x_0,x_1,x_2$ with $x_i(z)=3z+i$. Already $x_0x_1$ has offset 3 while $x_1x_0$ has offset 1. Every product of length $h$ is uniquely specified by its $h$ ternary offset digits including leading zeros. Its slope $3^h$ survives every section, which prevents contraction under any proper length.

| Quantity for $T_{3,1}$ | At 10 | Large-budget behavior |
| --- | ---: | --- |
| Slopes after ten decisions, or powers of the original head action through ten factors | 11 | $k+1$ |
| Parity words of exactly $k$ steps | 1,024 | $2^k$ |
| Distinct high-tail actions actually realized at time $k$ | 438 | $\rho^{k+o(k)}$ |
| Ball with one unit per left multiplication or single-bit section | 653 | Exponential with rate strictly below 3 |
| Ball with composition trees and paid sections | 1,903 | Exponential with rate strictly below 3 |
| Ball closed under free sections | 88,573 | $(3^{k+1}-1)/2$ |

Here $1.9318<\rho<1.9526$. The [affine analysis](COLLATZ.md) proves exact entropy bounds and a supremum formula. The [minimum-cost analysis](TRANSLATIONS.md) gives a second limiting formula and computes all 3,188,646 unit costs at odd count 14. At that slope exactly three residues need the maximum cost of 33 steps. These calculations count high-tail functions on all prefixes, without predicting which histories the orbit of one fixed integer follows.

The distinction extends to other odd multipliers. For $a>1,b<a$ the residual monoid is free on $a$ generators, whereas for $a\ge5$ the actual tail count at time $k$ is asymptotic to a positive constant times $2^k$. For $a=1$ the arithmetic tail count stays bounded. These results leave the classical conjecture open.

## 5. Verification and scope

From this directory run

~~~text
python -B verify.py
lean Residual.lean
~~~

The [Python runner](verify.py) checks the radius calculations, 58,786 interval normal forms, all four supporting computations and their saved results. The [Lean file](Residual.lean) checks the abstract observation bound, the digit estimate and attained bound four for the worked recurrence, the signed generator's inverse and its prefix routines. I ran these with Python and Lean 4.35.0. The return compilation, reductions, general algebraic formulas and asymptotic arguments are paper proofs. The optional [GAP examples](examples.g) use the [AutomGrp manual](https://gap-packages.github.io/automgrp/doc/chap2.html). GAP was unavailable locally, so I did not execute those examples. All reported finite results were obtained independently of them.

The earlier [decision reductions](../classification/DECIDABILITY_FRONTIER.md) supply the all-start counter program. Each chapter cites the relevant antecedents. I have not established priority. The exact classical growth constant, a general presentation theorem for gapped affine alphabets and universality for ordinary unsigned addition as the sole mandatory operation are unresolved here. The signed construction uses a different action.
