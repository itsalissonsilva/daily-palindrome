# How much descent can a finite parity reader certify?

[Classification](REPORT.md) · [Decision theorem](RETURNS.md) · [Optimal readers](controllers.py) · [Exact output](results.json)

Use the shortcut convention $T(2z)=z$, $T(2z+1)=3z+2$, continuing through 1 to define an infinite parity stream. A reader sees one parity at a time and selects a nonempty prefix as a return. For density I count a start once if at least one prefix is selected. At a terminal hit the actual computation can always stop. To measure the reader alone I give no credit for hits unless the reader selects a prefix.

I first consider complete deterministic automata with a single restart label and no other observations. The [regular return criterion](RETURNS.md) proves that a score of bounded concatenation defect, bounded below and unbounded above, can be nonincreasing at every selected return from sufficiently large inputs exactly when
$$\lambda(w)=3^{|w|_1}/2^{|w|}<1$$
for every accepted word. I call such words safe. The comparison allows a finite threshold common to the entire reader. Each optimal reader below gives strict numerical descent above such a threshold.

## 1. Exact optima

| States allowed, including both sinks | Best natural density | Number of new level sets checked |
| ---: | ---: | ---: |
| 3 | $1/2$ | 1 |
| 4 | $3/4$ | 1 |
| 5 | $5/6$ | 1 |
| 6 | $7/8$ | 2 |
| 7 | $9/10$ | 4 |
| 8 | $11/12$ | 7 |
| 9 | $14/15$ | 15 |
| 10 | $17/18$ | 34 |
| 11 | $20/21$ | 74 |
| 12 | $49/51$ | 167 |
| 13 | $29/30$ | 395 |
| 14 | $67/69$ | 969 |

These are densities of **certified prefixes**, independent of any conjecture about infinite orbits. For example the eight-state reader starts in row 0 and processes the current parity before deciding whether to continue.

| Row | Upper bound on accumulated slope | Even | Odd |
| ---: | ---: | ---: | ---: |
| 0 | $1$ | Accept | 1 |
| 1 | $3/2$ | Accept | 3 |
| 2 | $27/16$ | Accept | 4 |
| 3 | $9/4$ | 1 | 4 |
| 4 | $27/8$ | 2 | 5 |
| 5 | $81/16$ | 4 | Reject |

A reader with fewer than three states cannot pick a safe prefix with positive density. It needs an initial state, an accepting state and a state from which acceptance is impossible after enough initial ones.

### Why the search is exhaustive

Stop at first acceptance, merge all accepting states into one sink, and merge states with no path to acceptance into a reject sink. A reject sink must occur for a nonempty safe language, since any arbitrarily long initial string of ones that can still reach acceptance would give a pumpable expanding cycle. Remove unreachable states. All other states are called live. Every cycle on live states contracts, since it can be pumped on an accepting path and no nonempty word has slope one.

To a live state $i$ assign $A_i$, the maximum product along any live path from the start to $i$. A simple path attains it by deleting cycles. The initial value is 1. If any $A_i<1$, replace visits to that state by immediate acceptance, remove unreachable states and recompute. This preserves safety and can only increase coverage. Repeat until all live values are at least 1.

Keep just the distinct numbers $A_i$ as ordered levels. Starting at 1 multiply the current level by $1/2$ on even, $3/2$ on odd. Accept immediately if the product is below one. Otherwise round **up** to the smallest level at least that large, rejecting if there is none. The rounded level always bounds the actual product, so the new rule is safe. It covers every stream covered before. In fact while the old rule is live at $i$, the rounded level is at most $A_i$ or acceptance has already occurred. A live edge $i\to j$ of factor $f$ has $A_i f\le A_j$, and an accepting edge has $A_i f<1$ by attainment of the maximum. Induction proves the claim.

Every maximizing path to a live state also maximizes at each intermediate state, since a better prefix could be substituted. Thus every distinct level can be reached from 1 along exact multiplications by the two factors through levels in the set. A rooted spanning tree of these edges orders the levels so that each new one is obtained from an earlier one. The [enumerator](controllers.py) begins at $\{1\}$ and repeatedly adjoins each possible new value above 1 in this fashion, merging duplicate sets. Taking the best over sets of size at most $S-2$ covers every eligible $S$-state reader. This is a finite search at each budget. No bound on the original waiting time was used.

### From digit prefixes to natural density

Every prescribed string of $k$ parities occurs on exactly one class modulo $2^k$. Probabilities for finitely many steps are therefore those of fair independent bits under natural density. From every live state of a rounded reader sufficiently many consecutive ones force rejection, so the mass still live after $j$ blocks of that fixed length decreases geometrically. Densities of acceptance by time $k$ and acceptance or survival by time $k$ squeeze the density of eventual acceptance. For the original finite reader one may similarly use a uniformly positive probability of reaching a sink in a bounded number of steps from every live state.

If $p_i$ is the probability of acceptance starting at $i$, solve
$$2p_i=p_{\mathrm{even}(i)}+p_{\mathrm{odd}(i)},\qquad p_{\rm accept}=1,\quad p_{\rm reject}=0.$$
Absorption gives uniqueness. The code uses integer elimination followed by rational substitution and checks every equation. The leading systems are invertible since deleting states and treating them as exits preserves absorption. [Independent checks](verify.py) enumerate raw transition tables at small budgets. In the output, row $-1$ means acceptance and row equal to the number of live levels means rejection.

## 2. A single unbounded counter

Start an integer $D$ at zero. Add 2 on each odd step, subtract 3 on each even step. **Return at the first negative value.** This is a deterministic one-counter test, since the counter stays nonnegative until the last transition. No multiplication of the pending affine actions is needed to decide when to return.

**Theorem.** Every such return from $n>8$ gives
$$T^k n\le\max(8,2^{-1/3}n)<n.$$
The set of starts with a return has natural density one. For the truncated reader rejecting at $D\ge B$ with $B\ge1$, the coverage density is at least $1-(6/7)^B$. Thus the minimum complete deterministic state count needed to miss at most $\varepsilon$ is $\Theta(\log(1/\varepsilon))$ as $\varepsilon\downarrow0$.

**Numerical proof.** For an odd input at least 7 the factor is at most $11/7<2^{2/3}$. The smaller odd inputs give outputs at most 8. On even inputs the factor is exactly $2^{-3/3}$. Hence each step of cost $d$ has
$$T(x)\le\max(8,2^{d/3}x).$$
At the first crossing every nonempty suffix of the cost word has strictly negative sum, by subtracting a nonnegative earlier partial sum from the final negative sum. Iterating the displayed bound now gives the result, including any small intermediate values.

**Counting proof.** At a fixed time $k$, $D_k$ has the law of $5X-3k$ with $X$ binomial of parameters $k,1/2$. The upper density of starts with no return is bounded by $\Pr(X\ge3k/5)$ for every $k$, which tends to zero by the variance bound. This gives a quantitative certificate for the classical density-one descent phenomenon of Terras and Everett, reviewed by [Tao, Section 1](https://arxiv.org/pdf/1909.03562#page=2). It does not show that repeated returns exist for every start.

For the finite version take $z=7/6$, so $(z^2+z^{-3})/2<1$. Until absorption, $z^D$ is a nonnegative supermartingale on fair bits. Freezing it at either exit and iterating expectations through time $k$ bounds the probability of upper exit by $z^{-B}$, uniformly in $k$. Absorption follows by consecutive even bits. There are $B+2$ states, counting both exits. Conversely an $S$-state safe reader must miss all starts with $S$ initial ones, of density $2^{-S}$. This proves both orders of growth.

**Concrete application.** Starting at 7 the shortcut values through the first crossing are $7,11,17,26,13,20,10,5$. The corresponding counter values are $0,2,4,6,3,5,2,-1$. Starting at 27 the counter reaches 30, then first crosses below zero after 69 steps, with endpoint 2. The [replay](results.json) gives the exact time, maximum and endpoint for these examples and others.

For the untruncated rule, existence of a first crossing for **every** positive start is equivalent to classical Collatz termination. One direction follows by induction from the strict drop above 8 and direct verification through 8. For the converse, once 1 is reached, the extended orbit $1,2,1,2,\ldots$ contributes a net $-1$ every two steps. Density one leaves the universal quantifier unresolved.

## 3. Which context-free rules can do better?

For parity alone with one restart label, suppose a context-free language of nonempty returns admits a sound score of the same class. The argument of [necessity](RETURNS.md) still applies to any fixed word and its finite repetitions, without regularity, so every word has slope strictly below one. The next statement concerns **coverage**. It does not require that all words of a context-free language with slopes below one have uniformly small additive errors.

By the [effective Parikh theorem](https://arxiv.org/abs/1006.3825), the pairs $(k,h)$ of length and odd count form a finite union of linear sets. Every base vector has $h/k<\log_3 2$. Each nonzero period vector has positive length and ratio at most $\log_3 2$, by taking arbitrarily many copies. Equality is impossible by irrationality. Thus the supremum of the ratios is bounded strictly below $\log_3 2$ by the largest of finitely many rational numbers. This test for slope safety is effective by integer powers, ignoring zero periods. An empty language requires no test.

Choose a rational $r=a/b$ strictly between the larger of that bound and $1/2$, and $\log_3 2$. A counter adding $b-a$ on odd and subtracting $a$ on even selects the first prefix with $h/k<r$. It returns **at least as early** on every stream covered by the given rule. It has density-one coverage by the same binomial argument. Since $2^{1/r}>3$, all sufficiently large odd $x$ have $T(x)/x\le 2^{(b-a)/a}$. The finite exceptional outputs give a constant in place of 8 in the suffix proof, with costs divided by $a$. Thus the replacement gives uniform strict numerical descent above an effective threshold.

Every sound context-free parity rule in this model is therefore dominated for coverage and delay by a member of this rational one-counter family. No single context-free rule can accept all slope-contracting words, since their odd fractions approach the irrational boundary. This is a statement about words. It does not say whether every infinite parity stream arising from a positive integer eventually crosses a specified rational boundary.
