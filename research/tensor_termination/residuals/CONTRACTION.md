# Controlled contraction and exact returns

[Classification](REPORT.md) · [Counter simulation](ODOMETER.md) · [Checks](verify.py)

## 1. A stack representation of the pending operation

Use a synchronous self-similar monoid $M$ with identity $1$. Write $g(dZ)=g(d)(g|_d)(Z)$ with products acting from the rightmost factor first. All actions fix the empty word. Work on a regular domain of words with a protected final delimiter, or canonical words when outputs preserve the syntax. Stop on a regular set, including at time zero. Nonterminal steps can choose from finitely many rules using regular tests of the physical suffix. A rule replaces a physical head $a$ by $u$ and applies $t\in M$ to the older suffix. Assume no implicit trimming. A delimiter can keep arbitrarily many zero bits as actual data. In the examples the delimiter is a nonzero high radix digit. An empty stack stops. For a live empty word use a protected bottom symbol and a separate rule.

Assume a subadditive length $L$ with $L(1)=0$, effectively enumerable finite balls, effective arithmetic on actions and
$$ L(g|_d)\le\alpha L(g)+C,\qquad 0\le\alpha<1.$$
Rational constants and a rational-valued length suffice. In finite-state examples action equality is decidable by exploring paired states and checking letter outputs. I use exact equality as functions on all words. A coincidental equality on one fixed width does not identify two actions.

The stored control is $(p,g)$ and a stack symbol is $(d,h)$. Decode by
$$ D_g((d,h)W)=g(d)D_{(g|_d)h}(W),\qquad D_g(\varepsilon)=\varepsilon.$$
A tag $h$ starts acting strictly after its letter. Initially $g=1$ and every tag is 1. If a rule selects $(r,u,t)$, form
$$b=t(g|_d)h.\tag{1}$$
For empty $u$ pop and set the pending control action to $b$. Otherwise write $u$ with identity tags except for $b$ on its last letter, and reset the control action to 1. In either case the control label becomes $r$. The suffix itself is never edited in storage.

Induction gives $D_f(W)=f(D_1(W))$. Consequently each compiled step has exactly the physical output $uD_b(W)$ and every physical choice is represented. The order in (1) matters. At a rewrite returning immediately to a single freshly emitted letter, its old tag $h$ is multiplied into $b$ **without taking a section of $h$**. This is where the proposed one-coordinate estimate can fail.

## 2. A uniform finite test for a proposed bound

Fix a regular initial set of literal configurations and a bound $R\ge0$. Define the **pending radius** as the supremum over all finite runs of the maximum of $L(g)$ and the individual tag lengths in the stored word. Use zero for the empty collection of tags. This quantity refers to the representation above.

**Theorem 1.** For each supplied $R$ it is decidable whether the pending radius is at most $R$. A positive answer gives an exact finite return computation for the initial set. In particular strong and weak termination are decidable there and their domains of initial inputs are regular. If every run from the initial set terminates, the exact maximum time on it has a fixed finite max-plus reader and is $O(1+|w|)$. The existence of some suitable $R$ is semidecidable.

**Proof.** Use only stored actions from the ball of radius $R$. A transition leaving that ball reports overflow before discarding any data. To evaluate physical tests on stacks of arbitrarily many such tags, take
$$B\ge\max\{R,(C+R)/(1-\alpha)\}.$$
For $L(f)\le B$ and $L(h)\le R$ we have $L((f|_d)h)\le\alpha B+C+R\le B$. If $\sigma$ combines the regular tests in a high-first reader, store
$$ (\sigma(D_f(W)))_{L(f)\le B}.$$
Prepending $(d,h)$ uses the coordinate $(f|_d)h$ and the digit $f(d)$. The same tuple on the older word supplies all tests of the physical suffix before the rule. Include canonical syntax, control-indexed terminal status and malformed encodings. This is finite even when the actual group of sections is infinite. A bound merely on the control action would have missed arbitrary stored products.

The resulting machine is an ordinary pushdown system with regular lookahead. The overflow configurations are regular. Their predecessors are regular and computable, so intersection with the source decides the question. Up to the first overflow the simulation was exact, which proves both directions. A failing test has a finite path witness.

For clarity about reachability, annotate each stored symbol by its higher-word summary. A regular set of well-annotated words is effective by checking adjacent annotations and the final condition. A bounded prefix rewrite then calculates all new annotations at its boundary. For ordinary pushdown rules $p\,a\to r\,u$, backward saturation of a target automaton adds $p\xrightarrow{a}s$ when there is a path $r\xrightarrow{u}s$. Use separate control start states with no incoming arcs in the original target automaton. Each inserted edge expands by an earlier derivation, and induction on path length proves completeness. Forward reachability is backward reachability with the prefix rules reversed. A bounded left side can be tested in finitely many auxiliary states with no other exits and an explicit bottom marker for empty patterns. Restrict back to original states and well-annotated words, then forget annotations. This supplies both directions of the regular reachability fact used here.

If overflow is unreachable, compute the reachable set from the given regular source. Force every other configuration and every stopped configuration into a zero-cost cleanup which only pops. Thus artificial initial tags cannot create a spurious infinite run. Every live reachable configuration is a finite continuation of an initial one. The [finite return theorem](../classification/RETURN_ALGEBRA_EXTENSION.md) applies to this guarded machine. More explicitly, compute least Boolean entry-to-exit relations by concatenating finite child returns. A head calls a later child only in controls obtained by returning its earlier siblings. Let $J_R$ be the adjacency matrix of those calls and $N$ its number of heads. Then
$$\boxed{\text{every run from the source stops}\iff J_R^N=0}$$
provided the radius test has passed. A cycle replays recursively above the same summary. An infinite run conversely chooses a first unfinished child at each depth. Cleanup cannot give an infinite run. To test weak termination from a specified word propagate all possible exit controls through its annotated letters. To test strong termination track whether any exposed head can reach a circuit. Both tests are regular, so inclusion of all starts in either language is decidable. Weak termination of the original starts should be tested by inclusion, since a bad choice can reach a configuration having no terminating continuation even when its initial state has a good choice.

In the acyclic case evaluate the heads in reverse topological order, taking maxima of costs for each possible exit and composing by max-plus multiplication. Silent cleanup costs zero. Every original letter then contributes at most the largest finite head cost. The annotation constraints are checked by guessing the higher summary and requiring the correct final boundary, giving a fixed reader on the literal word. Enumerating integer values of $R$ proves the semidecision statement. With an integral length the first success gives the least radius. A fixed larger bound need only be tested once. These uses of saturation and summaries are instances of [regular pushdown reachability](https://xinliecnu.github.io/xin/papers/ipsj14.pdf) and the [transduced stack construction](https://sv.c.titech.ac.jp/minamide/papers/uezato-ATVA2013.pdf).

## 3. From a nucleus to a one-letter estimate

Take a finite generating set containing all its own sections and the identity, with word length $\ell$. Put $M_j(g)=\max_{|w|=j}\ell(g|_w)$. The section of a product is a product of sections at words of the same depth, so $M_j$ is subadditive. The following quantitative argument spells out the role of [contraction in self-similar actions](https://people.tamu.edu/~nekrash/teaching/15S/part6.pdf).

If the action is contracting, choose $m$ larger than the largest length in a finite attracting set. There is a common depth $n\ge1$ at which every product of $m$ generators has all sections of length at most $m-1$, since there are only finitely many such products. Conversely, a witness $(m,n)$ with this property gives
$$M_n(g)\le (1-1/m)\ell(g)+1.$$
Split a shortest expression into groups of $m$ and use section closure on the remainder. Iteration along depth-$n$ blocks brings every action into a fixed finite ball and other depths cannot increase ordinary length. This proves contraction. A finite witness can be checked by enumerating the products, their sections and shorter expressions for each required equality.

Choose a rational $0<\lambda<1$ with $\lambda^n\ge1-1/m$. Then
$$L(g)=\max_{0\le j<n}\lambda^{-j}M_j(g)$$
is subadditive, has computable finite balls since $L\ge\ell$, and satisfies
$$L(g|_d)\le\lambda L(g)+\lambda^{1-n}.$$
For $j<n-1$ shift the maximum to $j+1$. At the last coordinate use the block estimate. Conversely any bound of this kind with a proper length yields contraction by iteration. Thus in this setting the proposed scalar contraction inequality captures **ordinary** contraction after a change of length. The extra condition needed for controller updates appears next.

## 4. An effective sufficient test for the controller

Give each control a variable $P_p$ bounding the current action and each stored tag type a variable $Q_i$. Use zero for identity tags. A nonempty replacement places a tag of a designated type on its last digit. Types can be indexed by rule. Start the abstract stack at the literal input with identity tags. Compute a safe overestimate of exposed triples of control, raw digit and tag type. One simple method keeps the written digits and their tag types but allows every physical head and every guard outcome compatible with the control. Pushdown reachability gives the possible exposures. A proposed smaller set must be justified, for instance by a regular inductive invariant. Never count an unproved omission as a bound.

For each exposed type $i$ and enabled rule $(p,u,t,r)$ impose the relevant inequality
$$
\begin{aligned}
P_r&\ge \alpha P_p+Q_i+C+L(t) &&(u=\varepsilon),\\
Q_{\rm new}&\ge \alpha P_p+Q_i+C+L(t) &&(u\ne\varepsilon).
\end{aligned}
$$
In the second line the new control action is the identity. All variables are nonnegative. A control used only on literal entry or reset can have bound zero. These inequalities follow from (1) and give an inductive proof for all heights. Any rational feasible point supplies $R$ for Theorem 1. This is a finite linear feasibility problem. In particular for pure pops with $L(t)\le K$, $P=(C+K)/(1-\alpha)$ works. The number of applications of $t$ can grow without bound as the input length increases.

### Spectral version

Write $x_i\ge a\cdot x+c$ for all row alternatives, omitting constant-zero coordinates. Assume $c>0$ for every remaining constraint. This holds by taking any strictly positive contraction intercept. If a sharper estimate uses zero constants, use linear feasibility directly or raise them to obtain a stronger sufficient test. Add harmless rows $x_i\ge 1$ at unconstrained coordinates only if those coordinates are not being fixed to zero. A policy chooses one row per coordinate and forms a nonnegative matrix $A$ of coefficients.

**Theorem 2.** With strictly positive constants the inequalities have a common solution exactly when **every policy has spectral radius below one**.

A solution is strictly positive and $Ax<x$ for every policy, so the weighted sup norm gives the upper bound. Conversely take $y_A=(I-A)^{-1}\mathbf1$ and maximize the sum of its coordinates over the finite set of policies. If some alternative row increases $(Ay_A)_i$, replacing that row by it gives $A'$ with
$$y_{A'}-y_A=(I-A')^{-1}(A'-A)y_A.$$
The inverse is the nonnegative sum of powers including identity. Thus the difference is nonnegative and positive at the improved coordinate, contradicting maximality. All alternatives therefore satisfy $y_i-a\cdot y\ge1$. Scale $y$ by the largest constant to obtain a common solution. With rational coefficients these certificates can be checked by exact arithmetic without a floating point eigenvalue test. This is related to [Blondel and Nesterov on independent row choices](https://perso.uclouvain.be/vincent.blondel/publications/09BN.pdf). The equivalence is for this system of upper bounds. It is not necessary for the original machine, where signs and correlations may cancel.

## 5. Worked examples with the same infinite cyclic action

Use binary payloads followed by a fixed delimiter. Let $T$ add one modulo the payload width, stopping its carry at the delimiter. Take $L(T^m)=|m|$, $\alpha=C=1/2$. Indeed the section on a bit $d$ has exponent $\lfloor(m+d)/2\rfloor$, and the delimiter resets it to zero. For arbitrary $m$ the action is defined by continuing as identity after the first delimiter. This defines a group on all words, including those with no delimiter. The [counter example](ODOMETER.md) uses the same arithmetic operations.

**Expanding and terminating.** In any of three controls stop on the delimiter. On a live bit the rules, in low-first notation, are
$$
A:dZ\mapsto B:01\,T(Z),\quad
B:dZ\mapsto C:T^{-1}(Z),\quad
C:dZ\mapsto A:T(Z).
$$
The $A$ rule writes an identity-tagged 0 then a tagged 1. The next two controls pop them. In $A$ and $B$ every exposed tag is identity. In $C$ it can be the tag of the written 1 or an initial identity. This is an inductive shape invariant, including arbitrary literal starts in $B,C$. From $A$ a complete three-step round removes a single original bit and applies $T^2$ to its remaining payload. Starts in the other controls can first pop one or two letters.

The bounds $P_A=9,P_B=0,P_C=2,Q=6$ work. The constraints are $Q\ge P_A/2+3/2$, $P_C\ge3/2$ and $P_A\ge P_C/2+Q+3/2$. The tag is consumed in a different control, which makes these bounds possible. In fact the least integer radius is **4**. At successive $A$ entries reached from $A$ the pending exponent evolves by
$$x\mapsto 2+\lfloor(x+d)/2\rfloor.$$
The tag on the written 1 is $1+\lfloor(x+d)/2\rfloor$, the intermediate control has exponent $-1$, and its section on the written 1 is zero. Entry from $C$ gives exponent 1, and entry from $B$ either stops early or gives 0 or 1. The interval $[0,4]$ is invariant at $A$ entries. Three raw ones reach 4, and an arbitrarily long continuation may follow. The [checker](verify.py) constructs the finite reachable configurations of actions at these boundaries without a width cutoff.

**Cancellation.** A guard rewritten to itself applies $T$ and $T^{-1}$ alternately to the payload. Its tag alternates between exponents 0 and 1, so a unit bound suffices even though the unsigned inequalities contain a positive increment around a loop. Every payload returns after two steps. Bounded pending actions give a decision procedure for both outcomes.

**Unbounded work with universal termination.** Keep the guard and apply $T$ until the payload is zero. The test is regular. Every input stops, but initial payload value 1 at width $n$ takes $2^n-1$ steps. Before stopping the tag stores that many increments. This example fails every uniform finite radius and excludes an exact time reader of the type above by its linear time bound. The elementary integer rank is distance to zero modulo $2^n$. It remains a decidable system.

**Undecidable family.** The [moving one-bit construction](ODOMETER.md) gives the fourth outcome using a controller with regular tests and a single pair of inverse generators. Thus a common nucleus and even the identical section estimate do not determine which side of the return test a program occupies.
