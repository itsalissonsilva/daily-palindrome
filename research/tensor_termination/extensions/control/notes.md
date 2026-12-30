# Finite control and a regular test of the remaining digits

I used the [original digit replacement problem](../../reports/residue_maps.md) to ask which part of the nilpotency argument survives when the replacement can change the state of a finite controller. The new dependency matrix has one row per possible **entry** into a digit. To find its nonzero entries I first have to know which states can **return** after the digits to its left have finished.

There are three conclusions. The dependency matrix still gives an exact test of universal termination. A second collection of matrices gives the worst possible first passage time, with a sharp dimension bound. Finally, every failure of universal termination admits a witness with a fixed repeated block. That last statement concerns the existence of a witness, since different choices on the same input can also give more complicated infinite paths.

## 1. The arithmetic system

Write $x=n-1$ from the units end in base $q\ge2$, with the empty word for zero. A state is a control $p\in P$ and an integer $n\ge1$. Stop at 1 in every control. If $x=qm+d$, a rule may inspect the digit $d$, the control, and a finite summary $z$ of the canonical digits of $m$. It chooses a new control $r$ and a finite word $u$ from a nonempty finite list. The next state is

$$
(r,\ 1+q^{|u|}m+v_q(u)),\qquad v_q(u)=\sum_{i=0}^{|u|-1} u_i q^i .
$$

In words, $dZ$ becomes $uZ$, with high zeros removed. Even a zero digit can have a nontrivial replacement when $m>0$. No rule rewrites the remaining word $Z$ in that step.

I compute $z$ by a finite automaton reading from the most significant end. Write $\sigma(\varepsilon)=0$ and $\sigma(dZ)=\delta_d(\sigma(Z))$, requiring $\delta_d(z)=0$ exactly when $d=z=0$. Thus 0 means an empty or padded zero word. A finite collection of regular tests of the remaining digits can be combined this way by reading the canonical high end first and keeping a separate empty state. Discard unreachable summaries. Let $S$ be the number of **nonzero** summaries and $p_0=|P|$ the number of controls.

A head is $h=(p,d,z)$. There are $N=p_0q(S+1)$ heads. I allow padding during proofs. The head $(p,0,0)$ must delete the zero and preserve $p$ at cost zero. Every other head costs one step. This is bookkeeping for the integer convention. High zeros cannot affect a summary, and after the integer reaches 1 the padding disappears in finitely many silent moves. Every other head is realizable with a canonical higher word of the designated summary.

I distinguish **strong termination**, meaning every legal path hits 1, from **weak termination**, meaning at least one path hits 1. Universal statements quantify over every control and every positive integer. The method also decides both properties for individual inputs.

## 2. Finite returns before recursion

If a rule emits $u=e_1\cdots e_k$ above an old suffix of summary $z$, annotate its letters by

$$
a_i=(e_i,z_i),\qquad z_i=\sigma(e_{i+1}\cdots e_k Z),\qquad \sigma(Z)=z .
$$

Compute these from right to left. A reduction of $e_i$ and its descendants cannot modify the suffix determining $z_i$. This is the reason the annotations suffice.

For $a=(d,z)$ let $R_a$ be the Boolean matrix whose entry $(p,r)$ means that $d$ and all its descendants can be removed in finitely many moves leaving the old suffix unchanged in control $r$. With rows indexing entry controls, start all matrices at zero and insert the following implications until no entry changes. For each rule $(p,d,z)\to(r,u)$ insert row $r$ of

$$
R_{a_1}\cdots R_{a_k}
$$

into row $p$ of $R_{d,z}$ by Boolean union. The empty product is the identity. There are at most $Np_0$ insertions of individual entries. A newly inserted entry has a finite derivation, obtained by concatenating the recorded returns. Conversely any finite return begins with a rule and splits into the returns of its children in order. Induction on the finite derivation proves completeness. Taking the least fixed point prevents a loop from serving as its own evidence of a finite return.

Now form a directed graph on heads. For each rule with output as above, add an edge from $(p,d,z)$ to $(s,e_j,z_j)$ exactly when

$$
(R_{a_1}\cdots R_{a_{j-1}})_{rs}=1.
$$

Keep the rule and position on the edge. Its witnesses finish the earlier children in the required state, then expose child $j$. Let $J$ be the Boolean adjacency matrix. A head can have finite returns and also lie on a cycle of $J$.

### Theorem 1. Termination and nilpotency

The following are equivalent.

1. Every legal path from every control and positive input reaches 1.
2. $J^N=0$ over the Boolean semiring.
3. There exist strictly positive integer weights $w_h$ with $Jw<w$, interpreting the entries of $J$ as ordinary integers.
4. The local max-plus inequalities of Section 4 have a row-total finite certificate.

**Proof of 1 through 3.** An infinite run on a finite initial word must spend infinitely many moves on the descendants of one of its initial letters. On expanding that head, there is a first child whose processing never finishes. Its earlier siblings have finite returns, so it supplies an edge of $J$. Repeat to obtain an infinite walk through finitely many heads and hence a cycle.

Conversely, choose a cycle and a suffix realizing the summary at its first head. For each edge fire the designated rule and replay the finite returns of the earlier children. This works for any suffix of the correct summary. Completing the circuit exposes the same head above a suffix with the same summary. The circuit can be repeated indefinitely. No padding head lies on a cycle since its replacement is empty. Every circuit therefore contains actual arithmetic moves, and reaching the integer 1 would leave only a finite number of padding moves. This proves nontermination.

A graph on $N$ vertices is acyclic exactly when no length-$N$ walk exists. For integer weights take $w=\sum_{j=0}^{N-1}J^j\mathbf1$ in the acyclic case. In the other direction summing the strict inequalities around a cycle contradicts positivity. These weights rank the recursive calls. They need not equal the arithmetic cost of a word. Section 4 proves the last equivalence.

**Weak termination.** Every start has a terminating choice precisely when every row of every $R_a$ is nonempty. Sufficiency follows by processing the initial letters in sequence. A missing row has a realizing suffix, and a terminating computation on that input would have to finish the head, including any silent padding at the end.

**Specified inputs.** For an annotated initial word, propagate the possible controls through the Boolean products. Weak termination means the final set is nonempty. Strong termination fails exactly when an exposed head can reach a cycle, including any head exposed after a finite return of an earlier prefix. These tests are regular languages of the original words. For example, a finite reader can guess the next suffix summary, check $\delta_d(z)$ against the current one, and require summary zero at the end. The annotation is unique on a complete word. Tracking the finite set of possible controls and a flag for an exposed unsafe head suffices. Equivalently one may reverse the reading order and use finite relation products. The subtraction of one for the initial encoding is a finite digit operation as well.

**Reduction to the original criterion.** If rules depend on the digit alone and zero pops, ignoring annotations projects every call onto a digit dependency. A cycle of digit dependencies yields an infinite run by persistence of a digit reaching that cycle, even when later siblings cannot be exposed. Thus the tests agree on universal termination. The two adjacency matrices need not be identical.

## 3. Joint nilpotency and a failed test

After computing the **common** return relations, split $J$ by rule labels into Boolean matrices $J_i$. Distributivity gives $J^N=\bigvee_{i_1,\ldots,i_N}J_{i_1}\cdots J_{i_N}$. Universal strong termination is therefore exactly joint nilpotency for this family. A common weight vector from Theorem 1 works for every $J_i$. Conversely strict positive integer inequalities for all the $J_i$ exclude every cycle by following one edge at a time.

Here is why separately analyzing each rule table and then combining the matrices can fail. Use controls $A,B$ in binary. A live low zero pops and toggles the control. In the table the entries specify the new control and the replacement of a 1, with the units end on the left.

| Entry control | Table X | Table Y |
| --- | --- | --- |
| $A$ | $(B,11)$ | $(A,\varepsilon)$ |
| $B$ | $(B,\varepsilon)$ | $(A,\varepsilon)$ |

In X both children return in $B$. In Y both rules simply pop. The union of the separately computed graphs has square zero. Under switching, X at $A$ creates two ones and Y removes the first in $B$, exposing the second in $A$. Thus $(A,2)\to(B,4)\to(A,2)$. The mixed return creates an edge to a later child, invisible in either separate graph. The [regression test](main.py) checks the square-zero statement and verifies the resulting cycle independently.

A length test can change the answer with just one control. Delete zeros. Delete a 1 when its higher suffix has even length or is empty. Otherwise replace it by $10$ in low-first order. The new 1 sees an even length and disappears, followed by the new zero. Changing the replacement to $11$ produces $4\to8\to4$. I originally included the latter as a terminating example. Direct evaluation caught the return.

## 4. Max-plus costs and a sharp dimension bound

In the max-plus semiring, addition means maximum, multiplication means ordinary addition and the missing entry is $-\infty$. Thus a matrix product maximizes the sum of costs over compatible intermediate controls. Write $\otimes$ for this product.

For each letter $a=(d,z)$ choose a matrix $W_a$ with entries in $\mathbb N\cup\{-\infty\}$, requiring a finite entry in every row. The padding matrix $W_{0,0}$ is the max-plus identity. For each actual rule $(p,d,z)\to(r,u)$ require, for every exit control $v$,

$$
W_{d,z}(p,v)\ \ge\ 1+(W_{a_1}\otimes\cdots\otimes W_{a_k})(r,v).
$$

**Proof of sufficiency.** On a word with its annotations take the maximum over the final control of the product, starting in the given entry control. This is a finite nonnegative integer by the row condition. In a step the suffix retains all its annotations. Multiply the displayed inequality by its matrix product on the right and maximize over exits. The rank before the step is at least one more than the rank afterward. Padding contributes the identity. At 1 the rank of the empty word is zero. This proves termination for every legal path.

**Necessity and exact cost.** In an acyclic graph compute rows in reverse topological order. For each achievable exit use the maximum over the right sides of all its rules, assigning $-\infty$ to impossible exits. A child row is needed only after a possible return of its prefix. These are exactly the edges already included in $J$, so all required rows are available. All heads finish and all rows have finite support with at least one entry. Induction on this order proves that a finite entry is the largest achievable cost of returning in that control. Each maximizing product uses compatible exits and their finite computations concatenate. The resulting rank is the exact worst-case first passage time, completing Theorem 1.

This also explains why entry and exit must be kept together. Maximizing one child's duration without remembering its exit may leave the following child with a control it cannot actually receive. The max-plus product handles this constraint locally.

The [checker](check.py) verifies equality to the maximum for the displayed certificates. Such a solution represents attainable costs even without trusting the solver's graph. For any finite entry of positive cost, a maximizing rule and choice of intermediate controls realize that entry using smaller nonnegative child costs. The only zero-cost entries are identity returns of padding. Induction verifies attainability, and the inequality already bounds every execution.

**Growth of the bound.** With at most $K$ emitted digits per rule, a single head has at most $1+K+\cdots+K^{N-1}$ nodes in any completed expansion tree when $J^N=0$. Thus the time for a word of length $L$ is at most $L$ times this sum. For a fixed strongly terminating table it grows at most linearly in digit length, although table entries can have exponentially large values. The Boolean return calculation and the row products take polynomial time in the explicit rule table, including the lengths of its words. This uses matrix multiplication across one position at a time. Enumerating every intermediate control tuple would lose that bound.

### Theorem 2. Exact dimension in the worst case

For a specified initial control of a strongly terminating table, the worst-case time on canonical low-first input words of $n-1$, with the empty word included, has a stationary max-plus representation of dimension at most

$$
p_0 S+1 .
$$

For every $p_0,S\ge1$ some deterministic table attains this bound when the radix may vary.

**Upper bound.** Use states $(p,x)$ with $x\ne0$ and a final state $E$. Start with weight zero at every state of the requested control and at $E$, and $-\infty$ elsewhere. The only final state is $E$. On digit $d$ allow the edge $(p,x)\to(r,z)$ of weight $W_{d,z}(p,r)$ when $z\ne0$ and $x=\delta_d(z)$. When $x=\delta_d(0)$ also permit $(p,x)\to E$ of weight $\max_r W_{d,0}(p,r)$. At $E$ allow only a zero loop on digit 0 with weight zero. For a nonempty canonical word the last digit is nonzero, so acceptance must enter $E$ on precisely that digit. Reading the summary constraints backward then gives a unique annotation. The maximum over control paths gives the previous product and the empty word has cost zero.

**Lower bound.** Put $n_*=p_0 S$ and take radix $2n_*+2$. Reserve 0 and a work digit, and use one prefix digit $A_i$ and one suffix digit $B_i$ for each index $i=(p_i,z_i)$ with $z_i\ne0$. A nonempty word has the summary attached to its low digit, with $B_i$ assigned $z_i$. Use arbitrary nonzero summaries for the other live digits and the prescribed zero convention.

The work digit and zero disappear in one actual step when live. Reading $A_i$ sets the control to $p_i$ and emits one work digit if the higher suffix has summary $z_i$, otherwise nothing. Reading $B_j$ emits one work digit if the current control is $p_j$, otherwise nothing, and preserves the control. These rules terminate since the only children are work digits. Let $\tau$ denote time from one fixed initial control $p_*$. Then

$$
\tau(A_i B_j)=2+[z_i=z_j]+[p_i=p_j],\qquad
\tau(A_i)=1,\qquad \tau(B_j)=1+[p_*=p_j].
$$

Take the matrix of $\tau(uv)$ on rows $\varepsilon,A_i$ and columns $\varepsilon,B_j$. Its unique maximum permutation sum is $4n_*$ on the diagonal. Any other permutation fixing the empty position loses at least one. Moving the empty row and column replaces one four by at most $2+1$ and cannot improve any other row.

A dimension-$r$ max-plus representation factors this matrix through $r$ coordinates at the cut between $u$ and $v$. If $r<n_*+1$, two maximizing diagonal entries must use the same coordinate. Exchanging their columns then gives at least the same total, contradicting uniqueness. This proves sharpness. The argument uses the distinction between tropical nonsingularity and factor rank studied by [Develin, Santos and Sturmfels](https://arxiv.org/abs/math/0312114). It is a worst-case result. An individual table or a fixed small radix may require less.

## 5. Cycles, escape and word templates

For an edge to child $j$ write $V=e_{j+1}\cdots e_k$ for the part of the new word left above that child. Mark the edge if the old higher suffix was nonempty in value and $V$ is nonempty as a word. Keep parallel edges because their marks can differ.

**Theorem 3.** A nonterminal cycle of controlled integers exists exactly when the unmarked subgraph has a cycle. A run tending to infinity exists exactly when some closed walk contains a marked edge. Both can occur for one rule table. For a specified start, restrict to the portion reachable through the initial word and the calls of Section 2.

**Proof.** Along a graph walk a nonzero higher suffix stays nonzero, since it is only extended on its low side. On a closed walk the flag for a nonzero suffix is therefore constant. When the flag is false all appended suffixes are high zeros and disappear on normalization. When it is true each marked edge adds at least one digit that cannot be trimmed, even if the digit is zero.

Choose a closed walk and fix a finite derivation of every earlier sibling return. Replaying the walk starting at $dZ$ exposes $dVZ$ at the end in the same control, where $V$ concatenates the individual suffixes in reverse visit order. The new higher summary is the original one, so the derivations repeat without change. An unmarked circuit returns to the same integer. On a marked circuit the actual words at the finitely many phases have the form $P_i V^t Z$ in low-first order. The nonempty tail $Z$ stays visible. Each phase tends to infinity. Thus a single repeated block suffices, and all intermediate phases avoid the target.

Conversely, follow the infinite chain of unfinished children from Theorem 1 in any infinite run. If it contains infinitely many marked edges, some marked edge repeats in the finite graph. If it contains only finitely many, an unmarked cycle occurs. The first case cannot describe a bounded run since the retained higher word grows indefinitely along the chain. The second cannot describe a run tending to infinity since the canonical higher word eventually stays fixed at the successive exposures. This proves both necessary conditions.

For a deterministic table the witness after entry is the actual orbit. Under nondeterminism an individual run may be unbounded and still revisit a small seed indefinitely. For example, allow $1\mapsto11$ and $1\mapsto\varepsilon$ on a binary stack initially containing one 1. In excursion $k$ push $k$ times and pop $k$ times. This returns to the integer 2 each time, with arbitrarily large peaks. Always pushing instead gives a one-block escape witness. The theorem classifies the behaviors a table admits.

For any failure of strong termination, an initial finite path into a graph cycle and the subsequent repeated circuit give a W1 witness in the [language terminology](../languages/notes.md). This conclusion holds for the encoding of $n-1$. Adding one preserves this form after a finite adjustment of the entry if needed. In low-first order the carry crosses an initial run of maximal digits. Each repeated block it crosses entirely consists only of maximal digits and becomes a repeated block of zeros. At the first block containing a smaller digit, only its first copy changes, leaving $t-1$ copies. A carry past the whole word appends 1. For $t\ge1$ these are fixed choices in each phase.

## 6. Enumeration and independent checks

I used two binary controls. A live 0 pops and toggles the state. For each control on a 1 the choices are a new control and any word of length at most two, independently of the suffix. There are 14 possible actions. The deterministic family has $14^2$ tables. Allowing each row one action or a pair of distinct actions gives $(14+\binom{14}{2})^2$ and includes the deterministic family. The third test uses a single control and a separate replacement of 1 for each of the three suffix summaries empty, odd length and positive even length. A 0 pops.

| Tables | Every path terminates | Every start has a terminating path, some infinite path | Some start has no terminating path |
| --- | ---: | ---: | ---: |
| 196 deterministic | 78 | 0 | 118 |
| 11,025 with up to two actions | 1,569 | 6,510 | 2,946 |
| 343 length tests | 45 | 0 | 298 |

| Tables | Nonterminal cycle only | Escape only | Both |
| --- | ---: | ---: | ---: |
| 196 deterministic | 54 | 28 | 36 |
| 11,025 with up to two actions | 3,112 | 249 | 6,095 |
| 343 length tests | 270 | 16 | 12 |

For every strongly terminating table I compared the ordinary integer recurrence, the annotated products and the unannotated reader on all controls and starts 1 through 32. The mixed family alone gave 100,416 comparisons. For each other table the checker verifies a return derivation and a closed walk for each reported behavior. The program also computes the maximizing permutation sums for the lower-bound examples at dimensions 2, 5 and 13. In all three cases the maximizer is unique.

The [solver](model.py) and [checker](check.py) share no implementation of return saturation. The latter checks local equalities or replays finite return facts in dependency order, then checks the labelled circuit. The [saved results](results.json) contain nine complete examples and the aggregate counts. The [enumerator](main.py) regenerates the remaining proofs in memory. A changed cost and a changed return path give two negative controls. Run the following in this directory.

~~~text
python -B main.py --check
python -B check.py
~~~

## 7. Scope and prior work

The rules operate on one stack. [Esparza, Hansel, Rossmanith and Schwoon](https://archive.model.in.tum.de/um/bibdb/esparza/cav00.pdf) give the repeating-head construction, and [Schwoon's thesis](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/schwoon-phd02.pdf) treats regular valuations of stack contents. The use of annotated symbols and finite returns belongs to that theory. [Weighted pushdown systems](https://research.cs.wisc.edu/wpis/papers/fsttcs07.invited.pdf) give the broader setting for composition of path values. I used acyclicity here to obtain finite maxima without assuming that an increasing sequence of arbitrary max-plus weights stabilizes.

The proof relies on leaving the older suffix intact until the new letters have returned. Reading a fixed bounded number of low digits can be compiled into finite intermediate control with an explicit bottom marker, provided that each simulated rule finishes its inspection in bounded time and preserves the intended stopping convention. An operation that edits two independently accessible unbounded regions no longer has this property. The [two-counter construction](../languages/notes.md) illustrates why adding general zero tests to two freely updated counters changes decidability. I make no priority claim for the arithmetic specialization or the sharp dimension calculation.
