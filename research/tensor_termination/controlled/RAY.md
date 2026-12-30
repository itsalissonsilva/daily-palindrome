# One numerical coordinate with changing width

[Classification](REPORT.md) · [Fixed precision](SCANS.md) · [Classical obstruction](COLLATZ.md)

I allow a pending translation to carry through arbitrarily many high digits, including into a new digit. A controller can change direction, use the whole current representation in its tests, and make nondeterministic choices. The decision procedure uses the numerical order of the positions.

## 1. The model and the result

There are finitely many controls $p$ and one moving coordinate $x\in\mathbb N$ including zero. A finite table enables edges
$$
(p,x)\longrightarrow(r,x+c)
$$
by regular tests on canonical base-$q$ digits for a fixed $q\ge2$. Each $c$ is a signed integer constant. Negative destinations are disabled. Terminal vertices have no outgoing edges, and every other vertex has a successor. A regular domain can be enforced by testing both ends. An arbitrary fixed number of immutable nonnegative integer parameters may be read synchronously in the tests. They are part of the input and stay fixed throughout a run.

A relation is **synchronized** if a finite automaton reads its digit tracks in parallel with high-end padding. I use canonical words with a distinct padding symbol, or equivalently equal-length numerical words padded with high zeros, subject to normalization. Converting either convention to the other is regular. The finite control is a separate finite tag.

**Theorem 1.** Both reachability and positive-length reachability are effectively synchronized, uniformly over the parameters. The same is true with an additional variable upper bound on positions visited along the path. Consequently the following sets of starting configurations are effectively regular.

* Some run terminates, or every run terminates.
* Some infinite run stays bounded, some run tends to infinity, or some unbounded run visits a bounded interval infinitely often.
* A specified regular target is visited, with existential path choice. Stopping at its first visit also gives the universal eventual visit test.

This decides each question on a literal input and under existential or universal quantification over a regular input language. The exact supremum of the magnitude of the cumulative translation over all finite prefixes from such a language is computable, allowing infinity.

## 2. Constructing the finite reader

First truncate the graph to $[0,q^L)$, deleting edges leaving that interval. Color each position by all its enabled edge types and terminal flags. Add marks for the two endpoints of the query. If there is a ceiling, a third mark and a finite flag delete positions above it. Marks may coincide. The colors are given by one high-first finite automaton on the $L$ digits of the position and the immutable parameters, with high zeros interpreted as padding. Take $L$ large enough for all supplied numbers.

In numerical order this finite colored line has a finite automaton deciding the path question. Here is a direct construction. Put $D=\max(1,\max |c|)$, taking 1 for an empty table. At a cut retain the last $D$ columns and any marked endpoints already encountered, with one vertex per control. Keep the colors needed to insert edges and the positive-length reachability matrix on the retained vertices through the whole processed prefix. When inserting a column, add all incident edges within the new prefix, including backward edges and stationary ones. Take positive transitive closure, then forget older unmarked columns. No new edge can later touch a forgotten column. Its effect on paths between surviving vertices has already been recorded. This proves the invariant by induction, including paths that cross a cut repeatedly. Equality gives the separate zero-length option.

To read the resulting line of $q^L$ colors in $L$ digits, use the transition monoid of this last automaton. For every state $s$ of the color automaton and every subset $J$ of the marks, store the monoid element for a subtree of positions having those marks. At height zero the entry is a single colored letter carrying $J$. Suppose the next low-first query digits split $J$ into $J_d$ according to their values $d$, and the next parameter digits are $b$. Replace the table by
$$
V'(s,J)=\prod_{d=0}^{q-1} V(\delta(s,d,b),J_d)
$$
in increasing order, with multiplication denoting chronological processing. This prepends a digit to the positions already processed. Each child gets the same lower parameter digits. Induction gives the whole line at the initial color state with all marks. The table ranges over a finite set independently of $L$. This is the same finite product used for [cyclic scans](SCANS.md), with the boundary edges removed.

Finally existentially allow *any* number of additional common high zeros. In a low-first reader mark as final the states from which some string of all-zero columns reaches acceptance. Every finite path fits in one sufficiently large truncation. Each path accepted at a truncation is a genuine path of the original graph. This proves both directions without assuming a bound on excursion height. It also explains why cyclic wrap at a variable truncation would invalidate this last step.

## 3. From paths to decisions and time

Write $R(x,y)$ for reachability with control tags implicit, $R^+$ for its positive version. First-order operations on synchronized relations are effective by Boolean operations and projection with padding. The following tests suffice.

1. A bounded infinite path exists exactly when $\exists y\,(R(x,y)\land R^+(y,y))$.
2. Escape is possible exactly when the reachable set is unbounded. For the nontrivial direction delete cycles from finite paths to obtain simple paths to infinitely many endpoints. The finitely branching tree of simple paths has an infinite branch. Each bounded interval contains finitely many configurations, so that branch tends to infinity.
3. Unbounded recurrent motion is possible exactly when a reachable vertex $y$ has an unbounded strongly connected component. Test whether for every bound $B$ there is a $z$ above $B$ with $R(y,z)$ and $R(z,y)$. One can concatenate round trips. Conversely some vertex recurs infinitely often on any such run by the finite number of controls over a bounded interval.
4. Weak termination is reachability of a terminal. Strong termination excludes the first two cases. These tests allow several behaviors from the same start.

Project $|y-x|$ from all reachable pairs with allowed entry, forgetting controls. Its graph uses ordinary bounded carries. After canonicalization infinitude decides unboundedness. A finite regular language can be enumerated for its exact maximum, with value zero for an empty language. The difference is exactly the cumulative translation since the coordinate never wraps.

**Corollary.** For a fixed controller let $m$ be the maximum digit length of an input and its parameters. From strongly terminating starts every run has height and time $O(q^m)$. For deterministic rules the exact time to termination, extended by zero outside its domain, has an ordinary nonnegative integer matrix representation on the input digits.

Indeed, an $S$-state synchronized automaton has a uniform output length bound $m+S+1$ on each finite fiber, even if other fibers are infinite. A longer output would allow a nonempty loop among the extra digits with every input padded, keeping the leading nonzero output digit intact. Pumping it gives infinitely many distinct outputs. Apply this to reachability on a strongly terminating start. No vertex can repeat, proving the time bound. For determinism count reachable nonterminal vertices, intersecting first with the terminating domain. Pad to exactly $m+S+1$ digits, guess the output track of that length and sum the deterministic transition matrices over its possible digits at each step. High padding is fixed and can be absorbed into the last vector. Each endpoint is counted once, including its finite control. This also gives a separate regular flag distinguishing a zero-step hit from divergence.

For instance, increment $x\ge1$ until its first power of two $y\ge x$, take one stationary step to a second control, and decrement to zero. Its time is $2y-x+1$. Both the cumulative translation and the return delay are unbounded over inputs. Replacing the final countdown by perpetual increment gives an escaping run for every input, still recognized by the theorem.

## 4. Combining different controllers

Suppose a finite directed acyclic graph organizes phases. In each phase assume one can compute the regular entry sets for internal divergence and for reaching a supplied regular exit set. Both one-coordinate theorems have this property. So do ordinary pushdown systems with regular tests and the [finite-return construction](../classification/RETURN_ALGEBRA_EXTENSION.md) when their stated hypotheses hold. At a change of phase require effective regular inverse images of regular sets, for instance by a synchronized relation, and account for any dead ends as stops.

Process phases in reverse order. Pull back successful next entries through each exit relation and take the union with local terminal exits. Apply internal reachability for weak success. For divergence pull back divergent next entries, apply internal reachability and add internal divergence. A path has only finitely many changes of phase, so these alternatives are exhaustive. Complementation yields strong termination. This allows irreversible changes of representation between phases. Repeating an arbitrary change indefinitely would need a separate argument.

The construction is a specialization of finite-word automata methods. For background see [automatic presentations and their closure operations](https://www.cs.ox.ac.uk/people/vince.barany/BGRsurvey.pdf) and [the finite-fiber length bound, Proposition 3.1](https://www.cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitations.pdf#page=4).
