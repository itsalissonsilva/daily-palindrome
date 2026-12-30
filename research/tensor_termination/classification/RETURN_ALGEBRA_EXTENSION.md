# When can a transformed suffix stay on one stack?

[Classification](CLASSIFICATION.md) · [Original proof](../extensions/control/notes.md) · [Decision boundary](DECIDABILITY_FRONTIER.md)

## 1. Closure under the operations used by a return

A rule on $dZ$ replaces the low digit by $u$ and changes the higher word to $t(Z)$. It sees a control and regular tests of $Z$. Rules may offer finite choices and the terminal set may be any regular set of controlled words. Empty input has a separate rule if live. Nonterminal configurations always have successors. Use canonical low-first words with the empty word for zero.

Here is a sufficient condition permitting erasure, expansion and end output. Take a finite monoid $M$ of action names with identity $e$ acting on all words, including every $t$ used in a rule. Supply output words $b_g,v_{g,d}$ and residual actions $g_d\in M$ satisfying

$$g(\varepsilon)=b_g,\qquad g(dZ)=v_{g,d}\,g_d(Z).$$

Identity copies and continues as itself. Multiplication applies the right factor first. A finite sufficient test is associativity, identity and the following literal identities. Write $g[w]$ for the streamed output on $w$ before end output and $g|_w$ for the remaining action.

$$b_{gh}=g(b_h),\qquad v_{gh,d}=g[v_{h,d}],\qquad (gh)_d=(g|_{v_{h,d}})\,h_d.$$

Induction proves semantic composition. A direct proof of semantic equality also suffices. Require each rule action to take canonical suffixes to canonical words, possibly empty. Check this by product with an acceptor for canonical syntax. Residual actions need only act on words. If the transformed suffix is empty, trim high zeros of $u$. A normalized action can replace an unnormalized one if the resulting tables satisfy the same hypotheses.

**Theorem 1.** There is an effective Boolean matrix $J_M$ on $N$ annotated heads such that

$$
\text{all paths from all starts terminate}\quad\Longleftrightarrow\quad J_M^N=0.
$$

Universal and specified-input forms of weak and strong termination are decidable. For each control both input languages are regular. Under universal strong termination a finite max-plus representation gives exact worst first-passage times on the initial words. For a fixed table this time is $O(1+|w|)$.

The finite-closure approach appears in [Uezato and Minamide's transducing pushdown systems](https://sv.c.titech.ac.jp/minamide/papers/uezato-ATVA2013.pdf). I make stops, variable lengths, costs and quantification over internal configurations explicit.

### Proof by storing pending actions

Stack digit and action tokens above a final bottom marker. A digit prepends itself to the interpretation of the remainder. An action token applies that action to the interpretation of the remainder. Bottom denotes the empty word. Store a pending action $g$ in control. The physical word of stack $W$ is $g(D(W))$ where $D$ denotes interpretation before that action.

All tests are regular on stored words. Combine the tests, terminal set, emptiness and canonical syntax in a reader computing $\sigma$ from the high end. Store the tuple $(\sigma(f(D(W))))_{f\in M}$. Above an action token $h$ take coordinate $fh$. Above digit $d$ take coordinate $f_d$ and prepend $v_{f,d}$ by the reader. At bottom the coordinates are $\sigma(b_f)$. This also tests any fixed prefix followed by a transformed suffix.

Send malformed stacks, noncanonical physical inputs and terminal configurations to a cleanup control deleting tokens at zero cost. Require exactly one final bottom on live stacks. Empty storage is stopped. On other stacks inspect the first token.

1. At action token $h$, pop it and change the pending action to $gh$.
2. At digit $d$, compute $v_{g,d}$. If empty, pop it and continue with $g_d$. Otherwise write $v_{g,d}=aV$. The physical word is $aVg_d(D(W))$ above the untouched remainder $W$. Apply the rule on $a$ with suffix $Vg_d(D(W))$. Replace the stored digit by the literal tokens for $u$, the token $t$, the literal tokens for $V$ and the token $g_d$, in that order. Set pending action to $e$ and control to the specified exit. Trim $u$ first if required.
3. At bottom use $b_g$ as the whole physical word. Compute the chosen update on this fixed finite input. Replace bottom by its literal result followed by bottom and reset the pending action to $e$.

Charge one to actual rules and zero to other moves. A live empty word exposes only empty streamed outputs until bottom. Silent inspections strictly reduce stored length and cleanup can only finish. Every live physical choice occurs after finitely many silent moves and each actual move gives its exact physical successor. Every valid internal configuration already denotes a possible physical start. Every original start has a literal representation. This proves both directions, including universal quantification.

### From simulation to a certificate

For each stored letter annotated by the summary of the higher tokens, compute the least Boolean relation of possible entry and exit controls on complete removal. A rule writing $a_1\cdots a_k$ and entering control $r$ contributes row $r$ of $R_{a_1}\cdots R_{a_k}$ to the source row. Include only reachable summaries. A head has an edge to child $i$ in control $s$ exactly if row $r$ of the product of the first $i-1$ relations contains $s$. Keep a finite derivation for each bit when first inserted. This gives $J_M$.

An infinite execution has an infinite chain of unfinished children. Conversely a graph circuit replays using recorded earlier returns on any suffix of the right summary. An infinite silent circuit is impossible. Acyclicity is therefore equivalent to the displayed nilpotency criterion. Missing rows detect failure of universal weak termination. Scanning an annotated word propagates possible controls and detects exposure to a head reaching a circuit. Guessing annotations and checking them against the final summary gives finite readers on unannotated words.

On an acyclic graph replace each row by exact maximum costs conditional on exit. Compose in max-plus order and add the rule charge. Evaluate only child rows reached after a possible prefix return. They precede the parent in reverse topological order. Induction proves exactness even for zero charges. Each original digit and bottom contributes at most the largest finite head cost. A certificate contains the least-return derivations, closure checks, a topological order and local cost equalities. Zero charges make the order check relevant. The [original calculation](../extensions/control/notes.md) supplies the matrix reader with bottom absorbed in its final vector.

### Regular lookahead inside a pending operation

There is a further extension when a streaming rule needs to know whether its remaining output will vanish. Allow $v_{g,d}$ and $g_d$ to depend on any fixed finite tuple of regular tests of $Z$ in $g(dZ)$. Retain the semantic composition law and require a proof of it for the supplied actions. In the summary tuple include all the new tests. At the stored letter the identity coordinate of the remaining stack supplies the tests of $D(W)$. Use them to choose the output and residual for each pending action. The formula for an action token still uses the product, since that equality is semantic. This proves the same termination theorem. The simple unguarded multiplication test above is no longer itself the required proof of composition.

In particular let $f$ be **any** letterwise map fixing zero, including one that deletes information by sending nonzero digits to zero. Use the operation $T_f(w)$ which applies $f$ and trims all high zeros. Then $T_f T_g=T_{f\circ g}$ because $f(0)=0$. Include the literal identity for unnormalized token strings. To process $dZ$ omit the output digit precisely if $f(d)=0$ and every symbol of $Z$ maps to zero. This is a regular test, and the residual is always $T_f$. The finite family of normalized maps therefore suffices even when an unbounded run of high zeros disappears. This argument would fail if later maps were allowed to turn discarded padding into live digits.

## 2. What finiteness means

For a letter-to-letter action the residual at $x$ is uniquely determined by $g(xZ)=g(x)(g|_x)(Z)$. In a representation leaving the remaining word untouched and storing its exact pending transformation, **finitely many names suffice exactly when closure under products and residuals is finite**, provided arbitrary calls and exposures are permitted on all words. Sufficiency follows above. For necessity every product is demanded by successive calls and every residual by exposing the specified prefix. Two different functions disagree on a remaining input and cannot use one exact name. This necessity concerns that representation. A smaller reachable domain or a quotient for a particular observable can change the answer.

* Letterwise maps generate a finite monoid with trivial residual changes. On canonical integers the test applies directly if nonzero leading digits stay nonzero. Finiteness as a group of sequential whole transformations does not imply finite residual closure. Toggle a gate bit and apply the binary odometer or its inverse to the remaining bits according to that bit. The operation is an involution. Its residuals contain the odometer of order $2^L$ on length $L$. A fixed final delimiter can protect high zeros. This only obstructs the exact pending-name representation.
* In ternary take the morphism fixing 0 and 1 and sending $2$ to $11$. It squares to itself and continues as itself. The morphism deleting all zeros is another example on the whole canonical domain. Deleting all 2s can expose a high zero, so the canonicality proviso matters.
* Infinite closure does not imply undecidability. Use a ternary stack of bits followed by 2. At each pop increment the remaining bits modulo their width, retaining the delimiter. Pop the delimiter when exposed. Malformed inputs are terminal. Width decreases by one, though the increment has unbounded order.
* A single **idempotent** binary sequential transformation already suffices for undecidability with regular inspection. The [explicit simulation](DECIDABILITY_FRONTIER.md) gives the decision lower bound. Identity and reversal also form a finite group sufficient with suitable prefix rules. Reversal is outside the one-way hypothesis.
* Even requiring **invertible sequential** transformations does not rescue the whole-action test. The [mask construction](INVOLUTION.md) strengthens the gate example to a decision lower bound for a group of order two. Its ternary version preserves every zero position.

## 3. A sufficient condition using observations

Suppose a supplied projection from configurations to a covered system preserves terminal status. Require the set of projected successors of each live input to equal the successor set of its image. Every projected run lifts by choosing a realizing successor at each step. Both path quantifiers and stopping times agree. For universal equivalence require surjectivity or restrict the target decision to the image. A regular image and regular inverse images of regular languages suffice for termination tests. A letter projection also transfers the cost reader. The increment example has this quotient by forgetting bit values. For arbitrary transformations the hypotheses are proof obligations.

Even the finiteness problem for the semigroup generated by the states of a Mealy automaton is [undecidable](https://arxiv.org/abs/1304.2295). The theorem asks for a finite witness and gives an effective test once supplied. [Executable checks](check.py) include a projection, variable-length morphisms and the involution.
