# Finite control, exact termination times and the limits of digit languages

Second investigation · 28 December 2026 · [First report](first_report.md)

**Finite control preserves the nilpotency criterion if the dependency matrix records which calls can actually occur.** I allowed a replacement to change the control, inspect the remaining digits through a finite automaton and choose among several legal rules. For this class I can decide whether every path terminates, whether at least one path terminates, and whether a cycle or an escaping path exists. The last two questions can both have a positive answer.

The same calculation gives an exact matrix representation of the worst time to reach 1 when all paths terminate. With $P$ controls and $S$ summaries of nonempty higher words, the required dimension is at most $PS+1$ over the max-plus semiring. There are deterministic examples attaining it when the radix may vary.

The boundary with Collatz is precise. The set of terminating inputs for the controlled rules is always regular. **For $T_{5,1}$ the full set of inputs reaching 1 is not binary regular**, even though there are infinite binary regular sets whose members all avoid 1. I give the deduction in Section 2. It does not require an escaping orbit.

## 1. Finite control and the order of composition

I write the digits of $n-1$ from the units end. For $n-1=qm+d$ a rule in control $p$ sees $d$ and a summary $z$ of $m$, calculated by a finite automaton reading the higher digits from their most significant end. It chooses a control $r$ and a replacement word $u$, giving

$$
(p,n)\longmapsto(r,1+q^{|u|}m+v_q(u)).
$$

In this first model the higher word stays intact. I stop at 1, so any high-zero padding is removed at no arithmetic cost. Section 5 extends the test to rules that change arbitrarily many higher digits.

Consider two binary controls $A,B$. A live zero pops and toggles the control. On a 1 use these rules, with each entry giving the new control and replacement.

| Control | X | Y |
| --- | --- | --- |
| $A$ | $(B,11)$ | $(A,\varepsilon)$ |
| $B$ | $(B,\varepsilon)$ | $(A,\varepsilon)$ |

Both tables terminate on their own. In X the first new 1 finishes in $B$, so the second one also disappears in $B$. Allow Y to process the first new 1 instead, and it returns in $A$. This gives $(A,2)\to(B,4)\to(A,2)$. Even the union of the two separately computed dependency graphs has square zero. Combining the choices before computing possible returns is essential.

### The exact test

For each digit and summary, form the Boolean relation of possible returns from one control to another after that digit and all its descendants have been removed. Start from the empty relations and add only returns justified by already available ones. This terminates because there are finitely many control pairs.

Make a vertex for each triple $(p,d,z)$. Put an edge to a replacement digit in a specified control if the earlier replacement digits can all finish in sequence and leave that control. Let $J$ be this graph's adjacency matrix and $N$ its number of vertices.

* Every start admits a terminating path exactly when every return relation has a nonempty row for every entry control.
* Every path from every start terminates exactly when $J^N=0$. An infinite path must keep entering descendants that never finish, which forces a cycle in the graph. Conversely the finite returns recorded along a cycle let me repeat it above a compatible higher word.
* After computing the common returns, splitting $J$ by rule gives joint nilpotency as an equivalent condition. Ordinary positive integer weights strictly decreasing along these calls exist precisely in the same case.
* For exact times, replace each return bit by the maximum cost of returning in the specified control. The matrix product adds costs along compatible paths and takes the maximum over intermediate controls. Its local equalities give a certificate that can be checked without running the graph search.

The [proofs and sharp dimension example](extensions/control/notes.md) include the treatment of padding, a first-passage formula and the construction of the $PS+1$ reader. Its lower bound uses a matrix of first-passage times indexed by input prefixes and suffixes, with a unique maximizing permutation. Two diagonal entries cannot share the same internal coordinate without introducing a tie.

### What can run forever?

On each graph edge I keep the part of the replacement that remains above the selected child. Returning to the same vertex leaves the old higher word intact, possibly with an extra block inserted in front of it. When the old word has positive value, even an inserted block of zeros increases the width. When its value is zero, a return to that summary can insert only padding.

It follows that any failure of strong termination admits a witness with finitely many phases, each of the form $A V^t Z$. For deterministic rules the actual infinite orbit eventually has this form. With choices, a particular path can have unbounded peaks while returning to its seed repeatedly. The witnesses classify possible behaviors of the system.

### Complete finite grids

I allowed all binary replacements of length at most two on a 1 and both possible exit controls. Each control had 14 possible single actions, giving 105 possible sets of one or two actions. The deterministic row below is included in the second row. The last row uses one control with separate rules for empty, odd-length and positive even-length higher words.

| Rule tables | Every path hits 1 | Every start can hit 1, some paths run forever | Some start cannot hit 1 |
| --- | ---: | ---: | ---: |
| 196 deterministic | 78 | 0 | 118 |
| 11,025 allowing two actions | 1,569 | 6,510 | 2,946 |
| 343 using length tests | 45 | 0 | 298 |

Of the 11,025 tables, 3,112 admit nonterminal cycles alone, 249 admit escape alone, and 6,095 admit both. For the 1,569 universally terminating tables I compared the cost matrices and the ordinary integer recursion on both controls and starts through 32. All 100,416 comparisons agreed. I had initially treated one length-based rule as terminating. The check found $4\to8\to4$, which I retained as a counterexample.

I used the established machinery of [repeating heads in pushdown systems](https://archive.model.in.tum.de/um/bibdb/esparza/cav00.pdf) and [weighted path summaries](https://research.cs.wisc.edu/wpis/papers/fsttcs07.invited.pdf). The computation is available as a [solver](extensions/control/model.py), an [independent certificate checker](extensions/control/check.py) and [nine saved examples with grid totals](extensions/control/results.json).

## 2. Binary automatic sets for the shortcut maps

Let $T_{p,1}$ halve even numbers and send an odd number to $(pn+1)/2$. An avoidance certificate is a nonempty set closed under this map and disjoint from 1. Binary automatic means that a finite automaton recognizes the canonical binary expansions of the set.

**Theorem.** Suppose $p$ is an odd prime for which 2 generates the units modulo $p^2$, including $p=3,5$. Every binary automatic avoidance certificate has density zero. Its members enter a finite collection of cycles after a uniformly bounded number of odd steps. Initial or intervening halvings can still be arbitrarily long.

The [proof](extensions/automatic/notes.md) first shows that the indicator on units has equal conditional logarithmic means on sufficiently high prime-power lifts. Forward closure then gives equality with the indicator of the successor outside a density-zero set of units. Descending through the inverse odd branches gives a finite $p$-kernel up to density-zero differences. [Konieczny's Theorem B](https://arxiv.org/pdf/2209.09588) supplies a periodic representative. A nonzero such representative would contain all units up to a density-zero error, but the unit ancestors of 1 meet every binary prefix. A finite automaton meeting every prefix has positive lower density, which gives a contradiction.

There are direct precedents for this obstruction in [the work on automatic invariant sets](https://rstation.ai/problems/collatz/papers/64/v2) and [its extension to the multiplier 5](https://rstation.ai/problems/collatz/papers/66/v2). I did not replay the latter manuscript's computer-assisted proof. The argument in the note uses logarithmic averaging and the asymptotic form of Cobham's theorem.

### Why no single binary automaton suffices for the full basin

For $p=5$ write $o(n)$ for the odd part and $U(x)=o(5x+1)$ on odd inputs. The cycle of odd parts is $C=\{13,33,83\}$. For each fixed $D\ge0$ define

$$
S_D=\{n>0:U^D(o(n))\in C\}.
$$

Each $S_D$ is an infinite binary automatic certificate. They are nested, and for $D\ge1$ the [inverse-branch count](extensions/automatic/notes.md) gives

$$
|S_D\cap[1,X]|=\frac{3(\log_2 X)^{D+1}}{4\cdot 5^{D-1}(D+1)!}
+O_D((\log X)^D).
$$

Every individual binary automatic avoidance certificate has at most polynomial growth in $\log X$ with a fixed exponent, by the uniform bound on odd steps. The sets $S_D$ attain arbitrarily large exponents. Consequently neither the whole basin of $C$ nor the full set of starts avoiding 1 can be binary automatic. The latter is the complement of the set reaching 1, proving the claim at the beginning of this report.

**Consequence for the controlled model.** For either strong or weak termination the controlled rules give a finite reader of the initial word through the Boolean returns and the set of heads that can reach cycles. Regular input tests, subtraction of one and any fixed finite-state preprocessing preserve regularity of the resulting input set. No such reduction of the binary $T_{5,1}$ first-passage problem to this controlled family can be correct on all positive inputs. This is a restriction on the encoding and dynamics, with no implication of undecidability for $T_{5,1}$.

The [automata checks](extensions/automatic/results.json) verified the inclusions $S_D\subseteq S_{D+1}$ for $D=0,1,2,3$ by visiting the full reachable product graphs. The largest contained 9,649 reachable pairs. Removing 83 from the cycle gave a failed transition at 33.

## 3. Independent counters and substitutions

I distinguish a family of words from the rule selecting the next member. In $\mathcal W_1$ the same counter $t$ counts returns in each phase. In $\mathcal W_2$ the blocks have independent nonnegative exponents. A fixed finite union of the latter expressions lies in a bounded language $V_1^*\cdots V_k^*$, even if an external controller selects the exponents arbitrarily.

**Shortcut obstruction.** For positive odd $a,b$, if an orbit of $T_{a,b}$ tends to infinity, the proportion of its odd terms lying in any fixed bounded language tends to zero, in every integer radix. Thus adding independent counters cannot certify a whole escaping shortcut trajectory. In a radix other than a power of two the same result holds for the fraction of all terms.

The reason is that the leading significands of words in a bounded language have only countably many possible limit points. At a fixed lag $k$ after an odd input, the limiting ratio belongs to the finite set $a^h/2^k$ with $1\le h\le k$. For $a>1$ none is an integral power of the radix, even allowing negative exponents. Around each point I can therefore choose a neighborhood with an arbitrarily long minimum gap between late odd visits. I choose the gaps so the sum of their reciprocals is arbitrarily small, then use a finite subcover. Since the odd steps have positive lower density, the same estimate gives zero relative density among them. The case $a=1$ cannot escape. The [full argument](extensions/languages/notes.md) compares this with the perfect-set result in [Section 7 of the earlier manuscript](https://rstation.ai/problems/collatz/papers/66/v2).

**Substitutions.** A fixed iterated substitution with a fixed output morphism, including erasing morphisms, produces exactly the $\mathcal W_1$ descriptions when output length is $O(t)$ and finite entry and phase refinements are allowed. This covers the digit growth of reverse-and-add and fixed positive residue-affine maps. Outside that growth regime a substitution can have quadratically growing words with unboundedly many distinct run lengths. Conversely a two-counter integer example with width of order $\sqrt t$ belongs to $\mathcal W_2$ and has no such substitution description.

**Verification.** Reverse-and-add and residue-affine transitions between fixed $\mathcal W_2$ templates reduce to Presburger conditions on their counters. If a sum of nonzero integer coefficients times radix powers vanishes and the two lowest exponents differ by $d$, then the radix raised to $d$ must divide the coefficient of the lower term. Merging the two terms and recursing gives finitely many systems of linear constraints. In the binary orbit of 22, independently varying the two growing runs on both sides of each of the four edges forces their synchronization on each edge alone. The [script](extensions/languages/main.py) checks 132,496 edges and 262,144 cancellation instances. The proof applies beyond these finite ranges. With unrestricted branching on two zero tests, choosing the successive counters can itself encode a two-counter program, so decidability of a supplied invariant has a narrower scope than decidability of an arbitrary run.

## 4. Short hits in every residue class

The [first construction](reports/progressions.md) fixed $M=Dm$ where $D$ divides a power of the base $b$ and $\gcd(m,b)=1$. It gave a width bound linear in $m$ for finding a nonpalindromic seed in every class that hits in one or two additions. The [new proof](extensions/profinite/notes.md) reduces the dependence to $O_b(\log m\log\log m)$ as $m$ grows. It fills a block with nonadjacent nonzero digits, then uses Fourier inversion to show every residue is represented. The upper bound applies at every larger width.

A consequence is that even if the permitted modulus $M_L$ depends on width, a safe set determined by width and residue requires

$$
\log M_L=\Omega_b(L/\log L)
$$

at its sufficiently large occupied widths. Indeed the exponent needed for $D\mid b^k$ is $O(1+\log M_L)$. If $M_L$ is already at least exponential in $L$ the conclusion holds, and otherwise $\log\log M_L=O(\log L)$ for large moduli. A smaller modulus would force a short hit in every class at that width.

The [sharp cases](extensions/profinite/notes.md) distinguish the length of this construction from the true minimum width. For base two and modulus $2^k$, $k\ge1$, every class has a nonpalindromic hit within two additions at width $L$ exactly when $\lfloor L/2\rfloor\ge\max(k,2)$. For nonadjacent blocks the exact lengths are also known here for $b^d-1$ and $b^d+1$ with $d\ge2$. The separate digit-sum construction gives two-step hits in every class at all sufficiently large widths when the target is a positive single digit. In bases above two the singleton target 1 fails because digit summation preserves residues modulo $b-1$.

The [checks](extensions/profinite/results.json) include 62,400 reverse-and-add seeds and 31,200 digit-sum seeds. Whether the second logarithm can be removed from the general width bound remains open here.

## 5. Changing all the higher digits

I can also allow each rule to transform the entire higher word while replacing the low digit. The transformation reads from the units end, emits one digit per digit, and preserves the zero positions. I require a finite family containing the identity and closed under composition and under continuing from any state reached while reading. Inverses are unnecessary.

For example, in ternary a rule may turn a 2 into a 1 wherever an even number of zeros precedes it in the higher word. Under composition and continuation this requires just four actions, one for each subset of the two parities. The [construction](extensions/control/actions.md) records a pending action at the boundary between the new digits and the old word. Every operation then changes only a finite prefix of the stored word. This preserves the exact stopping time, both termination tests and the distinction between cycling and escape. I checked the [compiler](extensions/control/actions.py) against direct evaluation on 6,561 starts and 55,263 steps and tested separate rules producing a cycle and escape.

The remaining question I would pursue is whether the return argument can survive an infinite family of compositions generated by one carry-producing transducer. Finitely many carry states during one scan do not imply finitely many transformations under iteration.

The results above are mathematical proofs with executable checks. I have not formalized this extension in Lean or established novelty. Neither classical Collatz nor decimal 196 is decided here. To replay the four saved calculations, the additional block-length checks and the independent controlled-rule certificates from this directory, run

~~~text
python -B extensions/verify.py
~~~

The [runner](extensions/verify.py) uses the Python standard library, checks the stored data without changing them and requires assertions enabled. The [first report](first_report.md) and its verification scripts are unchanged.
