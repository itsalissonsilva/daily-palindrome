# Termination, first passage and escape for digit replacements

I wanted a family in which an expanding branch could occur on either side of the termination question, so I fixed all four slopes in the following example and varied one constant. For positive $n=4m+r$ define

$$
F_c(n)=
\begin{cases}
m & r=0,\\
m+1 & r=1,3,\\
16m+c & r=2.
\end{cases}
$$

I stop on reaching 1, including at time zero. The branch at residue 2 has slope 4 in $n$.

| $c$ | Behavior outside the target | Witness or certificate |
| ---: | --- | --- |
| 11 | Every start reaches 1 | The digit weights on $n-1$ are $(1,3,1,1)$ |
| 7 | Cycles, no escape | $2\to7\to2$ |
| 10 | Escape, no cycle | $2\to10\to42\to170\to\cdots$ |
| 2 | Cycles and escape | 2 is fixed, while $6\to18\to66\to258\to\cdots$ |

Here escape means tending to infinity. The last three rows refer to the possible behaviors of orbits that never hit 1. I prove the exclusions as well as the examples below.

## A family with an exact decision procedure

Write $x=n-1$ as a word with the least significant digit first in base $q\ge2$. Use the empty word for zero. Each digit $d$ has one replacement word $R_d$, possibly empty. I require $R_0$ empty. One step replaces the first digit by its word, leaving the remaining digits in their original order. Afterward discard high zeros. In arithmetic, for $x=qm+d$,

$$
F(1+x)=1+q^{k_d}m+v_q(R_d),\qquad
k_d=|R_d|,\qquad v_q(s)=\sum_{i=0}^{|s|-1}s_i q^i.
$$

This maps positive integers to positive integers and fixes 1. In the usual coefficients $F(qm+r)=\alpha_r m+\beta_r$, use $(q^{k_d},1+v_q(R_d))$ for $r=d+1<q$. For $r=0$ take $d=q-1$ and subtract $q^{k_d}$ from the second coefficient. To keep every $\beta_r$ nonnegative in the experiments, I restrict $R_{q-1}$ to copies of $q-1$, including zero copies. The mathematical analysis allows the other choices too, since the quotient at residue zero is at least one.

The transition can be read as a transducer that emits $R_d$ once and copies the rest. On a canonical input, if the tail is empty it has to trim $R_d$ instead. A one-symbol lookahead or an end marker suffices. The stored first digit gives at most $q$ pending choices, plus start and copy modes, with word outputs on transitions. A single-symbol output alphabet with no silent moves would require a different encoding.

**Theorem 1.** Form the $q$ by $q$ matrix $M_{de}$ counting occurrences of $e$ in $R_d$. Each of the following conditions implies the other three.

1. Every positive input reaches 1.
2. The dependency graph $d\to e$ when $M_{de}>0$ is acyclic.
3. $M^q=0$ over the integers.
4. There is a vector of positive integer digit costs $w$ with $Mw<w$ componentwise.

More generally, call a digit bad if it can reach a directed cycle, including a cycle containing itself. An input reaches 1 exactly when the expansion of $n-1$ contains no bad digit.

**Proof.** A length-$q$ walk on $q$ vertices repeats a vertex, and any cycle allows a walk of length $q$. Matrix powers count walks with multiplicities, proving the equivalence of 2 and 3. In the acyclic case

$$
w=(I+M+\cdots+M^{q-1})\mathbf 1,\qquad w=\mathbf1+Mw.
$$

The sum of digit costs drops by one at a replacement before trimming, and further trimming can only reduce it. Any costs in 4 likewise give strict descent in the natural numbers. This proves termination. For a single input containing only good digits, apply the same argument to the closed subgraph on good digits.

Every bad digit produces at least one bad digit. A bad digit elsewhere in the word survives the replacement of the first digit. Since 0 is good, trimming can never remove the last bad digit. Thus the presence of a bad digit is an inductive invariant disjoint from zero. In particular $n=1+d$ for any bad digit $d$ disproves universal termination. This completes the proof.

The cost here is the least positive integer vector satisfying the strict inequalities. Any other such vector dominates $\mathbf1+Mw'$ with $w'$ that other vector, and iterating gives the displayed lower bound. The graph also supplies a dual obstruction. Summing $w_d-\sum_e M_{de}w_e\ge1$ around a simple directed cycle cancels the cycle terms and leaves a nonpositive left side. This failure of an additive ranking has an actual avoiding orbit because the bad digits persist. That extra implication uses the replacement rule.

[Prefix.lean](../certificates/Prefix.lean) checks the value of concatenation and the two implications used by certificates, for arbitrary lists with the low digit first. It proves zero value at the initial cost bound under strict descent and positive value at every time under a closed set of positive digits. These statements keep high padding. Appending high zeros does not change a value, and applying a rule to a padded nonzero input gives the same value as applying it to the canonical input. At zero, $R_0$ empty keeps the value zero. The graph construction, rank and counting arguments below are mathematical proofs outside that file.

## Exact first passage and minimal dimension

Restrict to good digits. The cost $w_d$ is the time needed to remove $d$ in front of a nonzero tail. The tail protects every intermediate high zero from trimming. Put $h_d$ equal to the time for the single nonzero digit $d$ without such a tail. Trim high zeros from $R_d$ to get $s$. If $s$ is empty then $h_d=1$, otherwise

$$
h_d=1+\sum_{i<|s|-1} w_{s_i}+h_{s_{|s|-1}}.
$$

These formulas follow by induction on the dependency graph. The first passage time $\tau$ of any nonempty canonical good word $u d$ with last digit $d$ is therefore $\sum_{e\text{ in }u}w_e+h_d$, counting each occurrence. Set $\tau(\varepsilon)=0$.

**Theorem 2.** For a universally terminating map the least dimension over the rationals of a stationary linear representation $\lambda A_{d_1}\cdots A_{d_j}\gamma$ of $\tau$ on canonical words, including the empty word, is two if every nonzero $d$ has $h_d=w_d$ and three otherwise. No behavior on invalid words is prescribed.

**Proof.** Start with row $(1,0,0)$. A digit $d$ updates $(1,S,T)$ to $(1,S+w_d,S+h_d)$. This is right multiplication by a fixed three by three matrix. For $d=0$ the third coordinate can be arbitrary because no nonempty canonical word ends with 0. The final third coordinate gives $\tau$. If $h=w$ on nonzero digits the second coordinate alone, with the constant coordinate, suffices.

For any digit $d\ne0$, the matrix $[\tau(uv)]$ with rows and columns indexed by $\varepsilon,d,dd$ factors through the representation space. Its determinant is $(h_d-w_d)w_d^2$, and its upper left two by two minor is $-h_d^2$. These give the two lower bounds. If instead all invalid words must have output zero, setting the last coordinate to zero upon reading 0 suffices. Rows $\varepsilon,d,d0$ and columns $\varepsilon,d,dd$ give determinant $h_dw_d(w_d+1)$, so three dimensions are then necessary in every case.

## What digit counts lose

**Theorem 3.** Every nonterminating orbit in this family eventually repeats a finite list of phases, each with a fixed block inserted once more per return. Consequently it is eventually periodic as an integer sequence or tends to infinity. Both behaviors have finite witnesses.

**Proof.** Process the good prefix up to the first bad digit. For a bad digit $d$ write $R_d=U_d\,s(d)\,V_d$ with $s(d)$ its first bad child. The good prefix $U_d$ disappears after exactly $\sum_{i\text{ in }U_d}w_i$ further steps because the bad child is nonzero. This defines a total function $s$ on finitely many bad digits. After finitely many visits it repeats a cycle. Choose its head $d$.

In one full circuit, starting with $d\,Z$, the word becomes $d\,V\,Z$, where $V$ is the concatenation of the suffixes $V_i$ in reverse visit order. This calculation can keep high zero padding. Before each intermediate step in the next circuit the word has the form $P_j V^t Z$ for a fixed nonempty prefix $P_j$ containing a bad digit. Here $t$ counts complete circuits. Neither the schedule nor the prefixes depend on $Z$.

* Empty $V$ gives an integer cycle.
* If $V$ contains a nonzero digit, every phase tends to infinity as the repetitions grow, even with empty $Z$.
* If $V$ is nonempty and all zero, a nonzero tail $Z$ gives escape and an empty or all-zero tail gives an integer cycle. For existence, use $Z=1$ or the empty word at the chosen head.

Changing the head rotates the concatenation and preserves the three cases. Taking the union over recurrent components proves the classification. The low-first replacements for digit 1 in the opening table are $22,21,12,10$ respectively. All other digits disappear. In particular $21$ and $12$ have identical $M$ but opposite answers to the escape question. The first bad child and its suffix recover exactly the missing information.

## Counting maps independently of the orbit tests

In the nonnegative grid let $K$ bound every replacement length. There are $(K+1)(1+q+\cdots+q^K)^{q-2}$ maps. Universal termination forces $R_{q-1}$ empty. Treat 0 and $q-1$ as settled digits with no outgoing edges. Let $C(s,z)$ count the acyclic completions on $s$ remaining digits with $z$ settled ones. Acyclicity requires at least one of the $s$ digits to use only settled digits. Inclusion and exclusion on these choices gives $C(0,z)=1$ and

$$
C(s,z)=\sum_{j=1}^s(-1)^{j+1}\binom sj P_K(z)^j C(s-j,z+j),
\qquad P_K(z)=\sum_{\ell=0}^K z^\ell .
$$

The universal count is $C(q-2,2)$. To count only dimension two, disallow a high zero on every nonempty replacement. This is necessary because trimming lowers $h_d$ strictly below $w_d$ at that digit. It suffices by induction in the acyclic graph. The digit 0 is always settled, so the new choice count is $1+(z-1)\sum_{\ell=0}^{K-1}z^\ell=z^K$.

| $q$ | $K$ | All maps | Universal | Universal with expansion | Cycle only | Escape only | Both | Dimensions 2 and 3 among universal maps |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 3 | 1 | 0 | 1 | 1 | 0 | 1 and 0 |
| 3 | 2 | 39 | 7 | 4 | 13 | 12 | 7 | 4 and 3 |
| 4 | 2 | 1,323 | 133 | 118 | 373 | 435 | 382 | 56 and 77 |
| 4 | 3 | 28,900 | 975 | 960 | 3,947 | 16,500 | 7,478 | 368 and 607 |

The final row includes the preceding base-four row. I increased the length bound to test the counting recurrence and the distinction between the two ranks. The [enumerator](../experiments/prefix.py) checks every map by graph analysis, verifies each generated cycle or escape witness independently with the [block checker](../certificates/blocks.py), and compares the time formula or the bad-digit invariant with direct arithmetic on starts 1 through 64. The [data](../experiments/results.json) separate the finite seed checks from the classification.

**Scope and literature.** The first-symbol operation is a deterministic pushdown system with a single control state. Repeating heads and stack growth are established methods in [Esparza, Hansel, Rossmanith and Schwoon](https://archive.model.in.tum.de/um/bibdb/esparza/cav00.pdf) and [Schwoon, §3.6 and following](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/schwoon-phd02.pdf). The rank argument uses the usual prefix and suffix factorization of a weighted automaton. I have not established priority for these specializations to integer maps. The shortcut odd multiplier generally propagates carries through the remaining digits, so the proof does not cover that family.
