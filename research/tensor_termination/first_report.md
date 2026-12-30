# Which digit rules force termination?

First investigation · 28 December 2026

**Fix any base and modulus. Every residue class contains nonpalindromic seeds that reach a palindrome in at most two reverse-and-add steps, at every sufficiently large digit length.** This rules out proving that 196 avoids palindromes by trapping its orbit in a union of classes for a fixed modulus, even if the accepted classes can change with the width. The [construction and proof](reports/progressions.md) give an explicit bound.

The reason for the second step is the last digit. When it equals $b-1$ in base $b$, I choose the leading digit 1 and arrange for a carry in every column. The first output then ends in zero. By spacing the columns with raw sum $b$ between columns with sum $b-1$, I can set the residue of the input while every pair of digits in the new width adds to at most one. The second addition is carry-free. For instance $1019\to10120\to12221$. The [finite checks](experiments/progressions.json) cover 15,840 constructed seeds across bases 2 through 16.

Residue classes do protect some Collatz-type orbits from reaching 1. To see how much information the branch slopes retain, I first compared four maps that differ in one constant. Write $n=4m+r$ and stop at the first visit to 1. For $r=0$ the next value is $m$, for $r=1$ or $3$ it is $m+1$, and for $r=2$ it is $16m+c$.

| $c$ | Result for positive integers | Witness or certificate |
| ---: | --- | --- |
| 11 | Every start reaches 1 | A sum of digit costs strictly decreases |
| 7 | Every avoiding orbit reaches a cycle | $2\to7\to2$ |
| 10 | Every avoiding orbit tends to infinity | $2\to10\to42\to170\to\cdots$ |
| 2 | Both behaviors occur | 2 is fixed and 6 escapes |

The two middle cases have the same counts of each digit in every replacement. Their different behavior comes from the order of two digits. I obtained a complete classification for the family containing these examples and a separate criterion for periodic sets of integers that avoid 1 under the odd-parameter shortcut maps. By [Cobham's theorem](https://research.ibm.com/publications/on-the-base-dependence-of-sets-of-numbers-recognizable-by-finite-automata), these results also distinguish when an infinite avoidance set can be recognized in two multiplicatively independent bases, such as two and ten.

For reverse-and-add, the same polynomial calculation that checks escape for the examples above verifies growing orbits in bases two and six. For decimal 196 it excludes a range of possible orbit descriptions. **The fate of 196 and the classical Collatz conjecture remain open.**

## 1. A classification from the digit rules

In radix $q$, read $x=n-1$ from the units end and replace its first digit $d$ by a fixed word $R_d$. The rule at zero deletes the digit. If $x=qm+d$ this amounts to

$$
F(n)=1+q^{|R_d|}m+v_q(R_d).
$$

Here $v_q$ interprets the first digit of the replacement as the units digit. Put $M_{de}$ equal to the number of copies of $e$ in $R_d$.

**Theorem.** Every input reaches 1 if and only if $M^q=0$. More precisely, a seed reaches 1 if and only if no digit of $n-1$ can reach a cycle in the dependency graph of $M$.

A digit that can reach a cycle always produces another such digit, which cannot disappear when high zeros are trimmed. In the absence of cycles the integer weights $w=\sum_{i=0}^{q-1}M^i\mathbf1$ give a strict decrease, since the digit removed costs one more than its entire replacement. At $c=11$ the only nonempty replacement is $1\mapsto22$ and the four weights are $(1,3,1,1)$. At $c=7$ the replacement is $21$, so the initial 2 disappears to expose 1 again. At $c=10$ it is $12$, so each new 2 remains behind the leading 1, increasing the width.

The [full proof and counting formulas](reports/residue_maps.md) distinguish cycles from escape for every seed and give the minimum dimension of a rational matrix product computing first passage on canonical inputs. This dimension is two or three, depending on whether high-zero trimming changes any single-digit time. I checked the underlying implications from a cost or a closed digit set in [Lean](certificates/Prefix.lean). The classification, counts and minimal dimensions are proved on paper.

**Exact enumeration.** To keep the residue coefficients nonnegative I took $R_{q-1}$ to be a string of copies of $q-1$, possibly empty. At replacement lengths up to two, the $q=2,3,4$ grids contain 1,365 maps, of which 141 terminate universally. Increasing the length bound to three at $q=4$ gives 28,900 maps, including the shorter base-four cases. Of these, 975 terminate universally and 960 of the 975 have an expanding branch. Among the rest, 3,947 admit cycles alone, 16,500 escape alone and 7,478 both. Separate inclusion and exclusion counts agree with the enumeration for every universal and rank-two total. The [computed tables](experiments/results.json) include the finite seed checks and numbers of verified certificates.

## 2. Which shortcut maps have periodic avoidance sets?

Use $T_{a,b}(n)=n/2$ for even $n$ and $(an+b)/2$ for odd $n$, with positive odd $a,b$. I count a hit at time zero. An avoidance certificate is a nonempty forward-invariant set excluding 1. An eventual period $M$ means membership depends only on the residue modulo $M$ above a finite threshold.

**Theorem.** For $b=1$, let $d$ be the largest divisor of $M$ supported on primes dividing $a$. An **infinite** avoidance certificate with eventual period $M$ exists exactly when

$$
1+a\bmod d\notin\langle2\rangle\ \text{in the units modulo }d.
$$

At $d=1$ the test fails. When it succeeds, take the units outside the powers of two modulo $d$. The converse uses the loss of one binary digit on each step. A nonempty periodic tail must contain, after applying sufficiently many steps, a full tail of some class modulo the odd part of $M$. Both branches then act on these classes. When the test fails one can steer the coprime component and fix the component supported on primes dividing $a$ so that the tail contains a power of two, forcing a visit to 1. The [proof](collatz/notes.md) gives the permitted periods, the least one and a corresponding sharp bound for deterministic automata reading binary words from the high end.

For $T_{21,1}$ the least period and minimum deterministic state count for this class are 63. Thirty classes suffice as the accepting set, and the largest closed union avoiding 1 at this period has 36 classes. For $T_{5,1}$ no period works, despite the seven-step cycle below. For $T_{3,1}$ no period works either. Thus absence of this particular certificate cannot establish universal termination. An independent graph on residues agreed with the criterion on all 16,384 pairs of odd $a\le127$ and $1\le M\le256$.

**Individual seeds.** Whenever the criterion succeeds for some period at $b=1$, write the seed as $2^j u$ with $u$ odd. It hits 1 exactly when $u=1$ or $au+1$ is a power of two. In every other case a second odd step puts the orbit in the certified set, because the first odd step makes the result coprime to $d$. This uses the [Franco and Pomerance obstruction](https://math.dartmouth.edu/~carlp/PDF/paper101.pdf). The [seed-specific corollary](collatz/notes.md) shows how to cover the entire finite approach to that set by lifting the modulus. Thus every avoiding seed in these maps admits a periodic certificate of its own.

### Landscape with target 1

The last column counts hits, entries into observed avoiding cycles, and unresolved starts in that order. I used starts 1 through 512 and included step 512. The sample counts do not determine the proof status.

| Map | Proved statement or open question | Witness or ranking | Finite counts |
| --- | --- | --- | ---: |
| $T_{1,1}$ | Universal termination | Strict decrease above 1 | 512 / 0 / 0 |
| $T_{1,b}$ | All enter $[1,b]$. The basin of 1 is exactly the powers of two modulo $b$ | The core acts by inverse doubling | At $b=7$, 220 / 292 / 0 |
| $T_{1,3}$ | Some starts avoid 1 | 3 is fixed | 342 / 170 / 0 |
| $T_{3,3}$ | Some starts avoid 1 | $3\to6\to3$ | 10 / 502 / 0 |
| $T_{5,1}$ | Some starts avoid 1 | $13\to33\to83\to208\to104\to52\to26\to13$ | 57 / 55 / 400 |
| $T_{3,1}$ | Unresolved | Longest observed hit at 91 steps from 327 | 512 / 0 / 0 |
| $T_{7,1}$ and $T_{9,1}$ | Unresolved here | No witness from this scan | 33 / 0 / 479 each |
| Even halving and odd tripling | Noncyclic escape | $3\mapsto9\mapsto27\mapsto\cdots$ | Exact orbit $3^{t+1}$ |

For every $b>1$ the multiples of $b$ form an avoiding set. This covers 35 of the [40 shortcut maps](collatz/results.json). The projection onto multiples of $b$ commutes with the raw update exactly when $\gcd(a,b)=1$. With a common factor the sector still traps its members, but other inputs can enter. A parity projector fails to commute already at $2\mapsto1$.

### Three descriptions and their checks

1. **Affine branches.** On $(n,1)^T$ use top rows $(1/2,0)$ and $(a/2,b/2)$ above $(0,1)$. A length-$k$ product gives $(An+B)/2^k$ with $A=a^h$ for $h$ odd decisions. Exactly one residue $n\equiv-B A^{-1}\pmod {2^k}$ realizes that word. A cycle also requires $(2^k-A)n=B$, positivity and avoidance at every phase. The [script](collatz/main.py) checks every length-ten word on two lifts for all 40 maps.
2. **Local digits.** In binary, parity selects $(s,c_0)=(1,0)$ or $(a,b)$. Each nonzero tensor entry satisfies $s x_i+c_i=y_i+2c_{i+1}$. Discard the zero low bit and flush the carry. The internal dimension is at most $\max(a,b)+2$ with separate boundaries. All 163,840 comparisons with direct arithmetic agreed.
3. **Killed evolution.** On finitely supported vectors indexed by $n>1$, send $|n\rangle$ to $|T(n)\rangle$ or to zero if the target is reached. Universal termination is equivalent to local nilpotence, because each vector has finite support. A uniform exponent is impossible even for $T_{1,1}$ on powers of two. Keeping only $2,\ldots,512$ for $T_{3,1}$ certifies 263 hits and leaves 248 exits unresolved. The time-limited scan above follows these exits and finds hits for all of them.

I also implemented the [eleven mixed-radix rules](arithmetic/rewriting.py) for $T_{3,1}$. A leading slash supplies 1, binary letters append 0 or 1, and ternary letters append their ternary digit. A final binary zero is deleted, while a final binary one becomes a ternary two. Both implement the shortcut. The nine auxiliary rules preserve value and decrease lexicographically the number of ternary symbols and the number of binary-before-ternary pairs. With no auxiliary step possible the body is binary, so a nonempty body admits a dynamic step. Hence every infinite canonical rewrite path would contain infinitely many arithmetic updates. Conversely a nonterminating trajectory supplies such a path by normalizing after each update.

The mixed-word check covered 7,421 edges on 3,906 canonical strings and all binary starts through 4,096, including the stop at 1. Extending the equivalence to all strings requires the well-typed reduction in [Yolcu, Aaronson and Heule, Lemma 3.16 and Theorem 3.17](https://arxiv.org/pdf/2105.14697). Relative termination of the dynamic rules allows only finitely many dynamic steps on any path. Here the auxiliary subsystem itself terminates, making the combination sufficient. Removing a single rule by a relative proof need not settle the others. Their obstruction to natural matrix interpretations concerns the unary system. I have not synthesized a full interpretation for the mixed system.

## 3. Reverse-and-add

I use canonical positive inputs in base $b$ and stop on any palindrome, including the seed. With the units digit first, $J$ reverses the word, $s=(I+J)d$, and the two copies of a mirrored digit share the same input. The column rule is $s_i+c_i=y_i+bc_{i+1}$, with $c_0=0$ and bit carries. A final carry appends 1. The [folded network and diagram](reverse_add/notes.md) contract from both ends with four possible carry pairs.

**Same-width lemma.** If the output is a palindrome, subtract the equations for opposite columns to get

$$
c_i-c_{L-1-i}=b(c_{i+1}-c_{L-i}).
$$

The left side has absolute value at most one. Both differences vanish. The two resulting reflection identities and $c_0=c_L=0$ force all carries to be zero, successively from the ends. Conversely without carries the output is the symmetric raw sum.

**Overflow.** With the reversal shifted to width $L+1$, for $b\ge3$ the exact alternative is that every raw sum belongs to $\{0,b+1\}$ and the outer one equals $b+1$. Thus $29+92=121$. Binary requires a different test, as $110_2+011_2=1001_2$ shows. Reading pair sums from outside inward with one final test for the center, the one-step predicate has minimum deterministic state count four for $b\ge3$ and eight for binary. Its minimum rational matrix dimension is three and six, respectively. The [proof](reverse_add/notes.md) gives distinguishing suffixes and full-rank minors.

**Reproduction.** For bases 2 through 12, lengths at most five and at most 20,000 positive seeds per base, all 129,001 comparisons agreed. The 71,657 unchanged widths produced 32,176 palindromes. The 57,344 overflows produced 730. Additional [control runs](reverse_add/results.json) include bases through 16, decimal 89 with a first hit after 24 steps, and a delayed decimal hit at 293.

**Binary 22.** The first four steps give $10110\to100011\to1010100\to1101001\to10110100$. The last word enters a four-phase family in which two runs grow by one digit per return. Two phases end in zero and the other two start with 11 and end with 01. The [word identities](reverse_add/notes.md) prove that no phase can hit a palindrome for any run length.

**Decimal 196.** The initial values are $196,887,1675,7436,13783,52514,94039,187088$. At time 2,115 the orbit has 882 digits after 879 overflows. The complete first carry word is already insufficient for a closed exclusion argument. The seed 194 matches 196 on width, carry word, final pair-reader state, center digit and number of unequal output pairs, yet $194\to685\to1271\to2992$. Any invariant based only on those features and containing 196 would contain a palindrome.

## 4. Which part of the argument transfers?

The [shared certificate](reports/certificates.md) evaluates a word with fixed blocks and repeated blocks $U^t$ as a product of two by two matrices over $\mathbb Q[z]$, where $z=B^t$ in radix $B$. Each phase transition becomes a polynomial identity. A finite integer-root test excludes the terminal value at every phase. The [checker](certificates/blocks.py) verifies the binary family, the three shortcut cycles and the escape examples. I also reconstructed all twelve phases for each of six seeds from [Hughes's two base-six families](https://hexagonmath.org/pdf/2612.02859v1), independently verifying the two published avoidance claims.

For the digit replacements every avoiding orbit eventually admits such a description. For odd-parameter shortcut maps any such description forces the orbit into an integer cycle, because each phase has eventually periodic parity and the parity words determine arbitrarily many low bits of the input. This excludes noncyclic shortcut escape proofs of this form.

For decimal 196 any such description requires an even phase count, by reducing the affine digit sum modulo 9. Moreover the width difference $L_{i+p}-L_i$ would have to be constant from entry onward. It changes for **every** $1\le p\le1024$ between $i=1024$ and $i=1050$. This rules out that entire range of periods for entries through time 1,024, regardless of the number of repeated blocks. No palindrome appeared through step 3,072. Neither exclusion decides what happens later.

## 5. Magic matrices as a calibration

Write $M=(s/n)uu^T+A$ with $u$ all ones. The row and column constraints restrict $A$ to $u^\perp\otimes u^\perp$. For $n\ge3$ the two diagonal traces are independent there, giving dimension $n^2-2n-1$. A mask is constant over the fixed-sum class exactly when it annihilates this residual space, by taking differences. Projection to a sign sector commutes with the constraint projection when the group preserves the space.

For Dürer's square the line sum is 34 and $M+JMJ=17uu^T$. The centered residual anticommutes with $J$ and has rank two. The spectrum is $\{34,8,-8,0\}$. Among 1,820 four-cell masks the forced counts are **14** for ordinary magic constraints, **28** for opposite-pair constraints and **52** for both. The particular square gives **86** numerical matches. The first nonzero derivative of the determinant of the entrywise exponential is 55,296 at degree four.

The [all-order proofs and enumeration](magic/notes.md) give $2n+2$ forced weight-$n$ masks for ordinary magic constraints when $n\ge3$ and $n\ne4$. Adding central complementation gives

$$
\binom{\lfloor n^2/2\rfloor}{\lfloor n/2\rfloor}
+4\lfloor n/2\rfloor+16\,\mathbf1_{n=4}.
$$

Among 880 normal squares up to dihedral symmetry, residual dimension four can give 44 or 52 masks. A dimension by itself loses the placement of the allowed directions. The analogous distinction in the dynamical problem is between a canceled feature difference and an actual cycle. A ranking restricted to features that identify 3 and 2 fails even on the terminating path $3\to2\to1$.

## 6. Prior work, open checks and next hypotheses

I found direct precedents for the carry criterion, the binary proof, the sufficient shortcut obstruction and the matrix representation of automata. I make no claim of priority for the other results.

* [Hill, Lettington and Schmidt](https://arxiv.org/abs/1605.08629) develop the symmetry decomposition. The 880-square check reproduces the alternating degree counts of [Takemura's preprint](https://arxiv.org/abs/2601.06131). I could not reconcile [Gaspalou's ten types](https://www.gaspalou.fr/magic-squares/transformation.htm) with conjugation of the 25 pairings by the [specified order-32 group](https://www.gaspalou.fr/magic-squares/order-4.htm). I obtain six, with a second count by Burnside's lemma. The subgroup generated by the dihedral group and 2143 gives ten.
* [Ando's manuscript](https://github.com/nkc-daiki/196-carry-asymmetry/blob/main/paper.tex) gives the $b\ge3$ test, and the [existing Lean file](../../formal/Continuum/Criterion.lean) covers decimal. [Trigg](https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf) and [Gaudin](https://zenodo.org/records/24161949) supply binary precedents. The Brockhaus text linked from [OEIS A058042](https://oeis.org/A058042) was inaccessible. The binary induction here is self-contained. The [earlier study of 196 in this repository](../TENSOR_REPRESENTATIONS.md) already separates spatial contraction from temporal composition. The small ranks here are for a one-step predicate, a different quantity from the [manuscripts' endpoint ranks](../../site/manuscripts/paper-02.pdf).
* [Franco and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper101.pdf) give the sufficient Wieferich-number obstruction. The fixed-period theorem above asks the converse within a restricted class of invariant sets. The classical [parity conjugacy](https://websites.umich.edu/lagarias/doc/bernstein.pdf) and [Tao's logarithmic-density theorem](https://arxiv.org/abs/1909.03562) do not settle individual positive orbits. [Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) establish undecidability for the general family, which limits the scope of any proposed decision procedure.
* [Crosswhite and Bacon](https://arxiv.org/abs/0708.1221) give the connection between automata and matrix products. [Gebhardt and Waldmann](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3770) study weighted automata for termination. Natural and max-plus interpretations use different operations, but a proof in either case needs a well-founded order and monotonicity in every required context. For the digit costs a common nonzero tail contributes equally on both sides of the inequality. The first-passage formula accounts separately for trimming high zeros. The [pushdown literature](https://archive.model.in.tum.de/um/bibdb/esparza/cav00.pdf) already studies return of a stack head with a growing suffix. I did not run a general solver search or train a classifier.

**Two hypotheses to test next.**

1. For $T_{21,1}$ a binary recognizer with fewer than 63 states may certify an infinite avoidance set once the restriction to eventual periodicity in the integers is removed. A candidate must pass exact language inclusion against the update and exclude 1. The seven-cycle of $T_{5,1}$ together with every repeated doubling of its elements gives a control for this change of class.
2. The width required to find a short reverse-and-add trajectory in every class may grow only logarithmically with the modulus for each fixed base. The present bound is linear in its part coprime to the base. To test the proposed improvement, I would vary both digits in a mirror pair while keeping the same raw sum and measure how many new residues each pair can supply. Moduli dividing a small power of the base minus one would test the cases where many increments coincide.

For a paper I would pair the two-step theorem with the least-period theorem, then give the digit replacement classification and its exact first-passage ranks, using the shared checker to end with the difference between cyclic and growing witnesses. I would keep the magic enumeration as a separate note.

## Reproduction

Run the following from the directory containing this report, with Python 3.11 or later and assertions enabled. All computations use the standard library and exact arithmetic. No downloads or random choices are required.

~~~text
python -B run.py --all --check
~~~

This replays the five saved JSON files. Omitting the check flag regenerates them. To repeat the separate proof check with Lean 4.34.0 and the toolchain installed, run

~~~text
lean +leanprover/lean4:v4.34.0 certificates/Prefix.lean
~~~

The three checked declarations use only the standard axioms reported by Lean. The proof file does not certify the Python computations or the entire report.
