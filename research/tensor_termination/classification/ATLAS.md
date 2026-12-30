# Classification atlas

[Certificate matrix](CERTIFICATE_HIERARCHY.md) · [Replay](check.py)

Unless noted, $h$ is the log growth rate of the canonical low-first endpoint Hankel rank at time $t$, over any field. The two exponents agree for full and killed graphs when both are given by a single formula in the [rank theorems](TEMPORAL_COMPLEXITY.md). Every entry is a proved statement within the indicated model, except where explicitly marked open. A witness at one seed does not decide other seeds. A question mark means no value or construction is supplied here. Dimension refers to a specified representation, since letter costs, weighted coordinates and DFA states are different units.

## 1. Local and controlled dynamics

For unchanged-suffix rows $P$ counts controls, $S$ nonempty summary types and $q$ digits. The return masks have $Pq(S+1)$ heads, each with $P$ possible exits. Ordinary A0 can instead use a $q$ by $q$ multiset matrix. Input is the word for $n-1$ with empty target.

| System | Model and decision | Dynamics and witness | Rank or certificate | Endpoint growth |
| --- | --- | --- | --- | --- |
| Pop every digit | A0, all starts decidable | Universal, time is length | Additive unit, scalar natural dimension 1 | $\Theta(q^t)$, $h=\log q$ |
| Pop only on unary words, other words terminal, full map pops everywhere | A0 transition with regular stop | All terminate, immediate outside unary domain | Length upper rank | Killed $\Theta(t+1)$, full $h=\log q$ |
| $1\to22$, others pop, $q\ge3$ | A0 | Universal, expanding branch | Cost 3 for 1, unit for other digits | $h=\log q$ |
| $1\to1^k$, others pop | A0, $k\ge1$ | 1 in the encoded word persists, fixed for $k=1$, escape for $k>1$ | Contains a 1, two-state safety on valid words | $h=\max(1,k-1)\log q$ |
| Identity | A1 | Every nonempty word fixed | Nonempty language, two states including empty | Bounded, $h=0$ |
| Alternating two-control expansion | A1, [rules](CERTIFICATE_HIERARCHY.md) | Universal, at most three steps per letter | No global additive letter cost, max-plus at most 3 | $h=\log 2$ by the one-step self-return on 1 in $B$ |
| Pop if no 00, otherwise freeze | Binary A2 | No 00 terminates, remaining starts fixed | Three-state validity test for 00 on canonical words | $h=\log((1+\sqrt5)/2)$ |
| Deterministic table | A2, decidable | Termination, cycle or positive-speed escape per input | At most $PS+1$ for exact time under universal termination, sharp across radices | $h=\max(H_-,H_+)$ |
| Branching table | A2, both quantifiers decidable | [Speed intervals](GROWTH.md), zero-speed escape and recurrence possible | Same time bound in dimension, regular safety, repeated-block witnesses | General field exponent of existential graph open here |
| Erase zeros, expand 2s, reset suffix | A3 finite closure, [program](check.py) | All starts terminate | Expanded return matrices, original dimension minimum unknown | No general synchronized graph bound for variable output length |
| Pop then increment the remaining payload | A3 infinite order with delimiter | Universal by length | Unit cost, quotient forgets bits | Exact $h$ uncomputed |
| Mandatory idempotent binary transducer | A3 and A4s with regular guards on legal operations | Seeded halting $\Sigma^0_1$-complete, universal $\Pi^0_2$-complete | No effective complete universal test | On bounded-offset synchronized implementations at most exponential |
| [Identity and one Mealy involution](INVOLUTION.md) | A3, regular guards, sequential group of order two | Same halting bounds, existence of escape $\Sigma^0_2$-complete | Whole-action group size does not suffice | At most exponential for synchronized implementations |
| Identity and reversal | A3 and A5, no regular tests required | Same hardness, existence of escape $\Sigma^0_2$-complete | No effective complete universal test | Ordinary reversal itself has infinite one-step rank |
| Two zero-tested counters | A6, unary A4s encoding | Same termination hardness | No effective complete universal test | At most exponential on deterministic synchronous implementations |

For the no-00 example, arbitrarily long prefixes avoiding 00 have Fibonacci counts. Choose return prefixes of ones over the whole admissible suffix language for the lower bound. A returning head must have a higher word avoiding 00, so the [entropy formula](TEMPORAL_COMPLEXITY.md) gives the matching upper bound. For ordinary reversal, paired halves of length $m$ over two nonzero symbols with one fixed input half give an identity minor of size $2^m$.

## 2. Whole-word arithmetic

The shortcut results refer to positive inputs and target 1. The [affine branch analysis](COLLATZ_CLASSIFICATION.md) gives the leading terms as well as the exponents. The $a>1$ obstruction is to a fixed library of tail actions up to binary shifts and additive offsets. It does not exclude every change of representation.

| Map | Structure and return data | Stopping and survival | Rank or dimension | Temporal rank |
| --- | --- | --- | --- | --- |
| $n\mapsto n+c$, $c>0$ | A4s, finite carry per fixed map | With zero target each positive start escapes | Positive inputs regular | $\Theta(\log(t+2))$, $h=0$ |
| $n\mapsto an+b$, $a\ge2$, $b\ge0$ | A4s, includes pure multiplication | Positive starts escape from zero target | Same positive test | $\Theta(a^t)$, $h=\log a$ |
| $T_{1,1}$ | Pop with at most two carry states | Universal | Binary additive cost, natural dimension 1 | $(1+1/q)2^t+O(t+1)$ |
| $T_{1,b}$, odd $b>1$ | At most $b+1$ carries and a finite core | Hit iff residue is a power of 2 modulo $b$, fixed point $b$ | Residue reader in high-first order at most $b$ states on positive words | Same leading term |
| $T_{3,1}$ | A4s, $k+1$ tail functions at depth $k$ | Classical question open, binary automatic avoidance requires eventual cycling | No known universal rank here | $\sim3^{t+1}/2$, $h=\log3$ |
| $T_{5,1}$ | A4s, same obstruction | Cycle through 13, full hit set not binary regular, general seed decision open here | Regular bounded-odd-depth certificates, no infinite eventual period | $\sim5^{t+1}/4$, $h=\log5$ |
| $T_{21,1}$ | A4s, same obstruction | Hit decidable by odd part, avoiding sector modulo 63 | At most 63 residue states for the sector, no global rank | $\sim21^{t+1}/20$, $h=\log21$ |
| Two consecutive counters with overflow | Synchronized A4s, [rules](CERTIFICATE_HIERARCHY.md) | Universal, some times $2^m+2^{2^m}$ | Lexicographic proof, no fixed natural or max-plus scalar reader | At most exponential, exact $h$ open here |
| Growing equal blocks | A4s, [marked comparison](CERTIFICATE_HIERARCHY.md) | Specified seed escapes at width $\Theta(\sqrt t)$ | Two counters suffice, no regular or finite linear support | At most exponential, exact $h$ open here |

## 3. Reverse-and-add

Use the [folded convention and certificates](REVERSE_ADD_CLASSIFICATION.md). Raw one-step rank is infinite on ordinary digits. Lossless folding gives a synchronized verification graph and a regular palindrome test. Mirror sums lose the current digit splitting. For the bounds write $\rho>1$ for the positive root of $\rho^8=\rho^7+3\rho+2$, $\eta>1$ for $\eta^{10}=\eta^7+1$, and $\rho_j>1$ for $\rho_j^j=\rho_j^{j-1}+1$.

| System | Dynamics and decision scope | Certificates | Folded exponent |
| --- | --- | --- | --- |
| Binary, seed 22 and six-tile language | Verified escape, four phases | Regular on pairs, no regular invariant on ordinary digits through 22 | $\ge\log(\rho)/4$ |
| Padded ternary modulo $3^L$ across widths | Fixed-width runs decidable, no numerical escape at fixed width | Protected transport for arbitrary finite horizons | $\ge\log(\eta)/8$ |
| Decimal, including 196 | Seed 196 unresolved | Sum DFA through 196 needs at least 44 states to exclude palindrome representatives, 39 to exclude carry-free rows | $\ge\log(\rho_8)/2$ for the map |
| Hexadecimal | Arbitrarily long protected finite histories | Verified exterior and tile joins | $\ge\log(\rho_{11})/2$ |
| Padded column addition without carries | Palindrome by one step | Immediate stopping proof | Full $h=0$, killed eventually zero |

The folded lower bounds refer to the map over all starts. The [binary and ternary replay](reverse_add/check.py) and saved [44-state](reverse_add/clique.json) and [39-state](reverse_add/positive.json) conflicts check the finite ingredients.

## 4. Negative controls

* **Local rank.** Flatten a deterministic replacement table by input digit versus exact emitted word. With zero popping, $1\to0$ and $1\to1$ give two distinct unit rows each, hence rank two in both cases. Only the first table terminates universally.
* **Dependency spectrum.** With 2 popping, $1\to21$ cycles from 1 and $1\to12$ escapes. Their digit incidence matrices coincide.
* **Temporal exponent.** Binary deletion and the two-control switch both have $h=\log 2$. Only deletion admits the global letter cost defined above. Identity and addition also share exponent zero, with bounded and unbounded ranks respectively.
* **Termination versus transport.** Pure deletion has an exact scalar cost and exponential endpoint rank. The ternary padded example has exponential rank with no width growth at all.
* **Encoding.** The same binary seed admits a folded regular certificate and no raw one. Classical shortcut exponents differ under a time-dependent alignment.
* **Decidability.** A letterwise idempotent belongs to the finite residual theorem when canonicality is preserved. A gated idempotent delay can simulate a queue. The distinction lies in residual composition.

The [source guide](LITERATURE.md) separates established methods and derivations in this investigation. All finite checks can be repeated via the [runner](check.py).
