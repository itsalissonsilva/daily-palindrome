# A contracting cyclic group suffices for universal computation

**Theorem.** A deterministic system reading low digits first can simulate two counters with zero tests using a single fixed invertible Mealy transformation $g$ applied to the older suffix on every step. The rule reads one head digit, writes at most two digits and uses finite control and fixed regular tests. The closure of the action under sections and composition is infinite cyclic, with ball size $2r+1$ and contracting nucleus of size three. Binary digits suffice with guards. A ternary recoding preserves canonicality on all canonical suffixes.

The action is addition in base $-2$ on a fixed-width field. The arithmetic configurations themselves are ordinary nonnegative radix words. I first give the version with the usual binary odometer and both directions available, since it explains why a single moving digit can store two counters.

## 1. Ordinary addition and subtraction

In the protected version use symbols 0 and 1 for data and 2 for a delimiter. Let $a$ add one modulo $2^L$ to the first $L$ bits up to the first delimiter or the end, and leave the rest unchanged. The rule on $dZ$ emits $u t(Z)$ with $t$ chosen from $1,a,a^{-1}$, where 1 denotes the identity action. The word

$$
0\,\underbrace{0^i 1 0^j}_{L=i+j+1}\,2
$$

has an initial head guard 0 and represents counters $(i,j)$. Test the displayed syntax and whether either run is empty by regular languages. In each conditional decrement return unchanged on zero and take the failure branch.

* Increment $i$ by inserting a low zero after the guard. To decrement positive $i$ delete the guard, leaving a zero as the next guard.
* Increment $j$ by inserting a low zero, then subtracting one repeatedly on the field until the next word with a single 1. The field starts at $2^{i+1}$ and reaches $2^i$ after $2^i$ subtractions.
* Decrement positive $j$ by adding one until the next word with a single 1. This moves from $2^i$ to $2^{i+1}$ in $2^i$ additions. Now delete the guard as above.

Every scan performs at least one step before testing the stopping mask. A unit update rewrites the guard as 0 and acts on the suffix. The other updates use the identity. The only unbounded instruction loop is a scan on a finite cyclic field of fixed width.

## 2. A single mandatory generator

Define $g$ and its inverse on finite words by

$$
\begin{aligned}
g(0Z)&=1Z,&g(1Z)&=0g^{-1}(Z),\\
g^{-1}(0Z)&=1g(Z),&g^{-1}(1Z)&=0Z.
\end{aligned}
$$

Both fix the empty word and any word beginning with 2. Only $g$ is supplied to the rule table. For a length-$L$ field let $V(x)=\sum_{k<L}x_k(-2)^k$. The recursion adds one modulo $2^L$ to $V$. The values of the $2^L$ fields are distinct modulo $2^L$, by comparing two fields at their first differing bit. They form an interval of consecutive integers, since complementing the odd positions converts $V$ into ordinary binary value minus the sum of the odd place weights $2^k$.

Each row below gives a fixed sequence of prefix outputs. Each output consumes one head and applies $g$ to the entire remaining suffix. Use distinct intermediate control labels.

| Operation | Input | Prefix outputs in order | Result |
| --- | --- | --- | --- |
| No change | $0Z$ | $01,\varepsilon$ | $0Z$ |
| Add one | $0Z$ | $0$ | $0g(Z)$ |
| Subtract one | $0Z$ | $01,0,0,\varepsilon$ | $0g^{-1}(Z)$ |
| Insert low zero | $0Z$ | $01,0$ | $00Z$ |
| Delete low zero | $00Z$ | $\varepsilon,01,\varepsilon$ | $0Z$ |

For example, subtraction first produces $01g(Z)$, then $00Z$, then $01Z$, then $0g^{-1}(Z)$. The first bit of the suffix determines whether the action on the rest copies or borrows. This is why one generator works. I do not infer the same result for the ordinary unsigned addition rule used without its inverse.

Encode a boundary as

$$
0\,\underbrace{0^{2i}1 0^{2j+2}}_{L=2(i+j)+3}\,2.
$$

The valid field values at fixed $L$ are $4^k$ for $0\le k\le(L-3)/2$. Repeat each low insertion or deletion twice. Use exactly the three instruction schemes above, scanning between consecutive powers of four. The two updates that change $j$ cross a gap of $3\cdot4^i$ unit updates. More precisely increasing $j$ takes $4+12\cdot4^i$ raw steps, and decreasing positive $j$ takes $6+3\cdot4^i$. Increasing $i$ costs four steps and decreasing positive $i$ costs six. A failed decrement takes two. All guards are fixed regular languages on the digits and finite control. At a boundary the first counter is zero exactly when the field begins with 1, and the second exactly when it ends with 100.

## 3. Raw actions, canonical words and internal starts

**Protected delimiter.** A version preserving canonicality everywhere relabels logical $0,1,2$ by physical $1,2,0$ respectively and appends one fixed physical 2 after the delimiter. A suffix beginning with the delimiter is copied, including that final digit. All action states preserve the distinction between a physical zero and a physical nonzero at every position. Thus canonical suffixes always have canonical images. Conjugating the rules by this letter permutation preserves all identities.

**Binary version.** Replace the delimiter by a final bit 1, with no symbol 2 in the alphabet. The last bit is part of the action. Stop if a proposed operation would change it to zero. This is a regular test, computed by tracking the last output bit. It never fires during a correct instruction.

To prove this, on any field of length $L$ a unit step leaves the final bit alone whenever the desired value lies in the exact signed interval for those $L$ positions. Indeed, the new low digits already represent the desired value, so the carry into the final bit is zero. At scan boundaries the values lie between 1 and $4^{(L-3)/2}$. The maximum representable value is at least $2^{L-1}$, so even the temporary addition used to implement subtraction has room. Inserting or deleting two zeros visits a field with one low zero added to a shorter valid mask. Its value is negative and an extra addition is safe. In the table the other intermediate applications either copy the field or undo that addition. This proves the binary simulation without relying on trimming.

**Arbitrary starts.** Check the boundary syntax before each simulated instruction. At a scan head require guard and delimiter or final bit, a bit field of length $L\ge1$ in the ordinary case and odd $L\ge3$ in the signed case. Other bit patterns within that field may occur. On the protected field a complete scan step is a unit translation in the selected direction, so within $2^L$ steps it reaches a legal mask. In binary each step either fails the guard or agrees with the same translation. A later attempted deletion with no low zero stops. The intermediate controls between scan heads and instruction boundaries form finite straight-line routines. From an arbitrary such control the machine therefore stops or reaches a fully checked boundary after finite time. No cycle can hide in the implementation of an instruction. If a singleton terminal value is desired, route failures and halts to cleanup by writing the empty prefix until the word empties, allowing ordinary high-zero trimming there. Length strictly decreases.

## 4. Exact closure and contraction

For the signed action and $x\in\{0,1\}$,

$$
(g^m)|_x=g^{-\lfloor(m+x)/2\rfloor}.
$$

Here a section is the remaining transformation after reading the specified prefix. The formula follows by writing $m+x=b-2q$ with $b\in\{0,1\}$. At a delimiter the section is the identity. The ordinary action has the same formula without the minus sign. Thus all sections of powers are powers. In the signed case $g|_1=g^{-1}$, so the closure of the single supplied generator under sections and composition contains every integer power. They are all distinct because the field of length $L$ has an orbit of size $2^L$ for every $L$. Word radius $r$ in the symmetric generators gives exactly $2r+1$ elements, also the number obtained using at most $r$ generator occurrences with free section operations. Composing only the supplied positive action without taking sections gives $r+1$.

After depth $k$ every section exponent has magnitude at most $\lceil |m|/2^k\rceil$. The set $\{1,g,g^{-1}\}$ therefore suffices for all sufficiently deep sections of every fixed element. It is minimal because the identity persists, while successive sections at alternating bits 1 and 0 cycle between $g$ and $g^{-1}$. In the ordinary case long strings of ones preserve the forward carry and strings of zeros the borrow. The closure is contracting in both cases. No finite bound on the number of distinct powers follows from this contraction.

[Nekrashevych, §§1.7 and 2.11](https://www.math.stonybrook.edu/~mlyubich/Archive/Stock/Nekrash.pdf) gives the adding-machine and contraction background. [Uezato and Minamide](https://sv.c.titech.ac.jp/minamide/papers/uezato-ATVA2013.pdf) use finite transduction closure for pushdown systems. The simulations above address what can happen when closure has linear growth. I make no priority claim for the construction.

## 5. Consequences for decisions and certificates

The [counter compilation and decision reductions](../classification/DECIDABILITY_FRONTIER.md) now transfer. Each simulated instruction has exactly the indicated successor and exit branch. Each infinite implementation run reaches infinitely many instruction boundaries, even from internal controls. Because the boundary encoding is injective, a repeated simulated configuration repeats physically. Conversely a repeated nonterminal physical configuration forces a repeated boundary by determinism. Escape also agrees, since an infinite deterministic orbit of finite control on canonical integers escapes exactly when it never repeats.

For clarity, the all-start reduction simulates a partial program on input $X$ from scratch with successive fuel bounds $T,T+1,\ldots$. Every internal start terminates or reaches a fresh trial. Totality of the partial program gives termination everywhere. A divergent input gives a clean escaping run. Hardwiring one computation gives the seed reduction. Resetting to a fixed clean trial upon successful simulation instead gives a cycle exactly for halting computations. Thus the completeness levels for these deterministic systems are

| Question | Level |
| --- | --- |
| Seed terminates, seed reaches a cycle, or some cycle exists, each separately | $\Sigma^0_1$ |
| Seed runs forever or seed escapes, each separately | $\Pi^0_1$ |
| All configurations terminate | $\Pi^0_2$ |
| Some infinite run or some escaping run exists, each separately | $\Sigma^0_2$ |

**An escaping seed without regular inductive protection.** Fix one such implementation of the universal trial program $P(x)$ that simulates program $x$ on input $x$. Write $s(x)$ for its effectively encoded clean start. A proposed regular invariant containing $s(x)$ can be checked by regular language operations. Test seed membership, disjointness from the terminal language and emptiness of the intersection of the invariant with the inverse image of its complement. Regular inverse images follow by running a finite reader on the transducer output with the chosen prefix and branch guards. Consequently the certificates can be enumerated effectively.

Let $e$ be the index of the program that, on input $x$, searches these certificates for the fixed implementation and $s(x)$, halting at the first success. This program need not know its own index. If a certificate exists for $s(e)$ then $P(e)$ halts, contradicting soundness. Hence the search runs forever and the clean seed escapes, yet no such regular invariant exists. This is an effective specification of the seed relative to a program numbering, without a numerical index. The same argument applies separately to any fixed recursively enumerable sound class of seed nontermination proofs.

## Reproduction

Run `python -B odometer/check.py` from the residuals directory to replay [results.json](odometer/results.json). The [script](odometer/check.py) checks 12,376 action and section instances, 144 instructions per implementation for counters 0 through 5, and every scan input in both directions through field width nine for the permitted lengths. The signed protected and binary versions each take 119,427 raw steps on the instruction grid. Among 1,360 binary scan tests, 607 arbitrary inputs trigger the final-bit guard. No legal instruction in the grid does. These tests cover the local implementations. The reductions and unbounded claims are mathematical proofs.
