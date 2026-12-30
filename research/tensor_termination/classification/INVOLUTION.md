# A finite group of sequential suffix operations already suffices

[Return theorem](RETURN_ALGEBRA_EXTENSION.md) · [Counter program and quantifiers](DECIDABILITY_FRONTIER.md) · [Exact replay](involution.py)

**Theorem 4.** Allow a binary head rule to inspect regular suffix tests, emit at most two digits and apply either identity or one fixed invertible letter-synchronous transducer $G$ to the higher word. On raw binary words $G^2=1$. With the program as input, termination from a supplied seed is $\Sigma^0_1$-complete, universal termination over all words and controls is $\Pi^0_2$-complete, and existence of an infinite path or an escaping path is $\Sigma^0_2$-complete. Seeded escape is $\Pi^0_1$-complete. The lower bounds hold for deterministic programs. A ternary version preserves all zero positions on every word, giving an actual group action on canonical suffixes without trimming.

The elementary obstruction is that a section of an involution can implement addition by one. The rest of the proof uses this section as a finite-width counter to choose a single cell by regular inspection. The machine never has to address an arbitrary cell directly.

## 1. The involution on every finite input

Use low-first order. Leave words shorter than three bits unchanged and copy any word starting in 1. Otherwise decode its first three bits as a gate and partition the remaining word $X$ into five-bit cells, including a possible short final fragment. Call positions two, three and four of each cell $m,a,b$ respectively.

| Gate | New gate | Action on $X$ |
| --- | --- | --- |
| 000 | 001 | Increment the subsequence of $m$ bits modulo its width, first bit least significant |
| 001 | 000 | Decrement that subsequence modulo its width |
| 010 | 010 | Replace every $a$ by $a\mathbin{\mathrm{xor}}m$ |
| 011 | 011 | Replace every $b$ by $b\mathbin{\mathrm{xor}}m$ |

For fragments apply the rule to every present position. A present $a$ or $b$ always has an earlier $m$. Missing mask bits require no action. The two addition cases are inverse permutations and the two conditional flips are involutions. Thus $G^2=1$ on the entire free monoid. The gate output streams immediately since the first two bits stay fixed and the third bit changes precisely after 00. Thereafter the machine needs a position modulo five and one carry, borrow or mask bit. It is a Mealy machine.

Its residual after 000 has order $2^L$ on $L$ complete cells. In particular this two-element group has infinite closure under residuals and products. On the binary domain a raw transformation on a malformed word can produce a high zero. Every legal invocation below has a nonempty whole number of cells ending in an unchanged 1. For an everywhere canonical version in radix three, represent bits by 1 and 2. Apply the binary operation on the subsequence of nonzero symbols and emit each actual zero unchanged without advancing the binary state. This is again a sequential involution, now preserving every zero position.

## 2. Simulating two registers

At instruction boundaries require one guard bit 1 followed by $L\ge0$ cells of the form $1mab1$. Decode the two counters as the numbers of ones in the $a$ and $b$ positions. No constraints on the mask or on the order of the two populations are needed. The empty pair of counters is allowed. These forms are regular.

To increment one counter insert a fresh cell after the guard with just the chosen data bit set and its mask zero. This is a bounded prefix edit. Replace the guard by the last 1 of the cell and prepend the remaining bits in reverse construction order, then the guard. A bit $c$ is prepended to a head $d$ by emitting $cd$ with identity. This uses at most two output digits per step.

To conditionally decrement the first counter, test whether any $a$ bit is 1. If none, take the zero branch. Otherwise enter a search with the same fixed regular guard, requiring a nonempty valid cell sequence and a positive population. Stop searching when there is exactly one mask bit set and its $a$ bit is 1. Until then invoke gate 000. Each invocation adds one to the $L$-bit mask without changing the population, so a successful mask occurs within $2^L-1$ increments from every initial mask. Invoke gate 010 once on success. This clears exactly one $a$ bit and preserves every $b$ bit. For the other counter use gate 011 and the corresponding guard.

An invocation starts at $1X$ with $X$ nonempty. Replace the guard by the last bit of the chosen gate, prepend the other two bits and then a guard, all with identity. Pop the guard using $G$ on its suffix. Pop the three output gate bits with identity and prepend a fresh guard to the first cell. The final word is $1X'$ with exactly the requested data change. Every step is a single head rule. The regular guards are independent of the program. A failed guard or missing head stops.

## 3. Quantification over all controls

Every internal bit routine is acyclic and of bounded duration, even if the machine starts partway through one. Completion reaches an instruction boundary or a search boundary, or it stops. On entry to every search check the syntax and positivity condition again. If valid, the mask argument proves that the search finishes, regardless of its initial contents. After at most one such computation an arbitrary start has stopped or reached a well-formed instruction boundary. Every complete instruction projects to exactly the specified counter update, and every pair of nonnegative counters can be encoded by allocating sufficiently many cells.

Use the [fuel-bounded trial program](DECIDABILITY_FRONTIER.md) with its two-counter compilation. If the input computation is total, all two-counter starts stop, hence so do all word starts. If the computation diverges on some input, a clean start has indefinitely increasing trial bounds. It cannot repeat a boundary configuration. Repeating an internal state with the same word would also force a repeated future boundary, since the simulation is deterministic and every routine finishes. The whole word path therefore escapes. Hardwiring a single computation gives the seeded claims. The upper bounds follow by the same finite halt-or-repeat tests and quantification over starts as in the frontier chapter. This construction allocates new cells on increments. I use the other simulations for cycle hardness, since a cycle of counter values need not be a cycle of these words.

The proof separates two different hypotheses. A finite group of letterwise permutations has finite residual closure and falls under the return theorem. A finite group of length-preserving sequential automorphisms can already implement this search. No decision algorithm for all such machines can follow solely from the size of the whole-action group.

[The replay](involution.py) checks each short gate and fragment, distinct mask powers, all counter instructions on small cell sequences, and the exact one-head implementation against an independent mask computation. These finite tests supplement the proof for arbitrary lengths. I have not proved minimality of the cell length, gate length or number of states.
