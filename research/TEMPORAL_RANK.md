# B. Exact Hankel ranks for the first three endpoint relations

[Integer calculation](temporal_rank.py) · [One-step modules](SINGULAR_MODULES.md) · [Bounds for arbitrary time](TEMPORAL_BOUNDS.md)

I obtain the following ranks over \(\mathbb Q\), equivalently over \(\mathbb R\), with the whole initial and final rows visible and the intermediate rows summed out. The input width is unrestricted.

| Additions \(t\) | \(r_t^{\rm full}\) | \(r_t^{\rm killed}\) |
| :--- | ---: | ---: |
| 1 | 27 | 28 |
| 2 | 475 | 514 |
| 3 | 6,999 | 7,844 |

The first line has a [direct proof](SINGULAR_MODULES.md#4-exact-ranks-with-the-physical-boundaries). The others are computer-assisted, with exact integer elimination and no numerical singular-value cutoff. I give an explicit description of every lost dimension at two steps below. The three ranks concern the spatial representation of each endpoint graph. They do not measure the dimension of a time-invariant space of scalar observables.

## Encoding the endpoints

Let \(p\) be the row of sums of opposite digits and \(F\) the map to the next row under decimal reverse and add. A legal folded row of width \(2m+\delta\) records the first \(m\) pair sums from the exterior and one end marker. The marker is \(E\) when \(\delta=0\), otherwise it is the single central digit \(c\) representing the sum \(2c\). A nonempty half must start with a positive sum. An empty half requires a positive single digit.

For \(t\) additions take \(m\) letters \((p_i,q_i)\) with \(q=F^t(p)\), followed by one terminal specification containing the input end, every remaining output pair sum in order, and the output end. If \(g\) of the additions increase width, the number of extra output pairs and the parity of the output width are
\[
           k=\lfloor(\delta+g)/2\rfloor,\qquad
           \delta'=(\delta+g)\bmod 2.
\]
Consequently the terminal fixes \(g=2k+\delta'-\delta\). Impossible inputs, ends and outputs have value zero. The Hankel matrix has finite prefixes of pair letters as rows, including the empty prefix, and continuations ending in a terminal specification as columns.

The full matrix tests \(q=F^t(p)\). The killed matrix additionally requires each of the \(t\) input rows \(p,\ldots,F^{t-1}(p)\) to be nonfree, meaning it contains a sum of at least ten. It imposes no such test on \(q\). This follows the [transfer inequality](TENSOR_TRANSFER.md) convention, even when a special overflow palindrome gives a free output on the last step.

## Contracting the intermediate rows

For one addition I use the [four stay and 22 growth states](SINGULAR_MODULES.md#3-retaining-the-emitted-sums). On a stay S the state \(S_{ab}\) records a low input bit and a high output bit. On growth G use the formal state \(G_{abh}\) with pending digit \(h\) and retain the basis
\[
       P_{i,d}=G_{i,0,d}+G_{i,1,d+1},\quad
       J_{a,b}=G_{a,b,9-9b},
       \qquad i,a,b\in\{0,1\},\quad 0\le d\le8.
\]
The additional state \(U\) subtracts the free relation in the killed case. It reads pairs \((s,2s)\) for \(s\le9\), with the negative sign placed at its terminal. A single initial state per layer applies the positivity test and branches according to the exterior.

Let \(A(s,q)\) be this one-layer matrix for a pair label. At time \(t\) the matrix for a synchronized pair is
\[
             M(s,q)=\sum_{s_1,\ldots,s_{t-1}}
             A(s,s_1)\otimes A(s_1,s_2)\otimes\cdots\otimes A(s_{t-1},q).
\]
Each intermediate sum is shared between the two layers using it. Only the joint start is needed before the first pair. After a pair the state is a stack of \(t\) noninitial states.

The end rule is necessary even for a fixed schedule. For example a growth on an odd input emits one more pair at the center. That pair must pass through every remaining layer. Starting with the input end, I pass a tail consisting of zero or more ordered pair sums and an end through each layer. Read its pairs in order, then join the carries at its end, appending the possible extra pair and the new end. Sum the weights of all paths for each final tail. The functions `finish` and `terminals` do this even for a one-digit input.

For each legal row, joining at every center forces the unique chain of ordinary carries in every layer. The signed terms amount to multiplying by the factor \(1-[\text{input free}]\) separately at each step. No path can use different center digits for the same intermediate row. Conversely every actual history supplies its labeled path. This proves the endpoint indicator identity before any rank computation.

## Exact upper and lower certificates

Enumerate stacks starting at the joint initial state and follow every pair letter. Keep a stack when it is reached along some partial path, including paths which might fail the eventual center test. This produces a finite linear representation. Denote its initial row by \(u\) and its terminal columns by \(b_e\). Compute the two spaces
\[
  R=\operatorname{span}\{uM_w:w\text{ a pair word}\},\qquad
  O=\operatorname{span}\{M_w b_e:w\text{ a pair word},\ e\text{ a terminal}\}.
\]

I close the row span under right multiplication by each letter matrix and the column span under left multiplication. A new vector is reduced against stored pivots by integer cross multiplication and division by the common divisor of its entries. These operations preserve the span over the rationals. Only an independent result is queued for expansion. Choosing shorter supports first changes the cost of elimination. No length bound on the words enters the decision. Closure follows because the final span contains the generators and the image of each basis vector under every letter, or because the basis already spans the ambient space.

In all six cases \(R\) has full dimension in the enumerated representation. Thus the rank of the pairing \(R\times O\) is exactly \(\dim O\). This gives a lower bound from independent rows and columns, and an upper bound from the closed column span. Every basis vector is a linear combination of actual word vectors by induction. The computation uses both spans because reachability of a stack by a partial path would not suffice on its own.

In the following table each list is indexed by \(g=0,\ldots,t\). The joint start contributes one additional dimension to both totals. Once the first pair has been read the S or G choice at each layer is fixed, with \(U\) counted as S. I checked that the start coordinate alone is in \(O\) and that each other column basis vector is supported on a single growth count after removing its start coordinate. The sum across the list therefore gives the rank on all nonempty prefixes.

| Graph | \(t\) | Stacks by \(g\) | Observable dimensions by \(g\) | Total stacks | Rank |
| :--- | ---: | :--- | :--- | ---: | ---: |
| Full | 1 | 4, 22 | 4, 22 | 27 | 27 |
| Killed | 1 | 5, 22 | 5, 22 | 28 | 28 |
| Full | 2 | 16, 170, 300 | 16, 168, 290 | 487 | 475 |
| Killed | 2 | 25, 201, 300 | 25, 198, 290 | 527 | 514 |
| Full | 3 | 64, 960, 3284, 3490 | 64, 882, 2896, 3156 | 7799 | 6999 |
| Killed | 3 | 125, 1337, 3797, 3490 | 125, 1219, 3343, 3156 | 8750 | 7844 |

The all-growth column agrees between the two graphs since a growth input is never free. At two steps there are also genuine linear dependencies among stacks which can reach a center.

## The two-step kernel

**A relation between consecutive growths.** For \(1\le a\le8\) set
\[
                     D_a=P_{0,a}-P_{1,a-1}.
\]
A raw sum \(s\ne9\) resets the carries. On \(P_{i,d}\), writing \(s=10j+b\) with \(0\le b\le8\), the output is \(q=i+d+j+b\) and the next state is \(P_{j,b}\). Thus every reset annihilates \(D_a\). On \(s=9\), the first term emits \(9+a\) or \(10+a\) and the second emits \(a-1\) or \(a\). None equals nine. Every such output is a reset for the following layer.

The end tests also annihilate \(D_a\). At an even end both terms select pending digit \(a\). For a central digit \(c\), the outgoing bit \(b=[c\ge5]\) is independent of the incoming bit \(i\) because the central sum is even. The extra pair has sum \(2c+i+d-9b=2c+a-9b\) in either case, followed by an even end. Consequently
\[
                       D_a\otimes D_b
\]
is invisible to every continuation on consecutive growth layers, for all \(a,b\in\{1,\ldots,8\}\). This remains true inside longer stacks. Either another synchronized letter occurs, or at the terminal the first of these layers receives a tail. A nonempty tail supplies a pair to which the same argument applies, and an empty pair list gives the end cancellation.

At two layers the four coordinates of such a difference can all be present only for \(a=b\). Indeed the corner \(P_{0,a}\otimes P_{0,b}\) requires a raw sum \(a\) to emit \(b\), so \(b\ge a\). The corner \(P_{1,a-1}\otimes P_{1,b-1}\) requires \(9+a\) to emit \(9+b\), at most \(a+9\) by the bounds on the low carry and pending digit. Hence \(b\le a\). The calculation checks all four coordinates for each diagonal case.

**Stacks with no continuation.** Four further null directions in the full graph are
\[
 J_{0,1}\otimes S_{11},\quad J_{1,0}\otimes S_{00},\quad
 J_{0,1}\otimes J_{1,1},\quad J_{1,0}\otimes J_{0,0}.
\]
A nine in the first layer emits nine and preserves each of these stacks. The first reset out of \(J_{0,1}=G_{0,1,0}\) must be high and emits a sum at most eight, incompatible with the high output bit required in the next layer. The first reset out of \(J_{1,0}=G_{1,0,9}\) must be low and emits a sum at least ten, incompatible with the required low output bit there. An even end fails because the first layer's two bits differ. At an odd end the first case needs \(c\ge5\) and emits \(2c-10\), while the second needs \(c\le4\) and emits \(2c+10\). The same incompatibilities follow. For the killed graph \(J_{1,0}\otimes U\) also has no continuation, since \(U\) cannot accept the high emitted sum.

These singletons and the eight diagonal differences have disjoint supports. Their counts \(12\) and \(13\) equal the computed losses \(487-475\) and \(527-514\), so they account for the whole two-step kernel. The integer checker also pairs each proposed null vector with each column basis vector directly.

## Reproduction and limits

Run `python -B -m research.temporal_rank` from the project root with assertions enabled. The program recomputes each basis and compares the dimensions with the table. As a separate implementation check it compares the entire signed output distribution for 24 fixed inputs, including one-digit cases, zeros, nines and 196, with ordinary integer addition at each duration. Those examples play no role in the all-width rank bounds.

The rank proof uses the exact finite computations above and has not been formalized in Lean. These three durations alone give no asymptotic growth law and no conclusion about survival on 196. The [arbitrary-time argument](TEMPORAL_BOUNDS.md) addresses growth bounds by a separate construction.
