# Closing the 48-pair histories at a common vertex

[Checker](closed_clock.cjs) · [Results by parent](closed_clock.json) · [Input histories](CLOCK_HISTORIES.md) · [Physical cut](PIN_CUT.md)

**Decimal Lychrel existence remains open.** In the exact 48-pair construction with the five-position center, I excluded 274 of the 332 remaining nonstandard histories at every width. The remaining 58 histories have 14 different parents. I found no physical connection, and my calculation leaves the possibility of a connection at greater depth.

I number columns from zero, starting at the outer 17. A pin at \(m\) means that the moving wave and its carries agree at every site from \(m\) inward throughout the clock. Odd and even refer to the wave residue, independently of the column number. An even pin gives an odd one at the next site. My bounds on the first possible pin are now **32 for odd alignment and 31 for even alignment**. A moving prefix can start shorter, as the wave may lock farther in.

## Why two paths were insufficient

At \(m-4\) each candidate is a pair \(i,j\) from the [21 normalized blocks](clock_blocks_21.json). In ordinary coordinates use the first block followed by the complement of the second. The previous test found paths for \(i\) followed by \(j\) and for \(j\) followed by \(i\), using a common intermediate vertex in each order. These paths could have different endpoints. For example, if every block advances one step on a directed four-cycle, both orders are possible but two blocks cannot return.

I used the same [backward equations](BACKWARD_WAVE.md) and retained the original demand as a label while moving toward the exterior. After \(d\) steps the pending demand is on \(m-4-d\). The two normalized blocks use the same graph, because the transition across each block boundary takes the next normalized sum \(p\) to \(18-p\) before inversion.

Write \(R_i(x,y)=1\) if a path spelling block \(i\) starts at phase-zero vertex \(x\) and ends at phase-zero vertex \(y\) after 24 pairs. Propagating a separate bit for each possible start computes this Boolean matrix. A necessary condition is

\[
 \bigvee_{x,y}\left(R_i(x,y)\land R_j(y,x)\right)=1.
\]

This condition is exact for closure in the retained graph. The graph still leaves the exterior free. In particular, a positive result supplies no physical prefix.

| Test | Nonstandard histories | Parents |
| :- | -: | -: |
| Two orders at depth 19 | 332 | 35 |
| Common endpoints at depth 19 | 294 | 35 |
| Common endpoints at depth 20 | 259 | 35 |
| Common endpoints at depth 21 | 214 | 35 |
| Further exclusions for fixed blocks | 58 | 14 |

The four control pairs of parent 0 survive all three common endpoint tests. They are included in the physical calculation and omitted from the counts. At depth 21 the marked graph has 13,240,056 edges. Projecting away the current demand for the closure test and merging equal neighborhoods leaves 2,768,793 edges, with 24,606 vertices at phase zero.

For the projection I merge vertices in one phase only when their sets of labelled successors are equal, or in the reverse pass when their sets of labelled predecessors are equal. Each original closed walk maps to one of exactly the same length. For the converse in an outgoing merge, choose the original target reached by the entering edge. That target has the required outgoing edge with exactly the prescribed label and destination. The incoming case follows by reversing the walk. Hashes select candidate sets for comparison and equality is checked on the complete sorted lists. The reduction retains the pending demand whenever further spatial extensions are needed.

## Meeting the physical exterior

For the common width test I kept all 21 blocks, including the controls, and dropped the original labels. After 20 steps the graph has 7,350,189 edges. Its pending site is \(m-24\). For \(m=30,31\) this site is respectively 6 or 7. I computed the first seven or eight physical columns from digit addition and joined the two graphs on that site, requiring equality of \(u,F,r,h\) and of any specified growth bit \(e\).

Starting at time 7, the following entries give the first length with no compatible paths. The [data](closed_clock.json) include all path counts from length two through extinction, with multiplicity.

| Odd pin | Shift 0 | Shift 1 | Shift 2 | Shift 3 |
| :- | -: | -: | -: | -: |
| 30 | 12 | 10 | 10 | 10 |
| 31 | 10 | 10 | 13 | 10 |

Every earlier odd pin can be advanced inward by two columns repeatedly, with a time translation, to one of these two positions. This step needs the controls since the new position may have unchanged wave sites on its left.

The same test against the [22,599 four-pair cuts](GLOBAL_CARRY_REACHABILITY.md) gives successive path counts \(8323069,537790,36559,3324,305,39,4,0\). The set includes every time rotation. If the physical raw sums repeated every four pairs through \(m-24\), the cut there would be one of these histories. Thus a contiguous four-pair exterior of any length must leave at least 24 intervening columns before an odd pin and 23 before an even one. This does not require the reverse inputs to repeat when the cut allows either bit.

## Fixed blocks and arbitrary widths

For each candidate I also built a separate 48-slice graph with its two prescribed normalized blocks. At a backward step I split vertices by the current raw sum, apply the inverse to each edge and its two incident sums, and trim vertices without incoming or outgoing edges. On selected layers I require each edge to belong to a closed walk of length 48. I choose a phase with few vertices and assign one bit to each vertex there. A forward pass records which starts can reach each vertex. In the backward pass a bit crosses an edge only when the same start can reach its source and can be reached again from its target in the remaining time. An empty intersection deletes that edge. Skipping this pruning on a large layer preserves every physical solution.

There are two ways a candidate could escape a finite strip test. It could reach the physical edge before the strip empties, or extend past the last calculated depth. To exclude both, I use the common lower bound \(m\ge32\). At depth 26 the pending column for \(m=32\) is 2. The [physical three-column calculation](BACKWARD_WAVE.md) fixes the four phases at that cut. At every depth \(d\ge26\) with edges left, I test \(m=d+6\) by intersecting the pending demands with all four physical phases on the first 24 times. Even a partial match would require further investigation if it lasted the entire interval. In every recorded exclusion the set of matches becomes empty within the tested interval.

Exchanging distinct blocks rotates the normalized 48-slice graph by 24 times. The physical edge is still 17, so for the exchanged order I compare the physical phases to the second 24 normalized slices separately. If the graph empties at depth \(D\), the earlier tests have excluded all \(32\le m<D+6\), while any \(m\ge D+6\) would have supplied a path through depth \(D\). This proves the exclusion at arbitrary width. For \(D\le26\) the common lower bound already suffices.

The pair \((5,5)\) illustrates why the width test matters. Its graph still has 1,096 edges at depth 55. The three-column checks exclude every odd pin from 32 through 61 in all four physical phases. Each intersection dies within five steps. At depth 56 no edges remain, excluding every later pin as well. This pair refers to **block** 5 in the list of 21. Both blocks have **parent choice** 2 in the earlier list of seven.

## Which two-column changes can coexist

The remaining parent indices give a restriction on the first two free columns that is independent of the number of columns between them and the physical edge. In each normalized half call changes at times 5 and 7 the early group. The late group consists of times 12 and 13, with time 11 present for the longer version. The previous work already excluded the alternative involving time 6. Thus the individual choices entering this calculation from the [original table](CLOCK_HISTORIES.md) are 0 for no changes, 1 and 2 for a late group, 4 for an early group and 5 and 6 for both groups.

* **At most two of the four groups can occur.** If one half uses both its groups then the other must be unchanged.
* **Two late groups must both be short.** The mixed lengths disappear, and the last candidates with two long groups were \((4,4),(5,5),(4,5),(5,4)\). The diagonal graphs die at depths 28 and 56, and the two orders of \((4,5)\) die at depth 35.
* **Choice 5 disappears completely.** All seven candidates with an unchanged first half fail, as do their reverses. For example, the graph for \((1,15)\) empties at depth 52 after 26 earlier physical cuts have failed in both orders.
* **Choice 6 forces one specific history up to order.** The only pair still allowed is \((1,20)\) with the unchanged half first, or its reverse. At depth 26 the fixed graph for this case still has 1,869,140 edges. A large graph does not certify a single physical path.

There are 31 unfinished calculations up to exchange, since four of the 58 ordered pairs are diagonal. These four use blocks 2, 3, 9 and 11. For the remaining 27 the exchange is a symmetry of the normalized strip only, and the physical check must keep both orders.

The table gives the number of surviving ordered block pairs by parent choice. The upper left entry contains only controls.

| First / second | 0 | 1 | 2 | 4 | 5 | 6 |
| :- | -: | -: | -: | -: | -: | -: |
| 0 | 4 | 4 | 3 | 9 | 0 | 1 |
| 1 | 4 | 4 | 0 | 4 | 0 | 0 |
| 2 | 3 | 0 | 0 | 2 | 0 | 0 |
| 4 | 9 | 4 | 2 | 8 | 0 | 0 |
| 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 1 | 0 | 0 | 0 | 0 | 0 |

## Reproduction and scope

In [the result file](closed_clock.json), bit \(j\) of row \(i\) of each depth mask records the common endpoint test. The list named `fixed` stores one representative per exchange of halves, its successive edge counts and the physical path counts for each necessary width. The first four entries of a physical test refer to the listed order and the next four to its reverse when distinct. The list named `rows` restores both orders and the original parent numbering. The list named `frontier` records the unfinished fixed calculations. Some of these runs stopped before depth 21, which was already tested for all histories in the shared graph. Their last counts reflect computational stopping points. No exclusion depends on a resource limit.

~~~powershell
node research/closed_clock.cjs verify
node research/closed_clock.cjs fixed
node research/closed_clock.cjs trace
node research/closed_clock.cjs physical
node research/closed_clock.cjs full
~~~

The first command checks the earlier 332 cases, the stored masks, control examples and the partition. The next three rebuild the fixed exclusions, the shared closure graphs and the physical joins respectively. The full run includes the unfinished calculations up to their recorded depths. These are computer-assisted exclusions. I ran the large calculations in separate JavaScript sessions and checked the assembled tables and selected replays in Node. I have no independent formal verification.

To obtain a witness, at some depth \(d\) one surviving graph must admit a closed walk joined to the physical three-column cycle through **all 48 times**, undoing the complement on the second block. The cuts would then give a physical candidate at \(m=d+6\) for reconstruction and direct decimal replay by the [insertion argument](PIN_CUT.md). Excluding every possible width would require a proof for each remaining pair. Even a complete exclusion would apply only to this wave and clock.
