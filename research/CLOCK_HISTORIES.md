# Propagating the 48 boundary histories

[Checker](clock_histories.cjs) · [Cases by original index](clock_history_pairs.json) · [21 blocks](clock_blocks_21.json) · [Previous backward theorem](BACKWARD_WAVE.md)

**Decimal existence remains open.** I ruled out 13 of the 48 nonstandard boundary histories at every width in the exact 48-pair construction. The other 35 give 332 possible demand histories one column farther toward the physical edge after checking two successive half-cycles in both orders. The tests leave open whether any of them can reach the edge.

For this clock the earliest odd pin still allowed is column 30 and the earliest even pin is 29, counting from zero. This is a bound on where the exact interior can begin. It does not exclude every starting prefix shorter than 29. Longer clocks can have more choices of consecutive blocks.

## The histories that disappear

A pin at \(m\) means that the entire inward tail, including its carries, agrees with the moving wave. I use the odd alignment of the [cut lemma](PIN_CUT.md) and count one growth and one stay as a pair. An even first pin is represented at its adjacent odd pin. Relative to the odd pin, the first two free columns are \(m-1,m-2\). The [previous data](backward_wave_49.json) give their sums at all 48 pair times and the demands on \(m-3\).

The seven choices in one 24-pair block have the following indices. Times in this table are relative to the beginning of that block. The second block is complemented.

| Index | Times of changes in the two-column pattern | Possible next blocks |
| :- | :- | -: |
| 0 | None | 2 |
| 1 | 12, 13 | 2 |
| 2 | 11, 12, 13 | 2 |
| 3 | 6, 7, 12, 13 | 0 |
| 4 | 5, 7 | 6 |
| 5 | 5, 7, 12, 13 | 5 |
| 6 | 5, 7, 11, 12, 13 | 4 |

In the original zero-based file order, a history has index \(7i+j\) for the two choices \(i,j\). Index 0 is the unchanged control. The eliminated indices are
\[
 3,10,17,21,22,23,24,25,26,27,31,38,45.
\]
All contain choice 3. This leaves \(6^2-1=35\) nonstandard histories. The elimination uses a finite interior strip whose availability is guaranteed by the earlier pin bound. No hypothesis about an attached exterior beyond the strip enters it.

## How the backward step is checked

At the current column the data are \((u,F,r,h,e)\). The growth code is \(u\), the outgoing forward stay bit is \(F\), and the incoming reverse growth and stay bits are \(r,h\). An \(e\) of 0 or 1 specifies the outgoing forward growth bit, while 2 leaves it free. I use the [previous inverse equations](BACKWARD_WAVE.md#a-backward-step) in `lifts` and `undo`. Each edge in a 24-slice temporal graph carries one demand. Splitting a vertex by its current raw sum forces consecutive steps to use the same sum at their overlap.

**Normalization.** In every other block subtract raw sums from 18, codes from 9 and bits from 1, leaving the free symbol 2 unchanged. This preserves the equations since \(18-p+1-f=19-(p+f)\), which complements both the decimal digit and the carry. It also preserves the mixed-code exchange. The last step in each block therefore reads \(18-y\) when the first normalized sum of the next block is \(y\). Omitting this complement would change the transition. The checker first compares all 49 input histories to the seven normalized choices.

I allow a fresh choice of block on every traversal, forgetting any required correlation beyond the current graph. Each physical history has a path in this relaxation. Pruning vertices without a predecessor or successor preserves every bi-infinite history. An empty path test therefore gives a necessary exclusion. A projected block that survives can depend on mutually incompatible continuations.

**Unmerged calculation.** Begin at \(m-3\), apply the inverse for a new column at each step, and retain the demand produced by the first step, on \(m-4\), as a label through all later steps. No graph vertices are merged during this calculation. I collect distinct 24-letter blocks by propagating the possible label prefixes along the retained graph from every vertex at time zero. There are at most 24 distinct prefixes at any one stage of this projection for the measured depths. The implementation checks its bit capacity and stops on overflow.

| Columns processed | Retained edges | Distinct blocks on \(m-4\) |
| :- | -: | -: |
| 8 | 41,535 | 24 |
| 13 | 816,430 | 24 |
| 14 | 1,404,162 | 23 |
| 15 | 2,540,983 | 23 |
| 16 | 4,184,934 | 22 |
| 17 | 6,475,809 | 21 |

The computation uses columns \(m-3\) through \(m-19\). The [prior bound](BACKWARD_WAVE.md) gives \(m\ge27\) in this alignment. Hence every possible connection has enough room. A separate run labelled by the original input index loses choice 3 at depth 17 as well. In particular, its unique time-5 tuple \((2,0,0,1,2)\) no longer occurs.

## Checking all 48 times

Let \(H\) be an original demand history and \(J\) a candidate one column to its left. The raw sum at the site of \(H\) is forced once both are specified. If the third and fifth entries of \(J_t\) are \(b,e\), the sum is
\[
 p_t=u(H_t)+10b-f,\qquad f=\begin{cases}b & e=2,\\e & e\in\{0,1\}.\end{cases}
\]
Indeed \(e=2\) means this site is a reset, in which case the two outgoing growth bits agree. A specified bit instead records the bit copied by a 9.

I checked each of the \(21^2=441\) ordered pairs of blocks against every original history. Each pair matches exactly one parent, requiring a legal lift of \(p_t\) and the actual inverse output \(J_t\) from \(p_t,p_{t+1}\), including the transition from time 47 to time 0. Four pairs belong to the unchanged control. This leaves 437 before the next test.

## Requiring both orders of the blocks

Starting at \(m-4\), use the 21 blocks as the possible demands. Keep the input demand as a label and apply 19 backward steps. The resulting graph places a demand on \(m-23\). This fits even at the previous odd lower bound 27. I used the [earlier merging rule](BACKWARD_WAVE.md#keeping-the-same-history-across-columns) on the first layers, including the retained label in neighbor comparisons, then continued without merging.

For each vertex at time zero I compute two sets of indices. A forward pass finds the 24-step blocks that can end there. A reverse pass finds the blocks that can start there. Each pass starts with all indices possible at every vertex of the opposite end. At a step intersect the current set with those indices matching the label at this time, and take the union over incoming edges. This is an exact finite path calculation in the retained graph. Joining at a common vertex gives a directed relation on the 21 indices.

A return with two normalized blocks \(i,j\) requires both \(i\to j\) and \(j\to i\). This does not guarantee that the same two paths close. The directed relation has 381 pairs, of which 336 pass both directions, including four for the control. I obtained the same relation when changing the number of initially merged layers from ten to twelve. The totals below omit the control.

| Test | Remaining histories on \(m-4\) | Represented original cases |
| :- | -: | -: |
| All pairs from the 21 blocks | 437 | 35 |
| Both directions after 17 more columns | 384 | 35 |
| Both directions after 18 more columns | 366 | 35 |
| Both directions after 19 more columns | 332 | 35 |

### A physical boundary test

The 19-step graph with twelve merged layers has 10,591,517 edges. For an odd pin at 29 the pending column is 6. Compute the first seven physical columns independently by the [digit calculation](BACKWARD_WAVE.md#meeting-the-physical-edge). Starting at pair time 7, advance all compatible pairs of vertices from the two graphs. Require agreement of \(u,F,r,h\) and every specified \(e\). The following counts of distinct destination pairs exhaust the four exterior phase shifts.

| Shift | Successive counts |
| :- | :- |
| 0 | 5136328, 461333, 55517, 6744, 847, 116, 15, 3, 0 |
| 1 | 4689623, 412888, 50509, 6171, 705, 88, 10, 2, 1, 1, 0 |
| 2 | 4670197, 416966, 51451, 6536, 838, 111, 7, 0 |
| 3 | 4909606, 455184, 55828, 6893, 891, 124, 15, 1, 1, 1, 1, 0 |

The six-column physical test excludes the odd pin at 28 as well, with all four intersections empty within nine steps. Since the odd alignment repeats every two columns up to time translation, those two results exclude every earlier odd pin. Every even pin supplies an odd pin one site farther inward. This proves the new lower bounds.

An even first pin uses its adjacent odd pin in the calculation. To skip an earlier pair of wave sites in a width test, it is necessary to keep the unchanged control. The physical check uses all 21 blocks, including its options.

## The period carried by the last columns

A further restriction holds for a 48-pair connection. At an odd pin \(m\), **every single column from \(m-15\) onward has least raw period 48**. The corresponding conclusion for an even pin starts 14 places before the pin. Thus a proposed connection with a four-pair exterior must introduce the entire 48-pair period well before the exact wave begins.

Every proper divisor of 48 divides 16 or 24. For the wave and the first three free columns the test is direct from their 48 raw sums. For a farther site I reconstruct the graph from the 21 blocks, retaining the raw sum of the most recently added column. For a possible period 24 I follow two copies of this graph separated by 24 times. For period 16 I follow three copies separated by 16 times. At each step all copies must have the same raw sum after undoing the complement. I allow independent vertices in the copies. An actual shorter-period history supplies such simultaneous paths, so emptiness excludes that period.

The check tests each of the twelve sites from \(m-4\) through \(m-15\). At the last site, the period-16 test starts at time 7 and exhausts the matching continuations in nine steps. The period-24 test exhausts them in sixteen steps. For the last three sites I first project to the measured raw sum and merge equal labelled neighborhoods. This preserves every raw trace. The period-16 check at the last site then uses depth-first traversal to avoid storing the entire product.

A separate test requires only the three cut values \(u,F,H_{\rm next}\) to repeat. Simultaneous paths for these values at \(m-15\) die after five steps for a period of 16 and eleven for 24. The raw test gives the stronger conclusion about individual column histories without assuming periodicity of earlier columns.

## Reproduction and the unresolved connection

The [case table](clock_history_pairs.json) keeps the original ordering. Each pair indexes the [21 normalized blocks](clock_blocks_21.json). Concatenate the first block and the complemented second block to obtain the raw sums at \(m-3\) and the 48 demands at \(m-4\). The emitter writes one JSON object per nonstandard pair. Its parent field indexes the [original 49 rows](backward_wave_49.json). The default check recomputes the local matches and validates the table using the stored adjacency masks.

~~~powershell
node research/clock_histories.cjs verify
node research/clock_histories.cjs emit
node research/clock_histories.cjs derive
node research/clock_histories.cjs period
node research/clock_histories.cjs outer
~~~

The last three calculations are substantially larger. The derivation recomputes the 21 blocks without merging. The period calculation checks the simultaneous paths. The outer calculation includes the period test, reconstructs the masks and repeats both physical tests. The full mode runs all three stages. The proof is computational and has no formal verification.

The first unresolved odd position is 30, including the adjacent even position 29. At an arbitrary odd position \(m\), the remaining problem is a common history between one of the required cuts and the physical 17. The local adjacency test permits different intervening paths on successive traversals. The physical calculation reaches only the stated positions. It supplies neither a closed connection nor a proof that no longer one exists. An actual 48-pair connection would give a decimal witness by the [cut lemma and insertion argument](PIN_CUT.md). Other clocks and other interiors remain separate possibilities.
