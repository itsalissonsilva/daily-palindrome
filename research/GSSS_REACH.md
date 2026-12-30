# GSSS at arbitrary widths

I use one round for four decimal reverse-and-add steps, one growth followed by three stays. A return of period K means that the raw sums and their carries at each fixed exterior site recur after K rounds. The number itself grows by K digits. All the width statements below allow an arbitrarily long finite bridge between the physical edge and the prescribed interior.

I found three finite centers which reproduce with growing padding, and a physical exterior which can transmit padding indefinitely. The known exterior and the three centers require different carries. The calculations below exclude several ways of joining them. I have no decimal Lychrel seed.

## 1. The physical end

Write p_i for the sum of digits i and N−1−i, with column zero at the units end. Each p_i is in 0 through 18. On a stay the new outer sum is twice the old sum plus the incoming carry at the high end. On a growth it is 1 plus the units digit of the old sum. Growth from 9 gives 10, which prevents the following stay. Growth from at least 11 gives at least 2, hence at least 16 after three stays. The next growth would then give at least 7, incompatible with three further stays. Consequently every growth in an infinite GSSS trajectory starts at 10. The only possible outer itinerary is

    10 → 1 → 2 → 5 → 10.

The three incoming carries at the high end are 0, 1, 0 in that order.

At the cut after a column I store E = (u,f,F,h,M). Write f and b for the forward and reverse outgoing carries on growth and put u = p+f−10b. The three forward outgoing stay carries form F and the three reverse incoming stay carries form h. Pack these bits in chronological order with the first bit least significant. M has bit r set if reverse growth input r is allowed. The physical state at column zero is (1,1,0,2,3).

Given E on the left, choose the new column sum p and its reverse growth input r. Put b = [p+r≥10], g = [p+f≥10], v = p+g−10b. Require bit b in M. The first new sum is

    q = u + τ(v),

where τ exchanges −1 and 10 and fixes the other codes. Indeed the sum is (u−f+b) + (p+f−10g), and the only cases with b different from g occur at p = 9. For stay j with forward input l = F_j and guessed reverse input R = h'_j require [q+R≥10] = h_j, set J_j = [q+l≥10] and replace q by

    (q+l) mod 10 + (q+R) mod 10.

The output is y = q with new state (v,g,J,h',1<<r). Combine masks only for identical p, y and other state entries. The resulting physical table has 1,084 states, 21,208 transitions and 20 extra alternatives where the same input and output permit different states. I kept all alternatives.

For a K-tuple of cuts I require y_t = p_(t+1) cyclically. Starting at the K-fold physical state and appending one column at a time therefore explores all possible widths for that clock. A missing continuation proves impossibility even if the center is completely free. A legal path still needs a center.

## 2. Reading from the interior towards the edge

A demand z = (u,F,r,h,e) records the reverse growth input r and a constraint e on f, with 2 meaning free. Try every p with b = [p+r≥10], f = u+10b−p in {0,1}, [p+f≥10] = f and the prescribed e when present. At a 9 the forward carry passes through, so it also constrains the previous column.

Given p and next round's y, undo the three stays in reverse order. For the current output a, reverse input R and forward output J, the forward input l is (a mod 2) XOR R. Try each reverse output C in {0,1} and recover

    q = (a−l−R)/2 + 5(J+C).

Check both carry thresholds and 0 ≤ q ≤ 18. After the three inversions the previous demand is (q−τ(u),L,b,C,e'), where L and C collect the recovered bits and e' equals f for p = 9 and 2 otherwise. Reject demands without a legal p. In a run of code −1 the first growth sum is at least 10, since τ(−1) = 10 and the preceding code is at least 0. The following sums in that run are 9, transmitting the first stay carry 1. A run of code 10 starts at a sum at most 8 and transmits 0. Both runs have a left end on any physical prefix. The verifier also checks the inverse on all 40,412 individual forward transitions with their reverse inputs separated.

Physical contact requires u = 1, F = 0, h = 2 and e allowing 1. The reverse growth input is free. When merging demands I keep (u,F,h,allowed p set). This preserves inversion since p−u = 10b−f determines b and f uniquely. At u = 1 the availability of p = 10 detects whether e allows 1.

To represent several periods at once I use a directed graph with one layer per time residue. Each edge carries a demand. For each inversion split each vertex by its choice of p and generate one edge for every legal previous demand using the p at its head as y. Delete vertices with no incoming or outgoing edge until stable. Any actual infinite history survives these operations. For a one-sided history with a fixed finite exterior and a periodic tail, shifting by multiples of the period and taking a subsequence gives a two-sided history on every fixed finite strip. A test for physical contact keeps only physical edges before trimming.

If the full ordered labelled graphs repeat, the subsequent computation repeats. For a fixed clock I can also discard edges outside a closed walk of exactly K steps. The code uses batches of 512 distinct start bits and intersects the forward and backward sets for the same start. I merge only equal labelled predecessor or successor sets. All these operations preserve the required walks. The files distinguish a size limit from extinction.

## 3. Short returns and reflection

| K in rounds | States reached | Last possible column | Counting convention |
| - | -: | -: | - |
| 1 | 15 | 4 | full graph |
| 2 | 111 | 11 | full graph |
| 4 | 1,227 | 11 | full graph |
| 5 | 2,135 | 4 | full graph |
| 7 | 38,984 | 8 | full graph |
| 8 | 186,723 | 11 | full graph |
| 10 | 300,892 | 11 | sum over layers modulo time rotation |
| 11 | 747,671 | 7 | sum over layers modulo time rotation |

The first six searches each have one fewer edge than vertices, so the reachable graph is a tree. For the last two I use the fact that appending a column commutes with rotating the time origin. The first empty layer excludes every greater width. A stationary interface capable of transmitting an arbitrary number of 9s would permit extension through every layer.

I can also exclude every reflection-symmetric periodic ring with a non-9 in each substep and a common exterior and interior period K ≤ 8. A non-9 fixes a carry independently of the incoming bit, so each cyclic scan on the ring is unique. If p_i = p_(c−i), the growth step changes c to c+1 and each stay leaves it unchanged. A return after K rounds thus gives two reflection axes whose composition is translation by K. The spatial period divides K.

It suffices to treat K = 6 since a three-round return can be repeated twice. For the two axis types c = 0,1 there are 19⁴ + 19³ = 137,180 assignments on a ring of length six. I tested return after six rounds and identified rotations and time shifts, leaving 15 classes. The certificate lists each class and its exclusion.

For eight classes there is a short arithmetic obstruction. Give a three-bit word weight w(a) = 4a₀ + 2a₁ + a₂ and put J_i = 8u_i + w(F_i) − w(h_i). The growth formula modulo 9 reads q_i ≡ 2p_i + u_(i−1) − u_i. Applying the three stays gives

    y_i ≡ 16p_i + J_(i−1) − J_i   (mod 9).

For 3 dividing K, multiply by 7^(K−1−t) and sum over t. The p terms telescope since 7^K ≡ 1. The weighted current is independent of position. On the physical edge J₀ = 6, so for K = 6 the sum vanishes modulo 9. A nonzero current rules out the whole bridge.

Five further classes give repeating inverse graphs. For the final two, I enumerated the reachable six-demand tuples backwards up to time rotation. The search for (2,8,8) closes at 1,033,325 distinct tuples, and (8,5,5) closes at 51,875. Neither reaches the physical cut. Fixing a single spatial origin suffices because a periodic tail contains a cut at every residue.

## 4. Nine proposed interiors

A fixed periodic tail supplies exact ring demands sufficiently far inside it. Indeed each substep contains a resetting column in every spatial period. I used the nine presentations from the other search and checked their returns at K = twice the displayed length. The table records the two depths at which the entire ordered graph repeats when that argument applies.

| Repeating sums | K | Exclusion at every width |
| - | -: | - |
| 3,18,3 | 6 | depths 3 and 6, all exterior periods |
| 15,0,15 | 6 | depths 2 and 5, all exterior periods |
| 0,9,18,9 | 8 | depths 4 and 8, all exterior periods |
| 0,13,4,13 | 8 | physical tree at K = 8 |
| 2,2,10,10 | 8 | physical tree at K = 8 |
| 9,11,11,9,7,7 | 12 | depths 4 and 10, all exterior periods |
| 9,15,15,9,3,3 | 12 | depths 3 and 9, all exterior periods |
| 9,16,12,16,9,2,6,2 | 16 | first difference argument below |
| 9,10,3,3,10,9,8,15,15,8 | 20 | depths 5 and 15, all exterior periods |

These are nine presentations. The count makes no claim of independence under the dynamics. For the six repeating graphs the proof also applies to a nonperiodic exterior supplying the same prescribed tail forever.

### The eight-site ring at K = 16

Starting inside the exact wave, walk back towards the physical edge. At the first difference record both the raw p and the preceding demand. Agreement everywhere cannot give a physical cut. Advancing four rounds and two sites preserves the wave and demands, so it suffices to consider differences at j = 0,1. In both alignments there is no physical contact at depths 0 through 8. Consequently a first difference has at least nine inverse steps available, counting the differing site.

I tagged the first step through those nine inversions and retained every possible first choice, including the unchanged one. A changed choice can occur only at times 5,13 for j = 0 and 4,5,12,13 for j = 1. Requiring the output to equal the next chosen p gives the cases below. Each listed depth counts further steps from the preceding demand. At every smaller depth the test for physical contact fails.

| j | Changed times | Extinction depth |
| -: | - | -: |
| 0 | 5 or 13 alone | 13 |
| 0 | 5 and 13 | 11 |
| 1 | (4,5) or (12,13) alone | 33 |
| 1 | both pairs | 18 |

This uses exact 16-step closed walks. It leaves longer exterior clocks for this ring undecided.

## 5. A physical prefix which transmits 9s

At K = 3 the complete physical graph has 22,656 vertices and 22,724 edges. Repeated deletion of vertices missing an incoming or outgoing edge leaves 12 vertices. Nine form a spatial cycle with repeating sums

    5 18 4 8 1 15 4 0 5.

This wave shifts left three positions per round and has no reflection axis. A prefix of 34 columns including column zero feeds it. A self-reproducing finite center between two oppositely oriented copies would require a separate proof.

The other three vertices are time rotations of a self-loop transmitting 9. The JSON gives all three rows of a 53-column physical prefix and independent scans of the prefix check the return. Its cut states in order are

    (10,1,4,3,1)   (−1,0,5,2,2)   (10,1,2,5,1).

Write c = f + 2F. A mixed 9 cut with code c has u = 10 for f = 1 and −1 otherwise, h = 7−F and reverse growth input 1−f. The forward and reverse carries are opposite at every substep. A 9 passes both carries through and gives a new 9 in the aligned sum row. The physical prefix therefore supports the codes (9,10,5) at any distance along that run.

### Why this particular prefix cannot close around a finite center

Remove the matching exterior and trim the paired outer 9s from the remaining symmetric core. An entirely 9 core cannot meet opposite growth carries, since the forward carry would pass through unchanged. With W the trimmed width and d the number of newly exposed 9s on each side, the next width is W' = W + 1 − 2d. The existing padding survives. We can start with arbitrarily much of it because the cut transmits 9s in both directions.

Use the first k sums of this trimmed core, extending through the far padding if necessary. Keep the phase of the three-round exterior. From these sums generate all output prefixes allowed by the forward table, allowing unconstrained inputs from farther inside. For an output with j initial 9s, truncated at k, the remaining k−j sums must begin the next prefix. We have j ≤ d. If all k sums are 9, any next prefix is allowed.

I assign the edge cost 2j−1 and represent the possible completions of the next prefix by a tree of zero-cost edges. Remove prefixes without a continuation. At each length below, Bellman-Ford gives integer potentials D satisfying D(v) ≤ D(u) + cost(u,v). The sum of the actual path costs through round t is bounded above by W₀−W_t. Since the potential is bounded, only finitely many edges can have positive integer slack. Every infinite trajectory must eventually use only equality edges. Delete all other edges, trim both ends, then extend each surviving prefix by one arbitrary sum. This refinement is legitimate because the restriction holds on an eventual tail of the same trajectory.

| k | Prefixes by phase with a continuation | Prefixes after the equality test |
| -: | - | - |
| 3 | 69, 83, 53 | 22, 10, 13 |
| 4 | 48, 15, 59 | 36, 9, 39 |
| 5 | 85, 23, 119 | 56, 14, 21 |
| 6 | 0, 0, 0 | 0, 0, 0 |

Thus no finite symmetric center can supply this mixed interface forever, even with aperiodic center dynamics. This argument requires the fixed mixed interface throughout.

## 6. Three self-reproducing centers

The following rows are raw sums. With the indicated mixed interface one GSSS round sends each center to the next center in the same group with d additional 9s on each side. The last row of each group returns to the first.

| Group | c | Center | d |
| - | -: | - | -: |
| A | 14 | 10,11,0,11,10 | 0 |
| A | 1 | 8,4,17,17,4,8 | 1 |
| A | 1 | 8,7,18,7,8 | 0 |
| A | 14 | 10,14,1,1,14,10 | 1 |
| B | 10 | 15,3,16,16,18,16,16,3,15 | 1 |
| B | 2 | 18,8,3,1,1,3,8,18 | 0 |
| C | 5 | 3,15,2,2,0,2,2,15,3 | 1 |
| C | 13 | 0,10,15,17,17,15,10,0 | 0 |

For each row the verifier scans the growth carry from f through the center and requires it to exit as 1−f. It appends the high digit u−f+(1−f) and forms the reflected sums. At each stay it scans from F_j, checks the exit h_j and forms the reflected sums again. This proves the table with zero initial padding. The mixed 9 identity proves the same formula by induction for every padding length. As an independent check I used a separate legal exterior for each row and replayed four ordinary decimal additions at each of four padding lengths, for 32 tests in all. The individual exteriors need not evolve into each other.

A common returning exterior with these carries would suffice for a Lychrel seed. Start with at least two padding 9s on each side. At growth, opposite carries on consecutive 9s give unequal opposite digits 0 and 9 even after the alignment shifts by one. At stays one such pair suffices. The two padding runs persist and grow. An initial number realizing the sums exists by splitting each pair within 0 through 9 and halving the even middle sum when present. Any pair summing to 9 already makes the initial number nonpalindromic.

To test a candidate exterior I start inversion at its first padding 9. Its code forces that column to be 9. If the prefix has n columns including column zero, this cut is at index n and physical contact must occur after n inversions. For A the all-period test finds no contact through n = 9, for B and C through n = 11. The last layer in each test crosses the chosen size limit. For B and C at K = 6 the full inverse search closes after 21,762 time-rotation classes each, with no contact. The tree and layer results also exclude K = 2,4,8,10 for B and C and K = 4,8 for A.

## 7. What remains

The smallest unexcluded common return for each of A, B and C is K = 12, or 48 additions. My direct search modulo time rotation passed a limit of 1,750,000 distinct states at column 5 for that clock. I make no inference from that cutoff.

For a more economical test I would represent the physical side by a graph on the successive phases of a single column, as in the inverse calculation, and join the two graphs by compatible carries at one cut. For example, B needs the code sequence (10,2) repeated six times, so an accepting walk must close at its own starting phase after 12 rounds. A repeated graph on the joined demands could exclude arbitrary widths. A positive result needs a traced cyclic sequence of exterior rows and an ordinary decimal replay of the complete construction.

## 8. Comparison with the earlier GS search

The quoted report concerns the two-addition GS clock. I compared the 15 extinctions from the first pass with the later records. Those 15 account for 29 ordered histories. The [completed handoff](agent_results/canonical-29/2026-12-18_0016_agent/HANDOFF.md) treats 29 representatives and 55 orders, overlapping that first pass. Adding the two earlier exclusions (2,2) and (5,11) accounts for all 31 representatives and 58 orders. The peaks of (0,2) did not continue. Its graph became empty at depth 107. The later record gives depth 133 for (1,5).

This comparison uses the saved records. I did not rerun the agent's large search. Its result concerns the exact 48-pair return for w5_I0. A 12-round GSSS return has 48 individual additions and a different growth law.

## Reproduction

The [program](gsss_reach.cjs) reads the [recorded results](gsss_reach.json) and makes no changes to the workspace. From the repository root run

    node research/gsss_reach.cjs verify
    node research/gsss_reach.cjs full

The first checks the local inverses, three-round graph, drift proof, center replays, six repeating strips and 16-round first differences. The second also recomputes the physical trees and layers, the symmetric six-round classification, the full six-round inverse closures and the bounded all-period prefix tests. The exploratory twelve-round cutoff is separate from the certificate.
