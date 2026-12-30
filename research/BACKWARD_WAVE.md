# Backward extension of the five-position wave

[Checker](backward_wave.cjs) · [Physical half-line and insertion](GLOBAL_CARRY_REACHABILITY.md) · [Cut lemma](PIN_CUT.md)

I obtain a restriction on every physical connection to this wave, including connections with a longer clock. Decimal existence remains open. The argument reconstructs possible histories from the right and compares them with a direct digit calculation from the left. I use no assumption about the catalogue of 1,144 exterior states.

## Statement

Number columns from zero at the units end. A pair consists of growth and stay. Assume the physical half-line keeps the outer 17 at the beginning of every pair and is eventually equal, from column \(m\) onward, to the exact moving wave for all subsequent times. The wave starts at some spatial and temporal translate of the ring
\[
 I_0=(9,11,14,12,14,11,9,7,4,6,4,7).
\]
A pin includes the wave carries. For equality of an entire raw tail these follow by the [pin argument](AGENT_GAP_REVIEW.md). Shifting by eight pairs translates the ring by two places. Choose the time origin so the pin has spatial residue 0 or 1. I call these even and odd alignments. The parity is that of the ring residue, independent of the absolute column number.

**Backward extension theorem, computational form.**

| Condition | Even alignment | Odd alignment |
| :- | -: | -: |
| First possible column \(m\) allowed by the calculation | 26 | 27 |
| Minimum intervening columns after any exterior with four-pair periodic raw sums | 18 | 19 |

These are lower bounds. Attainability at equality is open. Every even pin gives an odd pin one column farther in, and an odd pin can be moved inward two places at a time. Thus it suffices to exclude the odd pin at 26 for the first row, and 18 intervening columns before an odd pin for the second. The bounds apply to a 48-pair history, any integer multiple, and even a nonperiodic exterior that ultimately supplies this fixed wave. I do not impose closure of the exterior after 48 pairs. This relaxation is valid for exclusion. A surviving path in a relaxation would need a separate construction and replay.

The column \(m\) is a fixed spatial location. The moving prefix length \(n\) in a return need not equal it. In particular this does not exclude all prefixes of lengths 19 through 25. Nor does it imply that every decimal Lychrel number would have a periodic interior.

## A backward step

Use \(f,b\) for outgoing growth bits and \(F,H\) for outgoing stay bits, first in increasing and then in decreasing column order. For sum \(p\) write \(u=p+f-10b\). Let \(\tau\) interchange \(-1,10\) and fix all other codes. The join is \(q_j=u_{j-1}+\tau(u_j)\), including \(q_0=8\) at the physical edge with \(u_{-1}=0\).

At column \(j\) the right side supplies a tuple \((u,F,r,h,e)\), where \(r=b_{j+1}\), \(h=H_{j+1}\), and \(e\) specifies \(f_j\) or allows either bit. For proposed sums \(p,y\) at this and the next pair time compute
\[
 b=\lfloor(p+r)/10\rfloor,\qquad f=u+10b-p.
\]
Require \(f\) to be a bit compatible with \(e\). A reset requires its own bit, while 9 requires the previous bit to equal \(f\). For the preceding forward stay bit and the current join the inverse is
\[
 \ell=(y\bmod 2)\mathbin{\rm xor}h,\qquad
 q=(y-\ell-h)/2+5(F+H),\qquad v=q-\tau(u).
\]
Try the two choices of \(H\). Check the range of \(q\), both stay thresholds and the code range. The demand on the next column to the left is
\[
 (v,\ell,b,H,\ f\text{ if }p=9\text{ and free otherwise}).
\]
It must admit a raw lift. A mixed run with code \(-1\) requires forward stay bit 1, since the first join is at least 10 and subsequent ones are 9. Code 10 similarly requires bit 0, since the first join is at most 8. These are necessary tests for a physical row. The pin itself has fixed raw sums and gives a unique preceding demand at each of the 48 times. The checker verifies this in all 12 translates.

## Keeping the same history across columns

I keep a graph with 48 time slices. Edges advance one pair, including from 47 back to 0, and carry the demands just defined. At the first cut each slice has one edge. On adding a column I split a vertex \(x\) into \((x,p)\) for each allowed current sum. An old edge \(x\to x'\) can become \((x,p)\to(x',y)\) only with the output of the backward step for precisely these values. This enforces a common raw sum at the overlap of two consecutive steps.

At each stage I remove vertices without predecessors or successors until stable. An indefinitely continuing physical history retains a tail after this operation, since a finite graph admits only finitely many rounds. I also merge vertices within one time slice when they have the same outgoing labelled neighbors, or the same incoming labelled neighbors. Every old path projects to a path after a merge. The program compares complete sets of neighbors and labels, with integer range checks on the encoding. For the two-column calculation the retained raw sums are part of the labels too.

Induction now takes a true history to a path in every retained graph. In particular a finite interval with no compatible path rules out an infinite history. This uses all 48 slices in constructing the graph even when the final contradiction occupies only a few consecutive times.

## Meeting the physical edge

I use an independent digit calculation for the first three columns. The extra leading 1 from growth pairs with the units digit 7. The growth join at zero is therefore 8. Starting with \(17,x,y\), allow arbitrary reverse bits into column 2 on both additions, and keep transitions with next outer sum 17. Pruning leaves only the cycle
\[
 (17,13,14)\to(17,5,0)\to(17,6,11)\to(17,8,17)\to(17,13,14).
\]
There are two reverse-bit choices per edge. I then add five columns to these histories by ordinary forward addition with both reverse inputs free at the new edge. After pruning, the four edge counts are \(26461,26608,25575,26134\).

For an odd pin at 26, the backward calculation adds columns 25 down to 8. Its 987,952 remaining edges constrain column 7. Match \(u,F,r,h\) there exactly, and require the actual \(f\) when the right side specifies it. Begin at pair time 7 with all vertex pairs. At every subsequent step retain a destination pair exactly when a retained source pair has two compatible edges leading there. The numbers of distinct destination pairs are as follows.

| Exterior shift | Counts on successive steps |
| :- | :- |
| 0 | 1086223, 151198, 24476, 3741, 458, 67, 7, 1, 0 |
| 1 | 1085436, 149484, 24176, 3648, 420, 53, 6, 0 |
| 2 | 1051161, 145565, 23335, 3580, 445, 51, 5, 0 |
| 3 | 1073077, 147393, 23678, 3591, 428, 63, 7, 0 |

Every shift reaches the empty set. This is the contradiction at the physical edge. The counts measure compatible pairs of graph vertices. They do not count decimal seeds.

## Arbitrary exterior length

Suppose the prefix through \(j\) repeats in raw sums every four pairs. On its last column \(u,f,F,H_{j+1}\) repeat every four pairs as well. To see this, the exterior determines \(f\) by a forward scan. Starting at the outer 17 with its fixed join 8, use the current raw sums, next raw sums and previous code. At a new site \(p\), the forward bit is known. The unknown reverse growth bit changes the join by one, and the reverse stay input changes the output by at most one modulo 10 when the join is fixed. Explicitly the next sum modulo 10 equals
\[
 2(u_{\rm prev}+p+b-10f)+F_{\rm prev}+H_{\rm next}\pmod {10}.
\]
The four choices of \((b,H_{\rm next})\) have distinct offsets \(0,1,2,3\). Thus \(u,F,H_{\rm next}\) are determined inductively. The growth bit \(b_{j+1}\) returning from beyond the cut may still vary.

At distance 18 from an odd pin I relaxed the incoming cut to any such repeating data. Starting at time 7, keep every path whose specified bits and codes are consistent at equal times modulo four, leaving \(r\) unrestricted. The path counts through ten steps are
\[
 10336,\ 44531,\ 194336,\ 772122,\ 69988,\ 7316,\ 716,\ 75,\ 10,\ 0 .
\]
A second check starting with the 22,599 physically reachable four-pair cut histories from the [earlier calculation](GLOBAL_CARRY_REACHABILITY.md) gives destination counts \(3056364,252869,22225,1873,153,10,0\). No bound on the number of columns before this cut enters the argument.

## What can enter the final columns

The same backward calculation can remember the actual raw sums next to the pin. For the one-column test I keep the first free sum on each edge through eight extensions without merging vertices. The results give a constraint on any possible physical pin since the preceding bounds already guarantee enough room.

| Alignment | Pair times | Only possible changes at \(m-1\), in order |
| :- | :- | :- |
| Odd | 13, 37 | \(6\to15,\ 12\to3\) |
| Even | 5, 6, 7 | \(8\to17,\ 10\to1,\ 13\to4\) |
| Even | 29, 30, 31 | \(10\to1,\ 8\to17,\ 5\to14\) |

In each three-time row of the table, the possible bit masks with the first time as the least significant bit are \(0,3,5,6\). This follows by following consecutive edges through the three slices and recording the raw changes. In particular the number of changes is even in **each** group, including when the exterior does not repeat after 48 pairs. No isolated change can begin an even-aligned connection.

For an exact 48-pair return take the first column from which the raw wave agrees forever. This is also a carry pin by the pin argument. At least one change in the table must occur or the pin could move one site to the left. Thus at most three nonempty patterns are possible at an odd first pin and at most fifteen at an even first pin. These bounds are on the single adjacent column. They provide no bound on the number of exterior histories.

### Two adjacent columns

At an odd pin take the ordered pair of raw sums at \(m-1,m-2\), with the inner one first. Compare it with the ring in two blocks of 24 pair times, complementing the second block to express it in first-block coordinates. The only variable times are as follows.

| Pair time in block | Reference pair | Alternative |
| :- | :- | :- |
| 5 | 8, 8 | 8, 17 |
| 6 | 14, 10 | 14, 1 |
| 7 | 12, 13 | 12, 4 |
| 11 | 18, 0 | 18, 9 |
| 12 | 9, 3 | 9, 7 |
| 13 | 6, 15 | 15, 6 |

I retain both sums through the backward steps and read the consecutive edges from time 5 to 13 in each half. The 11-column test leaves 13 patterns per block. For the longer calculation, vertices may merge only when their labelled neighbors agree including both sums.

After 18 backward steps there are 1,052,366 labelled edges and just **seven** patterns per block. The table records sets of times at which the alternative pair occurs.

| Changes at times 5, 6, 7 | Changes at times 11, 12, 13 |
| :- | :- |
| None | None |
| None | 12, 13 |
| None | 11, 12, 13 |
| 6, 7 | 12, 13 |
| 5, 7 | None |
| 5, 7 | 12, 13 |
| 5, 7 | 11, 12, 13 |

This sharpens the even case. Move an even pin one site inward to the adjacent odd pin at the same time origin. The first member of the ordered pair must now be standard at every time, eliminating every row with a change at 13. This leaves only the empty pattern and the pair of times 5 and 7. Thus an **even first pin** in a 48-pair history requires one of the three nonempty choices
\[
 \{5,7\},\qquad\{29,31\},\qquad\{5,7,29,31\}.
\]
For an **odd first pin** there are at most \(7^2-2^2=45\) two-column histories. At least one half must change its first member at 13 in normalized coordinates. Otherwise the adjacent column is itself permanently part of the wave. These counts are upper bounds, since consistency between blocks could eliminate further cases. No periodicity assumption was needed for the seven individual patterns.


### A finite list of 48-pair demands

For an exact 48-pair return I can carry the reconstruction one column farther. Each of the 49 ordered choices from the seven rows forces a unique history of demands at \(m-3\) if it extends. The [machine-readable list](backward_wave_49.json) gives all 49, including the standard wave as a control. The entries are conditional requirements. A choice can satisfy these local checks and still have no continuation.

For each time take the two raw sums and their successors from the proposed two-column history. Apply the inverse twice from the pinned demand. In ambiguous cases keep a demand only if it occurs at this time in the 11-column graph, where I mark the demand produced after the second step and retain it through all later steps. For example, at time 34 one alternative gives either \((5,0,0,0,1)\) or \((10,0,0,1,1)\). Only the latter is present in the longer strip. The checker verifies uniqueness at all \(49\cdot48\) positions and distinctness of the resulting demand words.

In the file, `first` and `second` list changed times relative to their 24-pair blocks. The arrays `a` and `b` are raw histories at \(m-1,m-2\) in the original coordinates. Each entry in `demands` is \((u,F,r,h,e)\) for \(m-3\), with 2 meaning free in the last coordinate. For an even first pin use the adjacent odd pin as the origin. After excluding the all-standard control there are 48 histories for the two alignments combined. This reduction is specific to a single 48-pair return. The seven-pattern restriction itself applies on successive blocks even if their choices vary.

## Consequences for construction

A 48-pair witness in this family would have a leftmost pin. The first locations still allowed are 26 for even alignment and 27 for odd alignment. One unrestricted odd-pin calculation at 27 covers both, with the two free columns taken from the seven-pattern table in each half. It should allow the physical edge to determine all intervening sums. The 45 and three cases above concern first pins. When testing a deeper pin without requiring minimality, keep the all-standard choice as well. Matching two adjacent columns is necessary but does not construct a full history.

The remaining proof obligation is to reach the physical edge from one of these histories at some depth, or to exclude that connection independently of depth. The new bounds do not prove an obstruction for all widths. An actual closed connection can be converted to a finite decimal return by the cut lemma and checked with the [decimal verifier](check_seam_witness.py).

## Verification

This is a finite computational proof in JavaScript with integer counts and bit sets. The checker verifies the raw and carry translation, performs direct local forward checks and keeps the true periodic ring as a positive control through the same graph operations. The three-column calculation uses digit addition with the new leading digit. The full run rebuilds the graphs and checks the emptiness claims. The optional audit also constructs the physically reachable four-pair histories. Run from the repository root. The local option skips the large graphs.

~~~powershell
node research/backward_wave.cjs local
node research/backward_wave.cjs menus
node research/backward_wave.cjs
node research/backward_wave.cjs audit
~~~
