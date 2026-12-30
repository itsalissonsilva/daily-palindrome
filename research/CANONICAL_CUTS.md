# Testing the last 31 block pairs against the decimal edge

[Previous argument](CLOSED_CLOCK.md) · [Checker](canonical_cuts.cjs) · [Counts and surviving pairs](canonical_cuts.json) · [Original blocks](clock_blocks_21.json)

**Decimal Lychrel existence remains open.** For the exact 48-pair return with the five-position center, I excluded two of the 31 remaining cases at every width. There are now 29 cases up to exchange of the two normalized halves, or 55 ordered histories from the earlier list of 332. I found no closed connection to the physical 17.

I also tested the remaining block alphabet together at the physical edge. The earliest positions still open are 34 for an odd pin and 33 for an even pin, with columns numbered from zero. The alignment refers to the wave residue. The [cut lemma](PIN_CUT.md) distinguishes the fixed pin from the initial length of a moving prefix.

## Identifying demands with the same continuations

A demand \(z=(u,F,r,h,e)\) specifies the growth code, the outgoing forward stay carry and the two incoming reverse carries. Its last entry is the outgoing forward growth carry when specified, or 2 when free. Let \(P(z)\) be the set of legal raw sums \(p\) given by the [backward equations](BACKWARD_WAVE.md). The map

\[
 z\longmapsto (u,F,h,P(z))
\]

identifies 248 locally liftable demands with 128 classes. This is safe for any number of further inverse steps. To see why, write \(b=\mathbf 1_{p+r\ge10}\) for the outgoing reverse growth carry and \(f\) for the outgoing forward growth carry. Then \(p-u=10b-f\). The four values \(0,-1,10,9\) distinguish the four bit pairs, so \(u,p\) recover both carries even when the input \(r\) has been forgotten. Once the next raw sum is known, the remaining inversion uses \(u,F,h,p,b,f\) only. Thus two representatives have the same raw lifts and the same possible preceding demands. The checker compares the entire inverse table for every representative, every legal lift and all 19 next sums.

At the physical end there is a separate question about the forgotten bit. For the known three-column cycle the checker verifies that representatives agree on compatibility in all four phases. For a longer physical strip I allow a class if **any** compatible representative belongs to it. This convention preserves every genuine match, which suffices when proving emptiness.

### How far a single demand can be compressed

For one fixed pair time, allow each successive column toward the exterior to specify its current and next raw sums \((p,y)\). Regard a demand as accepting a word of such pairs if it admits a chain of inversions reading the word. This definition leaves other pair times free. **There are exactly 124 distinct nonempty languages of positive length**, plus the empty language.

Indeed, the four classes with \(u=-1,F=0\) or \(u=10,F=1\) have no outgoing inversion. For \(u=-1\) the join is \(q=v+10\) and cannot have forward carry zero unless \(v=-1\) and the incoming forward carry is zero, which is forbidden. For \(u=10\) the join is \(v-1\) and the opposite argument applies. The remaining 124 classes give an upper bound by the equivalence already proved.

For the lower bound let \(D_z\) consist of all \((p,y)\) with a legal inversion from \(z\), and let \(D_z^{(2)}\) consist of all \((p,y,p',y')\) obtained by appending a pair from \(D_{z'}\) for some output \(z'\) of that inversion. The checker constructs and sorts these sets, removing duplicates. There are 117 distinct first sets and 125 distinct second sets, including the empty set. Thus two columns distinguish all 124 live classes even without reading the last output demand. Any coarser equivalence preserving these labelled words would lose information. A calculation using restrictions from neighboring times could still compress further.

## Two tests for width

**Fixed pair.** I build a graph of 48 temporal slices with the prescribed block in each half. At each step I split by the raw sum, take all legal inverses and delete vertices with no incoming or outgoing edge. A merge requires equal labelled neighborhoods, checked by comparing the complete lists. To limit memory during periodic pruning, I assign at most 128 colors to the possible starting vertices. The forward and reverse passes retain edges supported by a common color. Distinct starts can share a color, so the test may retain extra edges. A true closed walk always keeps its own start color. I use only empty results for exclusion.

With an odd pin at \(m\), the input is at \(m-4\) and the pending site after \(d\) inversions is \(m-4-d\). At \(m=d+6\) this is physical column 2. Beginning at depth 26, which corresponds to the previous lower bound 32, I propagate the four possible physical phases at once. An entry \(a\) in the data means all four shifts have disappeared by the first \(a\) consecutive pair times. The second entry tests the opposite order of the normalized blocks. For a diagonal pair the orders coincide.

If the graph vanishes at depth \(D\), a pin at \(m\ge D+6\) would already have required a path through that graph. Each smaller admissible pin has been tested directly. This gives an arbitrary-width exclusion. The table uses block indices, distinct from the seven original parent choices.

| Blocks | First empty depth | Earlier odd pins checked in each applicable order | Longest test to extinction |
| :- | -: | :- | -: |
| \(2,2\) | 41 | 32 through 46 | 6 pair times |
| \(5,11\) | 35 | 32 through 40 | 6 pair times |

For \((2,2)\) there were 3,332 edges one layer before extinction. The graph for \((5,11)\) had 1,755. No estimate of their subsequent growth is needed.

The case \((5,11)\) leaves only \((5,9)\) or its reverse when one half has the longer late change and the other has the early change alone. In particular, at time 3 of the normalized early half, the raw sum on \(m-3\) must be 14. Both options previously gave 10 at time 6, so that later sum alone could not distinguish them.

**Shared physical test.** All 31 cases use just 13 block indices, \(0,\ldots,11,20\). I permit a fresh choice at each 24-pair transition. A real history is included even though the graph also admits sequences that violate the required block pairing. Complementing the next raw sum at each normalized block boundary is necessary. After 20 backward steps, the pending site is \(m-24\). The shared graph has 6,116,313 edges.

I construct the physical graph independently from the [84-letter rule](GLOBAL_CARRY_REACHABILITY.md), beginning with the forced three-column four-cycle. A physical letter fixes \(u,f,F,h\) and a set of possible \(r\). Extending a column fixes its present and next raw sums, and retains every compatible reverse input. I compare both graphs at the same site from pair time 7 onward. The table gives the first path length with no match for each exterior phase shift. Counts in the data start with paths of length two and include multiplicities.

| Odd pin | Shift 0 | Shift 1 | Shift 2 | Shift 3 |
| :- | -: | -: | -: | -: |
| 32 | 11 | 11 | 10 | 11 |
| 33 | 12 | 12 | 12 | 12 |

These tests cover every possible first odd pin and the adjacent odd pin supplied by a first even pin at the preceding site, subject to the tested positions. I use the previous bound for earlier sites. No still earlier alignment is inferred by dropping controls.

## What remains

The calculation starts with the 31 representatives in [the previous data](closed_clock.json). In the new data, each entry under **extensions** gives two block indices, the edge counts in order from depth one and the physical extinction lengths in order from depth 26. A nonzero terminal edge count is a computational stopping point. For \((3,10)\) a separate run using the original inverse implementation with the same compression reached depth 46. The record **reference** keeps all eight phase results for each finished physical test instead of their two maxima. They exclude odd pins 32 through 51 in either order, leaving 52 as the first open position for that case. The shared width calculation applies to all 31 cases, while the deeper individual runs cover a subset. The record **remaining** includes every case without an all-width exclusion.

The following commands run the small checks, replay the individual exclusions, rebuild the shared graph and reproduce all recorded calculations. The last command extends a selected pair with a depth limit and an edge limit. The larger calculations can require substantial time and memory.

~~~powershell
node research/canonical_cuts.cjs verify
node research/canonical_cuts.cjs fixed
node research/canonical_cuts.cjs physical
node research/canonical_cuts.cjs full
node research/canonical_cuts.cjs extend 5 9 60 2000000
~~~

The small checks include a positive control that follows the actual ring through five inverse layers and a physical path whose first failure is deliberately at time index 4. These are computational arguments without formal verification. For a witness one still needs a common closed path through all 48 pair times with the physical edge in ordinary coordinates and an exact decimal replay. Emptiness for this construction alone would leave other clocks and interiors open.
