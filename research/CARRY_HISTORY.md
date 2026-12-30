# Temporal carries at the nine-column boundary

20 December 2026 · [Checker](carry_history.cjs) · [Results and finite examples](carry_history.json) · [Four-pair arithmetic](../formal/Continuum/CarryHistory.lean)

**The existence of a finite seed is open.** I found three possible eventual histories when the reverse stay carry entering the outer nine columns has period at most seven pairs. For each history I can remove the exterior and give a partial map on symmetric middle words. The same middle evolves through all four pairs. One observation at the end of the block detects exactly whether all the required reverse inputs were supplied.

## 1. Which histories survive

I use the [outer carry conventions](OUTER_CARRY.md). Columns start at zero at the units end, \(p_j\) is the sum of the two opposite digits before growth, and \(q_j\) is the corresponding sum before the stay. Write \(b_j,H_j\) for the carries leaving column \(j\) toward the exterior on growth and stay. The two bits entering columns 0 through 8 are \(b_9,H_9\).

One pair is one growth followed by one stay. The [forced triples](THREE_BOUNDARY.md) in order D, A, B, C are

    (17,13,14)   (17,5,0)   (17,6,11)   (17,8,17).

**Temporal restriction, computer assisted.** Suppose a physical orbit continues through these triples indefinitely and \(H_9\) eventually has a period of at most seven pairs. After a finite transient the following table is exhaustive. I label each case by its shortest stay word starting at D. A bit string in the table always starts at D, even when the argument below starts a block at B.

| Case | \(H_9\) | \(b_9\) | \(p_9\) | \(H_{10}\) | Restriction on \(b_{10}\) |
| - | - | - | - | - | - |
| 0 | 0000 | 1010 | 12,9,10,2 | 1100 | 0 at A |
| 1 | 1111 | 1010 | 9,8,17,8 | 0110 | 1 at D |
| 0001 | 0001 | 0110 | 9,12,11,7 | 1001 | 0 at D |

The first ten sums are fixed in each phase. The B rows, denoted by \(P\), are

    0       17 6 11 4 7  2 12 11 9 10
    1       17 6 11 2 10 16 18 16 5 17
    0001    17 6 11 4 7  2 12  9 1 11

The other rows are in the field `rows` of each saved case. No period was imposed on the growth carry, on the nine sums or on any deeper column. This is a necessary condition under the stated assumption on \(H_9\). A perpetual alternating orbit with longer or aperiodic outputs is outside that assumption.

### How I kept consecutive interior states consistent

Start after column 2 with one vertex in each phase, edges to the following phase and the four [cut records](OUTER_CARRY.md#verifying-the-longer-ties) on those edges. A record \((u,f,F,H,M)\) gives the preceding growth code, the two outgoing forward bits, the required reverse stay bit and the set of allowed reverse growth bits. For each edge \(v\to w\), add a column whose present and next sums are \(x,y\). For reverse bits \(r,h\) from one column deeper, require

\[
 b=[x+r\ge10]\in M,\qquad q=u-f+b+((x+f)\bmod10),\qquad
 [q+h\ge10]=H,\qquad y=((q+F)\bmod10)+((q+h)\bmod10).
\]

The new edge goes from \((v,x)\) to \((w,y)\). Its label is
\((x+f'-10b,f',[q+F\ge10],h,\{r\})\), with \(f'=[x+f\ge10]\). The table combines the allowed \(r\)'s when the other fields agree. Thus the next pair must start with the sum the previous pair produced, even in a column beyond the observed boundary.

After each extension I retain the edges inside strongly connected components containing a cycle. An infinite path in a finite graph eventually stays in one such component. The finite initial segment lost at one depth does not matter, since the argument uses finitely many depths and the width of an alternating orbit grows. This reasoning permits a different transient at each depth.

The graph through column 8 has 110,145 vertices and 206,661 edges. For each primitive binary word of length \(k\) I include the position in that word in the graph, keeping edges whose required \(H_9\) equals the current bit. Rotations by four pairs give the same test. Each retained component at this stage is a cycle, a property the checker verifies by counting all outgoing edges. For periods dividing four there are 36 cycles in total. I then extend the graph six times with no condition on the new bits.

| Least period | Words up to rotation by four | Words still possible after columns 8, 9, 10, 11, 12, 13, 14 |
| - | -: | - |
| 1 | 2 | 2,2,2,2,2,2,2 |
| 2 | 2 | 2,1,0,0,0,0,0 |
| 3 | 2 | 0,0,0,0,0,0,0 |
| 4 | 12 | 11,8,4,3,2,2,1 |
| 5 | 6 | 3,0,0,0,0,0,0 |
| 6 | 18 | 6,1,1,1,1,0,0 |
| 7 | 18 | 7,0,0,0,0,0,0 |

Projection of every surviving vertex onto columns 0 through 9 gives a single row per phase per signal. Substitution in the column equations gives the bit table in section 1. This step does not prove that any component extends all the way to a finite reflected center.

## 2. One observation decides a whole block

Take any B row \(P\) above and form the full word \(P\,X\,P^{\rm rev}\). Here \(X\) is any finite symmetric word of sums from 0 to 18, with even central sum at odd length. The empty word is allowed. Splitting each sum into ceiling and floor halves with the larger digit at the leading end realizes a decimal integer.

**Return lemma.** Start at this row and take four pairs, in order B, C, D, A. Then \(p_9\) at the next B equals the last entry of \(P\) if and only if all four \(H_{10}\)'s and the one specified \(b_{10}\) in section 1 are correct. In that event all ten sums agree in each intermediate phase and the next row begins with \(P\).

**Proof by finite arithmetic.** Give the ten columns independent incoming bits \(r=b_{10},h=H_{10}\) in each pair. Normalize the ten sums from the units end with input 0 and from the opposite direction with input \(r\). Pair the first low digit with 1 and each subsequent low digit with the previous high digit. Normalize that row in the two directions with inputs 0 and \(h\), adding the emitted digits at equal positions. The outer sum remains 17 at the four growth inputs for every choice. Thus all four pairs really have the indicated widths.

There are \(4^4=256\) input words per row. Exactly eight give the specified final sum. In B,C,D,A order the possible words are

| Case | Stay inputs | Growth inputs, with `*` free |
| - | - | - |
| 0 | 0011 | `***0` |
| 1 | 1001 | `**1*` |
| 0001 | 0110 | `**0*` |

The eight choices differ only in the growth bit at a non-9. The computation checks the equivalence for every input word and also checks all four output rows on success. Completeness follows because every real middle supplies one of those words. A different word might still allow the outer triple to survive for a while.

## 3. The update on the middle alone

In case 1 replace every entry of \(X\) by \(18-x\) while working on the middle, and complement it back on exit. This also complements every carry, since \(18-x+1-c=19-(x+c)\). In this orientation the forward stay bit entering the middle is zero at all four phases in all three cases.

Let \(E(X,c)=(d,r)\) be ordinary normalization from left to right, returning the digit word and final bit. Put \(S(d)=d+d^{\rm rev}\) entrywise. At each of the four phases use the indicated adjacent sum \(x\), forward growth bit \(f\) and required stay bit \(h\), in B,C,D,A order.

| Case | \(x\) | \(f\) | \(h\) |
| - | - | - | - |
| 0 | 10,2,12,9 | 1011 | 0011 |
| 1 | 1,10,9,10 | 0111 | 0110 |
| 0001 | 11,7,9,12 | 1011 | 0110 |

Compute

\[
 (d,r)=E(X,f),\qquad Q=S(d\,[(x+r)\bmod10]),\qquad
 (a,b)=E(Q,0),\qquad X'=S(a).
\]

The appended digit comes from the reflected copy of the adjacent sum, which enters the middle when growth shifts the pairing. Reflection gives the two outgoing bits \(r,b\) toward the exterior. The forward bits in the table follow by scanning the prescribed exterior. Each successful pair adds one position to the middle.

**One bit per pair suffices.** When \(x\ne9\), require \(b=h\). When \(x=9\), require only \(r=0\). To see why, that phase has \(f=1\) and needs \(b=1\). If \(r=0\), the symmetric middle has a low first non-9 from either end. The initial 9s emit zeros in the forward direction, while the opposite digits contributing to \(Q\) are 9s, starting with the appended 9. At the first low reset the forward digit is positive, so \(Q\) starts with some 9s and then a sum at least 10. Thus \(b=1\) by symmetry. An empty or all-9 middle cannot give \(r=0\) on this phase.

Write \(U\) for the four successive updates with these tests. By the return lemma they pass exactly when column 9 returns to its B value. On success the full row becomes \(P\,U(X)\,P^{\rm rev}\) and \(|U(X)|=|X|+4\). Consequently a nonempty collection of legal finite middles on which one of these three maps is defined and closed would prove [decimal existence by alternation](DECIMAL_CONSTRUCTION.md#1-why-alternation-suffices). Conversely any perpetual alternating orbit with eventual \(H_9\) period at most seven gives such a collection by taking its sufficiently late B middles. No separate consistency assumption on the reverse inputs is needed.

## 4. How far a changing signal can be supplied

The C-only signal occurs on long physical histories even though it cannot be supplied by a completely eight-pair periodic half-line.

**Bound for a periodic strip.** Suppose that the raw sums in a prefix repeat every eight pairs, with the forced triples. Count the width from column 0, inclusive. If \(H_9\) is nonconstant, the strip has at most 118 columns. For the C-only signal the bound is 116. These bounds apply to the repeating prefix. They do not require the inputs to that prefix from deeper inside to repeat. In particular any eventual C-only construction has to break eight-pair periodicity somewhere in columns 10 through 116, since columns 0 through 9 are eventually fixed by phase.

**Calculation.** For a cyclic list of eight cut records, append a column by choosing its first raw sum, applying the same column equations at all eight times and requiring the last output to equal the first input. At fixed current and next sums the cut record is uniquely determined from the previous record, retaining both possible growth bits when appropriate. Hence a repeating raw strip gives one such path even if its unresolved bits vary on successive visits. Conversely the calculation admits free inputs at its far end.

There are 377 paths through column 8, of which 371 have nonconstant \(H_9\). I entered all 371 in a depth first search, identifying cuts related by a rotation of four pairs. A repeated cut on the current path would give a cycle in the quotient. There was none among 158,520 visited cuts. Assign height zero to a cut with no continuation and otherwise one plus the largest child height. The two largest heights at column 8 are 109 and 107, giving widths \(9+109\) and \(9+107\). The unique start at height 107 supplies the C-only signal. The checker records the histogram with one count per initial path and reconstructs a longest example in each of these two cases.

**Physical examples.** Use the saved prefixes in `periodic.examples` as \(L\). For any legal symmetric \(X\), start at B with \(L\,X\,L^{\rm rev}\).

| Length of \(L\) | \(H_9\) beginning at B | Guaranteed pairs | Additions |
| -: | - | -: | -: |
| 116 | 01000100 repeated | 81 | 162 |
| 118 | 11011100 repeated | 95 | 190 |

At each addition delete trailing 9s of the known prefix. Its last remaining sum fixes the reverse carry independently of the rest. Growth keeps the remaining length and stay loses one further position. The checker compares the entire guaranteed prefix with the cyclic strip after each pair and counts only transitions leaving at least ten known sums. Thus the growth and stay resets cover column 9 on every counted transition. A longer middle does not extend the guarantee.

I also tried to continue the C-only cut after column 9 with periods of 12 and 16 throughout the strip. Both exploratory searches reached the limit of two million visited cuts without a cycle. The deepest paths visited 215 and 114 cuts respectively, counting the initial cut. These runs give no exclusion at either period. Use `node research/carry_history.cjs --probe 12` or `node research/carry_history.cjs --probe 16` to repeat them.

## 5. Short middle tests and verification

I iterated each partial map on all 209,961 legal symmetric middles of full length zero through eight. For a fixed B prefix this exhausts widths 20 through 28 of that form.

| Signal | Most complete four-pair blocks | One starting middle attaining it | Additions in those blocks |
| - | -: | - | -: |
| 0 | 25 | 9,7,4,14,4,7,9 | 200 |
| 1 | 15 | 1,8,5,6,5,8,1 | 120 |
| 0001 | 12 | 6,0,14,0,6 | 96 |

Each of these middles fails its next return. Loss of this condition says nothing about when a palindrome might occur. The constant signals also have arbitrarily long finite controls from the [known periodic exteriors](DECIMAL_CONSTRUCTION.md#2-a-family-with-a-uniform-proof-for-every-duration), by taking a sufficiently long initial segment at B and reflecting it. In the saved order, the two 20-column exteriors realize cases 1 and 0 respectively, and the 48-column exterior realizes case 0.

Run from the repository root.

    node research/carry_history.cjs
    node research/carry_history.cjs --replay
    Set-Location formal
    lake env lean Continuum/CarryHistory.lean

The first command recomputes the graph counts, the eight-pair heights, the two long prefixes and the finite middle searches. The second repeats the block tests and the 2,502 decimal comparisons alone. The exported function `block(X,bits)` accepts the original orientation of the middle and a case string from section 1. It returns either the next middle or the first phase where the required bit was missed.

Lean checks the local return equivalences in section 2, including the intermediate rows, with only `propext` reported. The interpretation of the two reverse inputs, the reduction to symmetric middles and the argument about eventual components are mathematical arguments here. The temporal graph and strip calculations use the JavaScript checker.

What remains is to exhibit a nonempty family of **finite** \(X\)'s closed under one of the three maps, or to realize a different signal beyond the short-period classification. The length of \(X\) grows by four per successful block, so ordinary repetition of the whole middle cannot be the certificate.
