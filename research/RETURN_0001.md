# First returns for the 0001 middle

20 December 2026 · [Earlier reduction](CARRY_HISTORY.md) · [Checker](return_0001.cjs) · [Certificate](return_0001.json) · [Local Lean proof](../formal/Continuum/Return0001.lean)

**I did not find a nonempty closed family.** I reduced its existence to a first return problem with five possible words. One finite middle realizes all five along the same orbit. The reduction allows an aperiodic sequence of returns and makes no periodicity assumption on the deeper columns.

## 1. Follow one sum at D

In the [0001 case](CARRY_HISTORY.md#3-the-update-on-the-middle-alone), the reverse stay carry into the nine-column boundary is high only at C. The exterior fixes the first ten sums in each phase. The first entry of the remaining symmetric middle is physical column 10, counting from zero. I sample it at D, two pairs after the B checkpoint where column 9 must be 11.

A middle is a finite symmetric word over 0 through 18 with an even central sum when its length is odd. As before, write \(E(X,f)=(d,r)\) for decimal normalization with initial bit \(f\), and \(S(d)=d+d^{\rm rev}\) for entrywise addition. For the experiment extend each pair to a total map on middles by computing

\[
 (d,r)=E(X,f),\qquad Q=S(d\,[(p+r)\bmod10]),\qquad
 (a,b)=E(Q,0),\qquad X'=S(a)
\]

even when a carry test fails. The drive and the required reverse bits are

| Phase | Adjacent sum \(p\) | Forward growth bit \(f\) | Required \(b\) | Additional condition |
| - | -: | -: | -: | - |
| D | 9 | 1 | 1 | \(r=0\) |
| A | 12 | 1 | 0 | |
| B | 11 | 1 | 0 | |
| C | 7 | 0 | 1 | |

Let \(V\) be the composition in D,A,B,C order, with **no carry tests**. A word such as 6456 describes the first entry of \(Y,V(Y),V^2(Y),V^3(Y)\). Consecutive words share their endpoint 6.

**First return theorem.** The following statements are equivalent.

1. A nonempty family of legal finite B middles is closed under the original partial four-pair map \(U\) for 0001.
2. Some finite D middle starting with 6 has an infinite itinerary under \(V\) formed by joining words from
\[
                    66,\quad 646,\quad 656,\quad 696,\quad 6456.
\]
3. A nonempty family is closed under the following partial map \(R\). From a D middle starting with 6, apply \(V\) until the first coordinate returns to 6. Reject if it has not returned after three blocks or if the observed word is outside this list. Otherwise keep the entire resulting middle.

The proof of necessity below is computer assisted. Sufficiency only needs one column of arithmetic. The middle grows by 4, 8 or 12 positions per application of \(R\). Choosing a sequence of words on its own does not prescribe a middle that emits it.

### Why a return word supplies all the carries

The allowed neighboring observations are

| First D sum | Possible next D sum |
| -: | - |
| 4 | 5, 6 |
| 5 | 6 |
| 6 | 4, 5, 6, 9 |
| 9 | 6 |

Take one row of this table and one application of \(V\). At each of the four phases let \(x\) denote the first middle sum and let \(s,t\) be the two reverse inputs from the rest of the middle, on growth and stay. Direct column arithmetic gives

\[
 r=[x+s\ge10],\qquad q=((p+r)\bmod10)+((x+f)\bmod10),\qquad
 b=[q+t\ge10],\qquad y=(q\bmod10)+((q+t)\bmod10).
\]

Here \(y\) is the first sum for the following phase. On D, \(r=0\) implies \(b=1\). Indeed the initial run of 9s must end in a low reset by symmetry. In the growth row each of those 9s gives a 9 and the reset gives a sum at least 10. This includes a run of length zero. With no low reset the premise fails.

Allow all eight input bits independently, subject only to that D implication. In every case where \(x\) at D and the final \(y\) form a listed edge, \(r=0\) at D and the stay outputs are precisely \(1,0,0,1\). The [Lean theorem](../formal/Continuum/Return0001.lean) checks the four starts and \(4^4\) choices per start by kernel reduction. Its axiom report is empty. The run argument and the identification of these variables with a reflected middle are separate hand arguments.

Thus the table suffices even on the very first block of a proposed construction. Let \(L\) apply just D and A. Along a successful trajectory \(U(L(Y))=L(V(Y))\). Given a closed family for \(R\), include the intermediate D middles on its return paths and apply \(L\) to each of them. This gives the required closed B family. The converse between statements 2 and 3 follows by taking the set of successive returns.

## 2. Why every infinite trajectory must return

I used the [temporal graph](CARRY_HISTORY.md#how-i-kept-consecutive-interior-states-consistent) starting just after column 9. Its four cut records \((u,f,F,H,M)\) in D,A,B,C order are

    (10,1,0,1,{0})   (3,1,0,0,*)   (2,1,0,0,*)   (7,0,0,1,*)

Here * allows both growth bits. Extending an edge by one column gives its starting vertex the present sum and its ending vertex the actual output sum. At the following time that output is already fixed. The new record retains all choices of the two reverse inputs compatible with this transition. I keep only edges within components containing a directed cycle, since any infinite trajectory in this finite graph eventually lies in one such component. Each of the finitely many depths used below may remove a transient. The argument does not give a uniform starting time for all seeds.

The first two middle sums at D eventually belong to

    (4,9)   (4,17)   (5,6)   (6,9)   (6,13)   (6,14)
    (6,15)  (6,17)   (6,18)  (9,1)   (9,3).

Mark \(F=(6,15)\) and \(I=(6,18)\) at D. Removing both from the graph of six middle columns leaves no directed cycle. Hence one of the two marks must be visited infinitely often, and there is an infinite succession of visits to the set of both marks.

At depths 6 through 10 the graphs have 17,008, 52,475, 144,828, 418,530 and 1,485,962 vertices. Starting simultaneously at every mark in the last graph, propagate all possible histories of the two leading sums at D, stopping each at the next mark. After 28 pairs the frontier is empty. There are 14 routes, recorded in full in `visits` in the certificate. These are their projections onto the first sum, with duplicates removed.

| From | To | Possible observations including both ends |
| - | - | - |
| F | F | 6646, 696, 6966, 69646, 69656, 696456, 696646, 69664656 |
| F | I | 696 |
| I | F | 66, 666 |
| I | I | 66 |

Splitting every route at each 6 gives exactly the five words of section 1. In particular a visit to 6 is followed by another within at most three blocks. An infinite orbit of \(U\) supplies these observations by starting at a sufficiently late mark. This proves necessity. The graph permits some choices of the deeper inputs that may be mutually incompatible further in, which is why this argument is used in only one direction.

## 3. Two restrictions on aperiodic returns

**If 9 eventually disappears from the D observations, the first three middle sums eventually follow a fixed four-pair cycle.** In the table of routes the only way to stay at F without a 9 is 6646. For that route the actual two-sum history is \(F,(6,13),(4,9),F\). Restrict the graph at two columns to these D states and extend without prescribing any further bits. The numbers of vertices from depth 2 through 7 are 18, 38, 71, 102, 72, 0. The only remaining infinite possibility is to stay at I. With I prescribed at D, four columns suffice to force the first three in each phase.

| D | A | B | C |
| - | - | - | - |
| 6,18,4 | 13,12,8 | 14,15,3 | 15,2,9 |

**If 66 eventually disappears, the D observations eventually repeat 6569 up to rotation.** In fact the first two middle columns follow a fixed cycle of 16 pairs. The two-sum history at successive D times is

\[
       (6,15),\ (9,1),\ (6,13),\ (5,6),\ (6,15).
\]

In the six-column projection the only D,A,B,C,D word with B and C equal to 14 and 15 is \((6,13,14,15,6)\). Thus if 66 eventually disappears, one may delete all B to C edges carrying 14 to 15. Starting with two columns and extending through depth 10 gives graph sizes 164, 553, 1,450, 2,929, 4,809, 10,625, 22,169, 39,746 and 123,361. Without F the last graph has no cycle. From F to F there is exactly one two-column word, stored in `itinerary`.

The third middle column still has choices in this calculation. Start a 16-pair interval at the D with \((5,6)\). Record the third sum at each pair, beginning with that D. The graph allows the following four words.

| Label | Successive third sums | Possible next labels |
| - | - | - |
| 0 | 6,5,9,7,17,10,15,13,15,16,0,11,5,0,4,14 | 0,1 |
| 1 | 6,5,9,7,17,10,15,13,15,16,0,12,6,2,9,5 | 0,1,2 |
| 2 | 6,5,9,7,17,10,15,13,16,17,2,16,14,0,4,14 | 3 |
| 3 | 6,6,1,10,4,1,15,13,15,16,0,11,5,0,4,14 | 0 |

The checker propagates 32 consecutive pairs, preserving the vertex at the join. Each of the seven resulting edges also occurs on an actual finite decimal example. Thus a 2 in the recurrent regime requires the sequence 1,2,3,0 around it. Realizing each edge separately leaves the problem of joining infinitely many of them on the same middle.

Consequently any D itinerary that is not eventually periodic must contain both 9 and 66 infinitely often. Neither restriction requires the whole middle to repeat, even if the first three columns do.

## 4. What a closed family must exclude

I tried to close a family by prescribing a collection of allowed prefixes and permitting arbitrary sufficiently long symmetric continuations. **No such nonempty family can work at B if it inspects just the first ten middle sums.** The same exclusion holds for a family sampled only at returns to 6, at the same depth. In fact the following runs beginning immediately after those ten sums are forbidden on every sufficiently late visit of an infinite trajectory.

| Sample | Recurrent prefixes checked | Maximum successful pairs before failure with a zero tail | With an 18 tail | Sufficient run of zeros | Sufficient run of 18s |
| - | -: | -: | -: | -: | -: |
| B | 378,464 | 124 | 113 | 375 | 342 |
| D starting with 6 | 307,813 | 124 | 118 | 375 | 357 |

**Proof.** For each sampled prefix \(P\) in the ten-column graph I computed the driven update with the entire remaining region filled by \(c=0\) or \(18\). The computation stores a finite prefix before the constant part. Append two copies of \(c\), and scan from the inner end with the constant carry \([c=18]\). Growth uses the driving bit at the outer end, and the stay starts there with zero. The last known growth join is \(c\), and the constant region beyond the stored output remains constant. Thus the stored prefix grows by two per pair. All trials fail at a finite time, with the maxima shown. Counts for every failure time are saved in the certificate.

To transfer the failure to finite middles, suppose the current finite word begins with the stored prefix followed by \(m\) copies of \(c\). Take \(m\ge3\). The last of those copies is a reset, so the entire matched length survives growth. Its last growth join is also \(c\). At most one position is lost on the stay. The stored prefix has grown by two, leaving at least \(m-3\) known copies. Both reverse inputs are fixed throughout the comparison, including on the failing pair. Thus \(3(k+1)\) copies suffice for failure after \(k\) successful pairs, independently of all more distant sums. The reflected completion can have any legal central word.

For a proposed nonempty closed family depending on at most ten initial sums, take any infinite trajectory within it. Length grows, so choose a late sample with a prefix counted in the table. Keeping its length and the first ten sums fixed, fill the remaining middle with zeros and reflect the prefix. At sufficiently large length the run is long enough to force failure. Membership would be unchanged, contradicting closure. This argument also permits a separate rule for each length. It leaves open families that constrain the interior beyond the prefix.

## 5. Finite constructions and checks

At D the exterior is \(P=(17,13,14,5,14,4,3,14,15,9)\). For \(P\,Y\,P^{\rm rev}\) take

    Y = 6 18 3 1 14 3 6 13 9 15 0 15 9 13 6 3 14 1 3 18 6

Splitting the sums into ceiling and floor halves gives

    97737227853921723758074631701934771272768

The first six return words are \(66,696,656,696,6456,646\). They account for 12 four-pair blocks. The orbit completes 51 successful pairs from D before the next pair fails. The following B middle \(L(Y)\) therefore makes 12 complete returns to the required 11 under the original map.

    14 14 17 10 6 2 16 1 1 5 12 12 12 5 1 1 16 2 6 10 17 14 14

This example realizes all five return words without a change of seed. Failure of the construction does not mean that a palindrome appears.

For another example take \(Y=W\,W^{\rm rev}\) with \(W=(6,13,5,9,13,8,6,10,10,2)\). The return words alternate between 656 and 696 for six repetitions of the two words. This run lasts 102 successful pairs from D. Neither finite example supplies the required infinite family.

Run from the repository root.

    node research/return_0001.cjs
    node research/return_0001.cjs --replay
    Set-Location formal
    lake env lean Continuum/Return0001.lean

The full command rebuilds the graph calculations and constant continuation tests, then runs the decimal checks. The replay checks the two finite constructions against ordinary integer addition and the earlier B map, all seven third-column transitions, and the extremal constant completions. The local Lean proof covers the sufficiency of an observed edge. The graph arguments and continuation calculations are separate computer-assisted results.

The exported functions `advance(Y)`, `firstReturn(Y)` and `atB(Y)` implement \(V,R,L\). A rejected first return gives `null`. This rejection concerns the restricted return construction. The remaining problem is to prove that some finite middle can keep generating the five allowed return words. Any such proof must keep the reflected middle consistent from one visit to the next.
