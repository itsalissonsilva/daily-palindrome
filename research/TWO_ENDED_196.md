# Two-ended induction for 196

[Lean reduction](TwoEnded196.lean) · [Inverse search](two_ended.rs) · [Decimal replay](two_ended.py) · [Paired comparisons](paired_alias.py) · [Earlier controls](COLLATZ_CUTS.md)

I proved a [restriction on seven successive width increases](#a-separation-after-seven-width-increases) that applies to 196 and excludes the prefix of an entire family of bad checkpoints. I found 27 preceding additions for the exact control I had reached in twelve, then used two histories of another member of that family to [rule out a proposed class of shorter proofs](#why-a-particular-class-of-shorter-proofs-fails). I have not proved that 196 avoids palindromes.

## The induction checked in Lean

Let \(T(x)=x+\operatorname{rev}_{10}(x)\), and let \(p(x)\) list the sums of the opposite digits from the outside, counting the central digit twice. A free row has every sum below 10. A free input gives a palindrome, and the exceptional palindromes produced with overflow are themselves free. The [existing proof](../formal/Continuum/Settlement.lean) accounts for both cases and the finite approach to \(A=T^{2115}(196)\).

I marked a triple \(R(p(x),p(y),t)\) to claim that the first row cannot reach the second in \(t\) additions. A certificate has two obligations.

1. Mark every pair from \(A\) to a free row at every nonnegative time gap.
2. For every marked triple either check inequality directly with \(t\le K\), or choose \(i,j\le K\) with \(0<i+j\le t\). For **every** positive \(z\) with \(p(T^jz)=p(y)\), require
\[
                 R(p(T^i x),p(z),t-i-j).
\]

If a marked path existed, its own intermediate integer \(T^{t-j}x\) would give a shorter one. This proves exclusion by strong induction. I checked `exclude`, `avoidance` and `characterization` in Lean. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The converse in `characterization` takes the relation of all impossible connections and uses one addition at each end. This establishes equivalence. It gives no effective way to recognize that relation. The open part is to supply an independently checkable relation covering the free targets.

## An exact calculation for the twelve-step control

Let \(D=1000206827388999999095750\). Take the first 64 sums of \(p(T^{279}D)\). Insert \(n\) copies of 12 before zero-based position 46 and reflect the whole half. Write \(P_n\) for this even row of width \(128+2n\), and \(Y_n\) for the integer reached after twelve additions from any realization of \(P_n\). The first addition discards the choice of digit split. The previous control is \(Y_{462}\).

**Computer-assisted result.** For positive \(n\), there is a positive integer \(x\) with \(p(T^{15}x)=P_n\) exactly when
\[
     n\in\{8,22,26,30,34\}\quad\text{or}\quad n\ge38\ \text{and } n\text{ is even}.
\]
For every such \(n\), \(T^{27}x=Y_n\) and \(T^{29}x\) is a palindrome. The equivalence concerns the intermediate **row** \(P_n\). A different path to \(Y_n\) could bypass that row. I do not have a maximum ancestry depth for \(Y_{462}\).

**Odd insertions.** The outer sum 1 forces growth on the last addition to \(P_n\), since a stay has outer output at least 2. In the [growth-code convention](../formal/Continuum/GrowthCode.lean) without its shift, set \(z_0=0\) and \(z_{i+1}=\tau(p_i-z_i)\) where \(\tau\) exchanges \(-1,10\) and fixes 0 through 9. Every argument must lie in \([-1,10]\). The first 46 sums give \(z_{46}=7\). The 12s alternate 5 and 7. With odd \(n\), the next sums 11 and 7 take 5 to 6 and then 1. The following 13 would require the forbidden argument 12.

**Two directions of the search.** I used a finite graph accepting half rows with \(n\ge2\), with a loop over the extra 12s. Each interior edge reads one mirror sum. An accepting vertex specifies the possible centers, either an even end or one of ten doubled digits. At each of fifteen inverse steps I used the [carry equations](COLLATZ_CUTS.md) in both directions.

* From the center I retained the carry states with a continuation to an accepted center. An even parent ends with matching bits. On growth its pending digit becomes the odd child center. For an odd parent I tried all ten central digits and matched the outgoing carry. On growth its last output digit combines with the pending high digit to emit one final pair before the even end.
* From the exterior I started with zero low carry and both legal choices of growth, requiring a positive outer sum. I kept only states surviving the center pass. Each transition reads one shared intermediate sum. A genuine history supplies a path, and the matching bits at the center let a complete path be read back as ordinary decimal additions.
* I merged vertices with identical outgoing labeled neighborhoods and identical center choices, or identical incoming labeled neighborhoods in the reverse pass. In the first case the two vertices admit the same continuations. In the second case any prefix reaching one can reach either. The start has a separate label, and the first edge records the total number \(g\) of growths. The program compares the neighborhoods themselves. Every width stays above one throughout this search.

**Induction on width.** With \(g\) growths the oldest half has \(64+n-\lceil g/2\rceil\) pairs. The graph after fifteen steps has 926,857 vertices and 1,784,727 arcs. I computed exact path lengths through \(n=774\) by propagating sets of possible distances back from the centers. For all 374 accepted lengths in that range I recovered a complete row and replayed it by forward addition.

To go beyond the finite calculation, let \(S_0\) consist of vertices admitting a path of exactly 256 pairs to an accepted center. Repeat
\[
                 S_{r+1}=S_r\cap\operatorname{Pre}^2(S_r)
\]
until equality. There are 368,853 vertices left and a first edge with \(g=5\) leads into the set. Every remaining vertex admits a continuation of \(256+2m\) pairs for **every** \(m\ge0\), by taking \(m\) returns before the 256-pair finish. Including the first edge gives \(n=196+2m\). Here 196 is an insertion count. The finite calculation covers the smaller counts.

**From the intermediate row to a hit.** At \(n=8\), the cuts before positions 51 and 52 have identical carry bits and pending digit on every one of the thirteen additions from \(P_8\) to the free row. The intervening sum alternates between 12 and 6. Repeating that position together with its reflection therefore preserves all thirteen steps and keeps the last row free. This proves the hit for every \(n\ge8\) starting from \(P_n\). The [independent integer replay](two_ended.py) also checks that at \(n=462,774\) the constructed seeds first hit at step 29. These seeds start with 1,048 and 1,672 digits respectively.

## A separation after seven width increases

A checkpoint is the input just before an addition increases the width. Write G for such an addition and S for one preserving width. The [width return theorem](../formal/Continuum/WidthReturn.lean) gives at most four stays between growths. Let \(C\) take a checkpoint to the next one. A bad checkpoint has a free input among the stays before its next checkpoint.

**Claim.** For every checkpoint \(x\) of width at least 14,
\[
 p_0(x)=15,\qquad p_1(x)\equiv2\pmod9
 \quad\Longrightarrow\quad
 p(C^7x)_{0\ldots6}\ne(17,9,9,11,9,15,9).
\]
Indices begin at the exterior. The statement is independent of the seven intervening stay counts and of the width above the given minimum. It applies at time 4,002 on 196, where the first two sums are 15 and 11. It excludes the prefix shared by all \(Y_n\) for \(n\ge8\) at that seventh checkpoint.

**Finite proof.** From the left I kept the first three sums, starting with 15, either 2 or 11, and any third sum from 0 through 18. On each addition I allowed either value for the carry from the unknown interior into the leading three positions. I retained the schedule together with the output prefix and traversed seven successive blocks \(GS^k\), \(0\le k\le4\). Exactly twelve schedules in this relaxation end in the three sums 17, 9, 9.

From the right I inverted each of those schedules on all seven target sums using the same column equations, allowing arbitrary continuation inward. Every parent has a positive outer sum. The first seven pairs exist throughout since the initial width is at least 14. Eleven searches empty out. The remaining schedule, in chronological order, is

    GSGSSGSGSSSGGSSSGSSS

Its possible starting pairs in the inverse search are exactly \((15,3)\) and \((15,12)\). Both have second sum 3 modulo 9. This contradicts the left condition. With six target sums the relaxation still allows the left condition on this schedule. That shorter test gives no conclusion about physical realizability.

## Why a particular class of shorter proofs fails

I tested the checkpoint version of the induction. Here the rank is the width gap between two checkpoints, since each return increases width by one. Marking a pair means that the left checkpoint cannot reach the right in that many returns. Start by marking the anchor paired with every bad checkpoint of at least its width. Allow a direct check for gaps at most six and otherwise remove \(i\) returns from the left and \(j\) from the right with \(1\le i+j\le6\) and \(i+j\) at most the gap. All predecessors at the selected right distance must be covered. This is a separate, checkpoint-level test from the addition-level Lean theorem.

I let the marking decision use arbitrary combinations of the following data.

* For each endpoint take its exact width, residue modulo 99, outer sum, second sum modulo 9, number of stays, symmetry of the growth carries and badness. The actual elapsed time can be included.
* Align the first half of the shorter row with the start of the longer one, omitting the center. For sums \(p_i,q_i\) take the sets of observed signs of \(p_i-q_i\) by position modulo 2 and of \(p_i+q_i-18\) by position modulo 2 and separately modulo 3. Also retain the sets of paired high flags (sum at least ten), paired parities, and residues of the sum and difference modulo 9.
* In the binary sequence \([p_i>q_i]\), test presence of any subsequence of length at most 21, with gaps allowed.

**No such marking proves avoidance with this cut budget.** This is a restriction on these particular observations. It leaves open tests of the positions themselves, multiplicities, other ordered comparisons and larger cuts.

To see this, let \(A_i=C^iA\), \(N=797\) and \(U_0=Y_{774}\). The genuine checkpoint \(A_N\) at time 4,022 and the bad checkpoint \(U_0\) both have width 1,679, residue 55, outer sum 17 and one stay. Their badness differs. The argument never exchanges those two endpoints.

For \(j=1,\ldots,6\), choose a genuine \(j\)-return predecessor \(U_j\) of \(U_0\). I used the 27-step history for \(j\le4\) and a different 18-step history for \(j=5,6\). The latter bypasses \(P_{774}\) and reaches exactly the same integer \(U_0\). Using different histories here is valid because each possible right cut must cover all its predecessors.

| Right distance \(j\) | Time of \(A_{N-j}\) | Width | Additions from \(U_j\) to \(U_0\) | Common outer sum | Common second sum mod 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 4018 | 1678 | 4 | 11 | 0 |
| 2 | 4014 | 1677 | 8 | 10 | 6 |
| 3 | 4013 | 1676 | 9 | 9 | 7 |
| 4 | 4009 | 1675 | 13 | 10 | 3 |
| 5 | 4007 | 1674 | 15 | 14 | 1 |
| 6 | 4004 | 1673 | 18 | 12 | 7 |

The [comparison checker](paired_alias.py) verifies the following indistinguishable pairs, where \(\sim\) denotes agreement on all the specified data.

\[
 (A_{N-j},U_0)\sim(U_j,U_0),\qquad
 (A_i,U_j)\sim(A_i,A_{N-j})\quad(0\le i<N-j).
\]

There are 6 comparisons of the first kind and 4,761 of the second. Every binary comparison stream in these tests contains at least 21 disjoint successive pieces each containing both bits. Selecting one bit from each piece gives every requested subsequence. The times in the table preserve the remaining elapsed time in either exchange.

The required pair \((A_0,U_0)\) cannot be marked consistently. If the cuts move only the left endpoint, they eventually require \((A_{N-j},U_0)\) at some gap from one through six. Its equivalent pair \((U_j,U_0)\) is a genuine path. If the first cut moving the right endpoint occurs at a gap greater than six, the remaining gap is positive and the cut requires some \((A_i,U_j)\) with \(i<N-j\). Its equivalent pair is again a genuine path. Every marked pair must exclude a real path by induction on the gap, giving a contradiction in both cases.

The seven-checkpoint result separates this example when I retain the actual seven ending sums. It does not give a general sufficiency threshold of seven for the classification above.

## What remains

The separation rule excludes one family of transitions independently of width. A proof for 196 would have to cover every possible free target and send each surviving comparison back into a covered class at a smaller gap. In particular, knowing that the left checkpoint at time 4,002 has the required two sums says nothing by itself about arbitrary future left checkpoints. The counterexample explains why choosing a single convenient history at the right endpoint loses the implication needed by the induction.

## Reproduction

From the project root in PowerShell with Python assertions enabled, Rust and the existing Lean build available, run

~~~powershell
python -B -m research.two_ended
python -B -m research.paired_alias
New-Item -ItemType Directory -Path .tmp -Force | Out-Null
rustc --edition 2021 -O research/two_ended.rs -o .tmp/two_ended.exe
.\.tmp\two_ended.exe
Set-Location formal
lake env lean ../research/TwoEnded196.lean
~~~

The Python files contain the complete witness rows as base-19 symbols. They can be replayed without running the graph search. I checked the induction theorem in Lean. The numerical classification, the seven-checkpoint exclusion and the comparisons are computer-assisted arguments outside Lean.
