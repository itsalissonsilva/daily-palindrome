# Can a decimal boundary feed the 48-pair wave?

17 December 2026 · [Insertion argument](EXCEPTIONAL_DYNAMICS.md#6-insertion-a-finite-return-criterion-and-real-decimal-seeds) · [Carry language](cut_language.py) · [SAT model](global_cut.py) · [Replay](cut_check.py) · [Results](global_cut_results.jsonl)

**Decimal existence remains open.** I reduced the spatial problem to a directed graph on cyclic words of length 48 over an alphabet of 84 letters. I can exclude a short connection from any exterior whose raw sums repeat every four pairs, even when its length is unbounded. A longer connection with a changing carry history is still possible.

## What an accepting path would prove

Number columns from zero at the physical edge and count one growth and one stay as a pair. The desired half-line is periodic in time with 48 pairs, and from some fixed column onward its raw sums agree at all times with the translated ring starting at

\[
 I_0=(9,11,14,12,14,11,9,7,4,6,4,7).
\]

Call a column with this property a pin. Both rows in each pair of the ring have resets, so reverse carries are unambiguous. The forward bits at a pin are forced as well. For example, a wrong growth bit at a pinned 9 changes the next join by one in absolute value modulo 10. At the next column the stay sum would then change by twice that amount modulo 10, which a change of at most one in the incoming stay bit cannot cancel. With growth fixed, the next stay sum fixes the incoming stay bit. See [the pin argument](AGENT_GAP_REVIEW.md).

An accepting path lets me append the exact ring indefinitely. At time zero choose a copy of the seam 9 before the five central entries far inside this tail. Keep the preceding prefix \(A\), place \(9\,C_0\,9\) at the center and reflect \(A\). The cut can be chosen with at least two full tiles already to its left in the exact tail. The ring is symmetric about this center, and a growth shifts the reflection axis by half a column. A stay preserves the axis. The ring supplies resets on both sides of the moving center before either end of the matching region, so the two scans there agree with the ring. The outward part of the reflected row now agrees with the half-line for the next addition, including its reverse carries. Iterating gives the prescribed center phases and mixed seams. After 48 pairs the axis has moved 24 columns and the fixed-coordinate history has returned. Hence the new prefix is exactly \(A I_0^2\). The insertion argument repeats this for every copy count. Check an extracted path with [the decimal verifier](check_seam_witness.py).

Conversely, a successful 24-frame return permits arbitrarily many inserted copies. At any fixed time up to 48 pairs the distant copies agree with the ring, since every block in the untouched region gets both reset bits from its neighbors. Taking arbitrarily many copies gives a half-line whose values stabilize at every fixed column. The two extra copies at the end do not affect that limit. Taking the maximum over the finitely many transient boundaries gives a fixed pin. This argument concerns the exact return family, with no claim that every decimal Lychrel seed would have this form.

## An exact compressed carry graph

At each time a cut stores the set of all tuples \((d,f,b,F,H)\) compatible with the raw history on its physical side. Here \(d\) is the high growth digit at the cut, \(f,F\) are forward carries leaving it and \(b,H\) come back from the next column. After physical column zero the set is
\[
 S=\{(7,1,0,0,1),(8,1,1,0,1)\}.
\]
Indeed the raw sum is 17, the first growth join is 8 and the next raw sum must again be 17. The reverse growth carry from column one is still free.

For the next column fix its current and next raw sums \(x,y\). Try the two incoming reverse bits \(r,R\) from farther in. With \([z]\) denoting the least residue modulo 10, require
\[
 b=\lfloor(x+r)/10\rfloor,\quad q=d+[x+f],\quad
 H=\lfloor(q+R)/10\rfloor,\quad y=[q+F]+[q+R].
\]
Collect every tuple
\[
 ([x+r],\lfloor(x+f)/10\rfloor,r,\lfloor(q+F)/10\rfloor,R)
\]
passing these checks into the new letter. An empty set rejects the column. The choices at different times are independent once the raw histories are fixed, because the only quantity carried across a pair boundary is the new raw sum. Thus the product of these sets over the 48 times is exact. Different choices of reverse bits can be recovered by tracing a compatible tuple backward at each time separately.

[Closing the one-time table](cut_language.py) from \(S\) gives 72 two-element letters and 12 singletons. Each letter determines its raw sum, and all its tuples have the same \((u,f,F,H)\) where \(u=d+f-b\). The code checks these facts for every transition. Within a two-element letter only \(d,b\) vary together. No independent choice of a high or low lift is needed after the raw history has been fixed.

A graph edge chooses a cyclic column \(x_0,\ldots,x_{47}\) and applies the table at time \(t\) with \((x_t,x_{t+1\bmod48})\). The source is \(S^{48}\). For the target require the exact wave tuple at each time to belong to the corresponding letter. The code checks uniqueness of each target letter and all twelve wave transitions. Time translation by eight pairs advances two ring columns. Both parities are tested for statements about a specific distance. For unrestricted reachability it suffices to reach any one spatial phase, since the ring can be continued.

## How much of the graph can be removed?

I projected edges onto two successive times, leaving the third raw sum free. Starting at \((S,S)\), I kept only reachable pairs, then repeatedly removed pairs with no temporal neighbor on either side or no spatial successor still in the set. Any accepting path extends forever along the ring, so all its pairs survive. There are 3,214 remaining pairs. Let \(B\) be their adjacency matrix on the 84 letters.

A shortest path to any time translate of the wave never repeats a cut up to time rotation. Otherwise remove the intervening segment and rotate the remaining path to match the earlier cut. A final rotation restores the desired time reference because the physical source is constant. Burnside counting gives an upper bound on the number of cuts needed,
\[
 \frac1{48}\sum_{k=0}^{47}\operatorname{tr}(B^{\gcd(k,48)})
 < 8.78\times10^{75}.
\]
This makes the search finite but far too large to exhaust directly. In fact the first two columns after the 17 are forced to follow
\[
 (13,14)\to(5,0)\to(6,11)\to(8,17)\to(13,14)
\]
up to phase. I checked all 361 possible pairs of raw sums for membership in a closed walk of length 48, allowing arbitrary reverse carries. Even with this cycle fixed, the next column has 3,237,705,381 distinct cyclic raw histories before testing a further extension.

## A restriction independent of exterior length

**Computed result.** Suppose the physical prefix through column \(j\) repeats every four pairs in its raw sums. Let \(m>j\) be a pin and let \(M=m-j-1\) count the intervening columns. Then
\[
 M\ge13.
\]

There is no restriction on the length or spatial structure of the prefix. To see why, start at \(S\) and apply the deterministic letter rule through column \(j\). The resulting letter history repeats every four pairs, so \(u,f,F,H\) all repeat every four pairs. This reasoning still allows the reverse growth bit \(b\) to vary between occurrences when its two values give the same \(u\). A calculation requiring every carry bit to repeat would need a stronger hypothesis.

I separately traversed all four-pair words reached from \(S^4\) by appending four-pair columns. This gives 22,599 vertices, 24,098 edges and maximum shortest distance 86. This count includes transient vertices and uses sets of boundary tuples. It is not a count of infinite exteriors. Any longer four-pair prefix can be replaced by one of at most 87 columns with the same letter history, including the physical 17. The replacement leaves all compatible continuations available.

For the exclusion I relaxed even this finite set. The SAT model only requires \(u,f,F,H\) at the incoming interface to repeat every four pairs, with \(0\le u+b-f\le9\) at each time. It imposes the exact 48-pair updates on 12 free columns and the first pinned column, including the wrap from pair 47 to pair 0. No pulse restriction is imposed. Z3 returned UNSAT for both pins 0 and 1. The shift by eight pairs covers their other spatial translates. Any bridge with fewer than 12 free columns could be extended to exactly 12 by moving the pin farther into the exact wave. This proves the stated bound subject to the solver results.

Since columns 0 through 2 are forced to repeat every four pairs, the earliest possible pin is **column 16**, counting from zero. A pin even earlier than column 3 would also imply one at column 3. In the proposed isolated-pulse alignment \(m=n-11\), this excludes \(n=26\) at that alignment and leaves \(n=27\) onward open. It gives no exclusion of the unrestricted length-26 return, whose exact tail could start farther in. The bridge length \(M\) and the starting prefix length \(n\) measure different things.

## Checks and remaining gap

The SAT model represents each sum and growth code by a choice of exactly one value. It imposes both threshold scans, \(q_i=u_{i-1}+\tau(u_i)\) with \(\tau\) exchanging \(-1,10\), and the stay table. [The local test](../tests/test_global_cut.py) supplies a satisfying assignment to every cell clause for all 3,040 combinations of current raw sum, previous high digit and four incoming bits. It also checks the three known exteriors against the compressed table. The [saved traces](global_cut_results.jsonl) include two models with a free incoming interface at width 12. Direct digit replay confirms the isolated change at pair 13 for pin 1 and changes at 29 and 31 for pin 0. An early relaxed implementation admitted a nondecimal incoming digit. I corrected that constraint and regenerated the saved traces. A free incoming interface does not establish physical reachability.

The [independent bit-vector model](cut_check.py) timed out at width 10 on both alignments. There is no independently checked UNSAT proof file. The [unbounded Horn model](cut_pdr.py) uses the original five-field cut and a single recursive rule for moving across a column. The four-pair positive control was reachable. The reverse 48-pair run stopped at depth three under a 100-second limit. Neither a path nor an inductive separator was obtained. The remaining question is whether a history can leave the four-pair region, traverse a longer bridge and reach the target. The current result does not rule that out.

## Reproduction

Run from the repository root with NumPy and Z3. The SAT driver uses the local Z3 executable under `.tmp/lyc48solver/bin` or `z3` on the path. The Horn and digit checks use the Python bindings. A solver timeout must be recorded as unknown.

~~~powershell
python -B -m unittest tests.test_global_cut tests.test_exceptional_dynamics tests.test_carry_absorption
python -B -m research.cut_language
python -B -m research.global_cut period4:0:12 period4:1:12 --timeout 240
python -B -m research.cut_check --traces research/global_cut_results.jsonl --width 0
python -B -m research.cut_pdr --control
python -B -m research.cut_pdr --reverse --timeout 100
~~~
