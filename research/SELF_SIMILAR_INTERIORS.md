# Self-similar decimal interiors

16 December 2026 · [Binary carry law](REGENERATION_ANCESTRY.md) · [Arithmetic](self_similar_interior.py) · [Bridge equations](interior_bridge.py) · [Tests](../tests/test_self_similar_interior.py)

**Decimal existence remains open.** Two nonconstant repeating interiors work in isolation. One fits the exterior clock exactly, but a stationary join is impossible. In particular no single insertion between fixed ends can reproduce the prescribed exterior every eight additions. The other interior needs a longer clock. Its boundary equations remain open for general widths and periods.

## 1. Remove the edge from the iteration

Write \(C=(7,4,15,t)\,X\,(t,15,4,7)\), where the entries are sums of opposite digits, \(t\in\{0,1\}\) and \(X\) is symmetric with an even center entry at odd length. The previous theorem produces this form after the first successful binary handoff. The interior alone has the following exact evolution. Use digits in units-first order, \(\operatorname{emit}\) for column addition with the indicated input bit, and \(P\) for adding a list entrywise to its reversal.

\[
 (d,e)=\operatorname{emit}(X,\lfloor a/10\rfloor),\quad
 Q=P(d\,[(a\bmod10)+e]),\quad
 (s,b)=\operatorname{emit}(Q,c),\quad X'=P(s).
\]

| Pair | Adjacent sum \(a\) | Stay input \(c\) | Required stay output \(b\) |
|---|---:|---:|---:|
| 0 | \(t\) | 0 | 0 |
| 1 | \(13+2t\) | 0 | 1 |
| 2 | \(11+4t\) | 0 | \(t\) |
| 3 | \(3+9t\) | 1 | next \(t\) |

Indeed the adjacent growth sums in the four stays are \(6+t,5+2t,1+4t,10\). They fix \(c\) and isolate the rest of each stay. Shift the cut one position after the first four sums in each of the earlier center equations. The preceding output sums in the table follow directly from the binary law. Each pair now adds **one** position, without any padding. A successful block gives four new positions.

This is an exact substitution problem with a boundary condition. Any finite center satisfying the table for all blocks would yield a decimal Lychrel number by the [alternation theorem](DECIMAL_CONSTRUCTION.md). The tests compare this shorter description with the original center equations.

## 2. A mixed interior on the exact clock

Use a two-sided word with repeating tile \(D=(1,17,17,1)\). Every row in the table repeats horizontally. Read coordinates from the low end. On growth, the contribution from a column and that from its left neighbor enter the new column. In a stay the two contributions come from the same column.

| Input sums | After growth | After stay |
|---|---|---|
| 1,17,17,1 | 2,9,16,9 | 6,9,12,9 |
| 6,9,12,9 | 16,16,2,2 | 13,13,5,5 |
| 13,13,5,5 | 9,8,9,10 | 9,18,9,0 |
| 9,18,9,0 | 10,8,8,10 | 1,17,17,1 |

Each row is its own complement after a two-position translation. This follows initially from \(D\) and persists because
\((18-p)+(1-c)=19-(p+c)\). A non-9 in each period uniquely sets each directional carry. The cyclic calculation therefore also holds inside sufficiently long finite copies away from the ends. Four growths shift the symmetry center by two positions, again a symmetry center of \(D^\infty\).

The substitution \(D^k\mapsto D^{k+1}\) has exactly the necessary length and phase. The obstruction is the join.

### Rigidity at the last mismatch

Suppose the four rows before growth return in **fixed exterior coordinates** every four pairs in a strip. If the rightmost four columns of a 14-column strip agree with the four displayed input rows in a common spatial phase, then the preceding column agrees too. Left and right carry inputs and the pending high digit on the left are unrestricted. This is a local implication about the four cyclic equations, independent of any bound on a proposed bridge.

To apply it, suppose a fixed finite bridge on either side were to carry \(D^k\) to \(D^{k+1}\) for all sufficiently large \(k\). Any fixed exterior position then has the same data at the beginnings of successive blocks. In the periodic region choose four matching columns well away from both joins. Such columns exist by the resets in every row. The implication extends agreement one column at a time all the way back to the known exterior, which contains the incompatible 20-column word \(B_0\) beyond the tenth position. This is impossible. A shift, complement or time rotation of the displayed orbit gives the same result.

The proof uses a single symbolic implication. In each pair write \(L,R\) for the two arrays of incoming bits on growth. At position \(j\) take the low digit of \(p_j+L_j\) and the high-side digit of \(p_{j-1}+R_{j-1}\), with a free digit 0 through 9 at the left endpoint. Their sum is \(Q_j\). On the stay add the two emitted digits of \(Q_j\) in place. Neighboring bits obey the usual carry equations in opposite directions. The [Lean file](../formal/Continuum/MixedInterior.lean) packs these equations in fourteen six-bit lanes. The first ten columns are arbitrary. The last four match at each of the four times. The conclusion concerns the last five. The guard bits bound sums by 18 and the carry lanes by 1, so lane arithmetic cannot spill into its neighbor. The connection from the local statement to the unbounded strip is the induction just given.

### Why this particular mixed tile matters

Consider any stationary family with a fixed prefix and a single repeated four-letter palindrome in the middle. Every nonconstant such tile has form \(a,b,b,a\). At a 9 the two equal flanking values determine both carries. Write \(x,y\) for the corresponding reduced codes, which are 0 through 9. A raw non-9 has code \(p-9[p>9]\). For a run of 9s between low neighbors use 9 and between high neighbors use 0. The first growth is \((2x,x+y,2y,x+y)\). If \(x=y\), the growth result is uniform. Otherwise, after two pairs the symmetry axis advances by one position. Denote the two codes about the advanced axis by \(x',y'\), in the order corresponding to \(x,y\).

Column normalization preserves total sum modulo 9 on a period, and each refolding doubles it. Thus \(256\cdot2(x+y)\equiv2(x+y)\pmod9\), giving \(3\mid x+y\). Complementation lets us start with \(s=x+y\le9\). After two applications of the two-pair rule we need the **swapped** codes \(y,x\), since the axis has advanced two places.

For \(s=3,6\), write \(H=[x\ge5], K=[y\ge5]\). The first stay gives
\[
 (4x-20H,\ 2s+H+K,\ 4y-20K,\ 2s+H+K).
\]
Fold these into codes \(A,B,C,B\). The next growth has two adjacent copies each of \(A+B\) and \(C+B\). This gives the following short algebraic reduction.

* If \(s=3\) and both codes are positive, the two joins are \(4x+6,4y+6\), both high. Folding \(8x-6,8y-6\) swaps the two codes. A second swap restores the original order, which fails the displaced axis requirement.
* If \(s=6\) with both codes at most 4 and distinct, their distances from 3 are 1. The joins are 11 and 10, and the resulting codes again swap.
* On the boundary \(s=3,xy=0\), the joins are 6 and 9 with low carries, giving codes 3 and 9. Up to complement these are 6 and 0. For \(s=6\) with the larger code at least 5, the joins are 4 and 8, giving codes 8 and 7. These move into the positive \(s=3\) case up to complement and never return to the boundary.

At \(s=9\), orient \(x\le4\). The first stay instead gives \((4x+2,9,16-4x,9)\) because the 9s transmit opposite carries. The next join next to \(4x+2\) equals \(4x+12\) if \(x\le1\) and \(4x-8\) otherwise. The resulting sum before folding is \(8x+5\) or \(8x-15\), respectively. For the smaller of the complementary codes the induced map is
\[
 m\mapsto 4\quad (m\le1),\qquad
 m\mapsto 4-3|m-3|\quad(2\le m\le4).
\]
Its image is contained in \(\{1,4\}\). On those two values the actual sums above give exactly the orbit in the table up to translation and time choice. Since the raw sums must also return, alternative initial representations of these codes cannot yield additional cycles.

Thus the mixed orbit is forced for a nonconstant four-letter central palindrome on this clock. A constant 9 throughout the symmetric middle has equal flanking resets and becomes uniform 0 or 18 in its deep interior on growth. The other uniform cases are addressed below.

**Single insertion corollary.** No family of full sum words \(L D^k R\), with fixed finite \(L,D,R\), can advance from \(k\) to \(k+1\) every eight alternating additions while preserving the prescribed exterior. Length forces \(|D|=4\). The argument also covers an off-center cut and a tile that is not itself a palindrome. Each full row is symmetric. Deep inside a long repetition its period therefore has a reflection axis through the actual center of the row. If that axis is between columns, rotate the period to the order \(a,b,b,a\) used above. If it is through a column, start one pair later, when the axis is between columns. The four-pair return still holds on the deep periodic region, and the strip implication allows a cyclic choice of time origin. If an intermediate periodic region consists entirely of 9s, its equal flanking resets force 0 or 18 in the next deep region. A constant then stays spatially constant, precluding return to a nonconstant word. All other periodic regions have resets, so at every fixed interior position the intermediate data stabilize as the repeat grows. This justifies the stationary strip argument also for the shifted cut. This corollary leaves substitutions with time-varying ends or multiple growing regions open.

## 3. Classifying interiors with uniform stay carries

Assume that all stays throughout a two-sided space-time interior have both carries zero. No period or recurrence is assumed. Complementation gives the case with both carries one. A two-sided interior here means that both space and pair time range over the integers.

**Theorem.** The only such low-carry sum rows are constant 0, constant 12 and the three translates of
\[
                 (4,10,10)^\infty.
\]
In the last case each pair advances the phase by one in fixed exterior coordinates. The high-carry possibilities are constant 18, constant 6 and the translates of \((14,8,8)^\infty\).

**Proof.** Every sum after a low stay is even. Write \(x\) for the code obtained by subtracting 9 from sums above 9. There are no input 9s on the next growth. With a unit shift of coordinates for convenience, put \(q_j=x_j+x_{j+1}\). Then
\[
 q_j\le9,\qquad x'_j=R(q_j),\qquad
 R(q)=2q-9[\,q\ge5\,].
\]
The bound is the low stay condition. The raw next sum is \(2q_j\).

First \(q=9\) is impossible. It produces a code 9 whose two neighbors must be zero. The next row would have adjacent 9s. Thus all neighbor sums are at most 8.

**Zero boundary.** A zero can only have two zero parents. If a zero has a positive right neighbor at some time, the same edge has been zero-positive for the entire past. Call the successive positive values \(y\) and their right neighbors \(z\). We have \(y'=R(y)\), \(z'=R(y+z)\). Throughout that past \(z>0\), since its left parent was positive. Also \(z\ne2\), since 2 requires parent sum 1. Thus \(y\le7\). A 7 would need predecessor 8. A 6 requires \(z=1\) and predecessor \(y=3\), forcing predecessor \(z=2\) since \(R^{-1}(1)=5\). Both are impossible. Now 5 requires 7 and 3 requires 6. The remaining 4,2,1 pull back successively to 2,1,5. This excludes the edge. Reversing spatial orientation, with a time-dependent translation to preserve the two-parent rule, excludes the other edge. A row of zeros forces all earlier and later rows to vanish.

**Positive interior.** Code 2 is impossible. A value at least 6 would have both adjacent sums between 7 and 8, producing two adjacent values at least 5. Therefore codes are at most 5. Neighbor sums are now at most 7 since an 8 would produce 7. A 5 could only have parents 3 and 4, as the sum must be 7 and 2 is unavailable. Its neighboring children must both be 1, so the other parent adjacent to 3 would have to be 2. Hence the alphabet is \(\{1,3,4\}\).

A 3 can only neighbor another 3, since 4 and 7 as pair sums produce forbidden children. If no 3 occurs, adjacent 4s are impossible. Three consecutive 1s would give adjacent 4s. Two 4s separated by one 1 would force the factor \(1,4,1,4\) and produce three consecutive 1s. Thus there are exactly two 1s between successive 4s. The raw output of this code orbit is the stated three-letter word. The [Lean proof](../formal/Continuum/Interior.lean) checks the neighbor-sum bound and the positive-interior classification through the triple identity. The zero-boundary argument is by hand.

### Why this applies even to aperiodic substitutions

Suppose the finite interiors of section 1 grow forever, and there is a fixed width beyond which the two directional stay carries are always zero at every pair, measured from **both** ends. Then at all sufficiently late times the whole middle outside a possibly wider fixed margin must agree with a single row from the classification.

Otherwise there are forbidden short factors at unbounded distances from the ends and at arbitrarily late times. Recenter on those factors. Every fixed space-time window eventually lies strictly inside the low region since a pair adds just one column. Choose a subsequence agreeing on the first window, a further one agreeing on the second, and so on. The diagonal limit is a two-sided solution with the forbidden factor. This contradicts the theorem. Short factors suffice because the three allowed row types are determined by overlapping triples. Overlap with the next time slice forces the type to persist and the three-letter phase to advance. The same reasoning applies to the high region.

This implication is conditional on a single carry orientation away from bounded margins. It does not cover interiors where the orientation switches over time or where mixed carries occur arbitrarily deep inside.

### A constant interior cannot keep a bounded margin

For the low constants let the code be \(x=0\) or \(3\). In the full mirror-sum row let \(j\) be the first index of the long central run of code \(x\), measured from the low end. There is a preceding different code because the fixed exterior differs. At the join, the growth sum is \(q=u_{j-1}+x\), where \(u\) swaps code values \(-1,10\) and otherwise fixes them. The next growth sums are \(2x\). If the low stay carry out of the join is 1, the next sum after the stay is \(4x+1\), with different code. If it is zero, the join itself emits \(2q+a\) with \(a\in\{0,1\}\).

For \(x=3\), \(q\ge2\). To reproduce code 3 one must emit 12, forcing \(q=6\) and \(u_{j-1}=3\), impossible. For \(x=0\) the emitted value cannot be zero, since that would require \(u_{j-1}=0\). An emitted 9 cannot encode zero either because the following sum is 0 and resets the reflected carry low. In each case the start of the central match moves inward by at least one column per pair. It cannot remain at bounded distance from the exterior. Complementation gives the high cases. A uniform word fixed after four pairs has \(4^4 x\equiv x\pmod 9\), forcing \(x\) a multiple of 3, so this also excludes stationary constant insertions in section 2.

## 4. The remaining three-letter construction

A low bulk with code \(4,1,1\) has growth joins \(5,5,2\), hence output \(10,10,4\). Its complement works with high carries. Unlike the mixed tile, its phase at the boundary changes each block. For an interior length \(L\) with phase \(k\) at its first column, reflection requires \(2k+L-1\equiv0\pmod3\). Increasing both \(L\) and \(k\) by one preserves this equation. Thus central reflection is compatible at every pair.

If the width of the two boundary regions stays bounded, their letters, phase and binary bit have finitely many possible values. The next update is determined by these data because there is a reset within every period on both growth and stay. At late times the ends are far enough apart for this description to be exact. Hence the boundary state eventually cycles. This gives a finite cyclic bridge problem even if we started with an aperiodic substitution proposal.

**Clock restriction.** Let \(r\) count complete eight-addition blocks in a return of the entire boundary state, including phase. Then \(3\mid r\). Each three blocks add six positions to each half of the middle. The digit sum of an integer is half the sum of its full mirror-sum row. Each three blocks therefore add \(2(4+10+10)=48\) to the digit sum in the low case, or \(2(14+8+8)=60\) in the high case, when the boundary returns. More precisely a return after \(r\) blocks adds \(48r/3\) or \(60r/3\). But each reverse-and-add doubles the digit sum modulo 9 and \(2^{24}\equiv1\pmod9\). Both increments per three blocks have greatest common divisor 3 with 9. Consequently
\[
                         9\mid r .
\]

**Width check.** The [symbolic bridge](interior_bridge.py) at \(r=9\) and width six returned unsatisfiable with Z3. At each pair the first six positions of \(X\) are variables. Thereafter the raw tiled tail is exact. Its first emitted sum is even, so the entering low stay bit must agree with the reflected bit from the tile. The growth join there is forced. For the low tile the usual join is 2 or 5 and adding 10 to it would exceed the available predecessor contribution, at most 10, since the reference predecessor code is 1 or 4. Subtracting 10 is impossible. Complementation gives the high case. Thus the final bridge column has the correct tile code though its raw sum may differ by 9. These are exactly the right boundary constraints imposed in the model. Shorter bridges are included by extending them into the tile. This computation is a diagnostic with a width and clock bound. A separate attempt to remove the width bound for this clock was inconclusive.

**Open construction.** A cycle of such boundary words at any width and any clock divisible by nine would suffice. Append enough copies of the tile and its reflection with the indicated symmetry phase. The table in section 1 then advances the two boundaries and extends the middle, and repetition gives infinite alternation. No such cycle was obtained. A second opening is a mixed interior with a moving join on a longer clock. The four-phase rigidity theorem does not apply to such a join.

## Checks

~~~powershell
python -B -m research.self_similar_interior
python -B -m unittest discover -s tests -p test_self_similar_interior.py
python -B -c "import sys; sys.path.insert(0,'.tmp/lyc48solver'); from research.interior_bridge import bridge; print(bridge())"
Set-Location formal
lake env lean Continuum/Interior.lean
lake env lean Continuum/MixedInterior.lean
~~~

The solver is optional for the arithmetic tests. The mixed strip uses Lean's native bit-vector decision procedure, which reports a native axiom. The positive-interior proof reports only the standard axioms. Neither formal file proves existence or formalizes the entire argument about finite decimal seeds.
