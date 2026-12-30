# Reduced prefixes and the speed of the last differing carry code

[Exact prefix model](reduced_prefix.py) · [Boundary comparison](front_rank.py) · [Backward constraints](front_retreat.py) · [Controls](../tests/test_reduced_prefix.py)

**Decimal existence remains open.** I proved that an infinite guarded path in this family must give an exact return if the total distance moved backwards by the code boundary during pair phases 4 through 7 has lower average zero. In fact, any such path without a return must lose at least one column in those phases per 3,581 pairs in the limit inferior. A repeated record of seven codes and a clock value on the visits defined below already certifies a witness. I have neither a path proved to survive indefinitely nor a proof excluding sustained retreat.

I work with the [five-position mixed center](EXCEPTIONAL_DYNAMICS.md). All statements about survival require the physical 17 and 8 edges, the specified phases, both carry directions and the mixed seams at every frame. A general decimal orbit need not have this structure. The three-column cycle proved in [Three boundary sums](THREE_BOUNDARY.md) and recovered in [the two-cut analysis](RAMSEY_TERMINATION.md) does not imply this interior.

## I-01. Exact reduction and the return clock

One GS pair consists of a growth and a stay. Each frame consists of two such pairs. Let \(C_t\) be the five sums at the center at frame \(t\bmod8\). With \(\bar x=18-x\), put
\[
 I_t=9\,C_t\,9\,\bar C_t,\qquad
 A_t=B_t I_t^{k_t},\qquad D_t=|B_t|.
\]
Use the largest possible \(k_t\). Here \(B_t\) denotes a reduced prefix, distinct from the intermediate six-letter center in the earlier note. The exact partial prefix map \(T_t\) increases length by one per successful frame. It acts on a physical row \(A_t\,9\,C_t\,9\,A_t^{\rm rev}\). The [insertion identity](EXCEPTIONAL_DYNAMICS.md#6-insertion-a-finite-return-criterion-and-real-decimal-seeds) is
\[
 T_t(A I_t^k)=T_t(A)I_{t+1}^k
\]
whenever the shorter input succeeds.

**Recurrence theorem.** On an infinite guarded orbit the following are equivalent.

1. The reduced lengths have finite lower limit.
2. A reduced prefix repeats in the same phase.
3. The orbit has a guarded return \(A\mapsto A I_t^{2b}\) in \(24b\) frames for some positive integer \(b\).
4. The reduced words, with their phases, are eventually periodic.

Indeed, a bounded subsequence gives finitely many possible words and phases. If the same word returns after \(h>0\) frames of the same phase, then \(8\mid h\) and \(h=12(k_{t+h}-k_t)\). Hence \(24\mid h\), and the extra tile count is exactly \(2b\) for \(b=h/24\). The insertion identity propagates the equality through every subsequent frame. This also permits rotation to phase zero. Eventual periodicity implies bounded lengths. A single verified finite return is sufficient for a real decimal witness by the same insertion identity. No induction hypothesis about an infinite physical orbit is needed once that return is found.

### One temporary tile suffices

Deleting all tiles before invoking \(T_t\) can turn a valid computation into a failed guard. There is a simple way to account for this. Evaluate the one longer input and split its output,
\[
 T_t(B I_t)=B' I_{t+1}^{j}.
\]
If this step is defined, every positive initial tile count \(k\) gives the same next core \(B'\) and the update \(k'=k+j-1\). A zero count is allowed exactly when \(T_t(B)\) succeeds. In that case insertion forces \(j\ge1\) and the same formula applies.

If the one-tile step fails, no longer input succeeds either. To see this, compare \(B I_t\) with \(B I_t^m\) for \(m>1\). Write \(n=|B|\). Both satisfy initial polarity. In the first growth the common prefix terminates at the same non-9 reset, and at the exposed end the short calculation produces exactly the join with the following mixed 9 in the long one. More explicitly the two inserted six-letter growth blocks occupy positions \(n+1,\ldots,n+12\). Only the first entry of the first block can differ from the reference. The remaining entries there and the entire second block are fixed resets. Thus the first stay has the same effect through the common prefix, with the final six-letter block exact. The next growth and stay see the prescribed central join, the last internal reset and the prescribed reverse bit. These agree on the common prefix too. Every additional complete tile therefore gives the same outer guards, and every right guard is supplied by the clean second block. This argument uses the [eight block calculations](mixed_seam.py). It also covers an arbitrary run of nines at the end of \(B\), since the first inserted center contains a reset.

**Exact finite resource test.** Write \(g_s=j_s-1\) for the change on the reduced path and \(e_s=0\) if the bare step works, 1 otherwise. Starting from a given core, every reduced step is now determined independently of the number of copies. For a segment of length \(N\) its minimum initial count is
\[
 K_N=\max\left(0,\max_{0\le s<N}\left(e_s-\sum_{j<s}g_j\right)\right).
\]
This follows by testing the count just before each step. A missing one-tile edge makes the segment impossible. Along a path with no missing edge,
\[
 D_s=D_0+s-12\sum_{j<s}g_j .
\]
Consequently a reduced path can be supplied by a finite decimal prefix for all time precisely when \(\sup_s(D_s-s)<\infty\). The remaining obstruction to recurrence is a path on which \(D_s\to\infty\) while this supremum stays finite.

**A shorter certificate for a cycle.** A directed cycle of phase-labelled reduced cores already suffices. Start at a longest core on the cycle and attach just one tile. At every subsequent time the cumulative gain is \((s+D_0-D_s)/12\ge0\). One tile therefore supplies every guard, even when some bare steps fail. If the exit at the longest core is legal bare, zero initial tiles also suffice because every nonzero partial gain from that start is strictly positive. This certificate concerns the phase of the chosen longest core. Rotation to phase zero may change its prefix length.

## I-02. Automatic comparison

The code implements a finite-state check of \(D(X)<D(Y)\) on padded pairs. Mark the last letter of each reduced core. Before a mark keep the longest suffix matching a prefix of the current tile, rejecting a mark immediately after an entire tile. After a mark require whole copies and no further mark. The accepted mark is unique. Comparing which mark occurs first suffices, and existential projection of the marks gives an ordinary synchronous relation. Comparing independent suffix lengths from a common left origin would require a different argument.

The function `frame_graph` checks a one-frame pair with one extra output letter at the end. For each GS stage it keeps the two forward carries, two required reverse carries and the previous growth code. It guesses reverse inputs and checks the outgoing bits. The last transition applies the exposed join, the center code and both terminal stay conditions. Thus all 24 frames can be composed by intersection on shared intermediate tapes and projection. The implementation checks one frame at a time. I have not materialized an automaton for all 24 simultaneous tapes.

Let \(R\) be this 24-frame relation and \(H\) an inductive cover of all positive paths. If the restriction of \(H\) to strictly increasing reduced lengths has no infinite forward clique, every infinite path returns. Otherwise a nonreturning infinite path would have a strictly increasing subsequence, producing just such a clique. The converse fails for an arbitrary overestimate of reachability. For I-03 I used a weighted comparison on the location of the last discrepancy. Its zero-change part is the relation that needs to exclude infinite paths.


## I-03. Compare the positions of the last discrepancies

### From whole words to an exact boundary

Attach \(I_t^\infty\) formally on the right of a successful input. For any fixed number of steps the calculation agrees with sufficiently many finite insertions. This follows from insertion and the reset columns in each repeating block. No carry from infinity is postulated. I compare this one-sided extension with the periodic continuation of the same tile to the left. For the reference at pair time \(s=0\) put the first seam at position \(n=|A_0|\). Its raw sum at position \(j\) is \(I_0[(j-n)\bmod12]\).

Use \(s\) for GS pairs, so \(s=2t\) at frame boundaries. Let \(p\) be the input row at a growth. The outgoing growth carries are \(f,b\) in increasing and decreasing index order. The code is \(u_j=p_j+f_j-10b_j\). Let \(\tau\) exchange \(-1,10\) and fix the other codes. Write \(q\) for the row after growth, \(F,H\) for its outgoing stay carries and \(y\) for the row after the stay. Then
\[
 q_j=u_{j-1}+\tau(u_j),\qquad
 y_j=2q_j+F_{j-1}+H_{j+1}-10(F_j+H_j).
\]
At the left boundary \(u_{-1}=F_{-1}=0\). These are the [mixed carry equations](EXCEPTIONAL_DYNAMICS.md). Write stars for the periodic reference. After eight GS pairs the reference translates two places left. This is why a position in the comparison graph advances two extra places modulo 12 at clock wrap.

Define \(r_s\) as the last index where \(p\ne p^*\), and \(d_s\) as the last index where \(u\ne u^*\), using \(-1\) if there is no discrepancy. Then
\[
 r_{2t}+1\le D_t\le r_{2t}+12,\qquad d_s\le r_s+1.
\]
The first estimate rounds to a tile boundary. The second uses the fact that a changed carry can cross a 9 but the periodic growth input has no adjacent 9s. Also \(2d_s-s\) is bounded above on a physical guarded path, since the prefix grows by only one site per two pairs.

### A sharp one-step inequality

**Lemma.** At every step with \(d_s\ge0\),
\[
 d_s+1\le r_{s+1}\le d_s+3.
\]
If \(r_{s+1}>d_s+1\) then \(d_{s+1}\ge r_{s+1}\).

For the upper bound the last changed join is at \(j=d_s+1\), because its right code is unchanged. Beyond it, only a changed forward stay carry can disturb the result. It passes at most one reference 9 before reaching a reset. If the last changed output is beyond \(j\), at that last reset it differs by 1. Equal growth codes require congruent sums modulo 9, so the discrepancy survives in the code.

For the lower bound, invert a stay with the code \(u_i\), outgoing bit \(F_i\) and reverse incoming bit \(R=H_{i+1}\) given. A proposed output \(y_i\) fixes
\[
 \ell=(y_i\bmod2)\mathbin{\rm xor}R,\qquad
 q_i=(y_i-\ell-R)/2+5(F_i+H_i),\qquad u_{i-1}=q_i-\tau(u_i).
\]
Keep the two thresholds, the range of \(q_i\) and the code alphabet. On every reference position the reference output admits exactly one predecessor triple. The function `unique_inverse` checks the two choices of \(H_i\) on all 12 positions in all eight phases. Starting sufficiently far right, equality of the raw output through \(j\) would recover the reference code at \(j-1=d_s\), a contradiction. With no code discrepancy only the physical left edge can change a join, so the next raw discrepancy is at most 2.

In particular, an infinite orbit without a return would have \(d_s\to\infty\). Any bounded subsequence gives bounded raw positions one step later and then bounded lengths at the next frame boundary. A backward move by \(h>0\) requires \(r_{s+1}-d_{s+1}=h+1\). The last raw discrepancy must then be hidden in the code. The only way two distinct sums share a code is a change by 9. This follows directly from the code formula, including the same-bit representations of a raw 9.

### Which retreats can occur

The [backward checker](front_retreat.py) keeps a second predecessor layer to constrain which sums can have the correct residue. Here is the finite induction used to bound \(r_{s+1}-d_{s+1}\).

For a growth code \(u\), suppose the reverse incoming bit is \(R\) and a forward outgoing bit is either given or free. The only raw candidates are \(u,u+9,9\) in range. For each \(a\) compute \(b=\lfloor(a+R)/10\rfloor\) and \(f=u+10b-a\). Require a bit \(f\) agreeing with the prescribed value if any and the threshold at \(a\). Moving left passes \(b\) and requires forward bit \(f\) at the previous site only if \(a=9\). The stay inverse above passes the other three quantities. Apply both tests to two successive predecessor layers at the same site. All bits are passed to the next site together.

Start on the periodic right at every spatial residue and close this finite set under moving left through exactly matching output letters. At a proposed last changed letter require a different raw sum but the same code. Continue to the left allowing either lift of the prescribed code. When the set becomes empty, the hidden interval cannot be that long. This is an overestimate since the unprocessed left side remains free. A physical computation with the full tested interval away from the outer edge must pass every test. This suffices on the hypothetical path with \(d_s\to\infty\).

| Input pair phase \(s\bmod8\) | Upper bound on \(r_{s+1}-d_{s+1}\) | Maximum backward movement |
| :- | -: | -: |
| 0 | 3 | 2 |
| 1 | 3 | 2 |
| 2 | 4 | 3 |
| 3 | 2 | 1 |
| 7 | 3 | 2 |

### Comparing speed with the center

Use a state \(x=(t,i,u,F)\) where \(t=s\bmod8\), \(i=(d_s-n+2\lfloor s/8\rfloor)\bmod12\), and \(u,F\) are the differing code and the outgoing stay bit at \(d_s\). There are 1,928 initial labels after removing the reference code and applying the compulsory stay bit on a mixed run. On a low-to-high run the first join is at least 10 and later joins are 9, so \(u=-1\) requires \(F=1\). On a high-to-low run the first join is at most 8 and later joins are 9, so \(u=10\) requires \(F=0\).

An edge from \(x\) to \(y\) records the actual displacement \(a=d_{s+1}-d_s\). To verify all nonnegative displacements, supply the preceding code and stay bit, require their join to yield the stated \(F\), and use reference codes to the right. Compute the next raw letters and codes with both choices of the remaining incoming bit. Five places to the right suffice by the lemma and the last possible propagation through a 9. For a negative displacement the last changed raw letter is precisely at \(d_s+1\). The right-to-left inverse starts there and proceeds through matching codes to the first different one. Allow a free output stay bit there subject to the mixed-run rule.

For the admitted edges compute integer labels \(P\) satisfying
\[
 \sigma(x,y)=2a-1+P(x)-P(y)\ge0.
\]
The labels are generated by relaxation and the program checks every inequality afterward. The quantity \(s-2d_s+P(x_s)\) is bounded below along a physical orbit and decreases by \(\sigma\). If all sufficiently late transitions are admitted, only finitely many can have positive slack. Thus an infinite path must eventually use only zero-slack edges. This is the size-change step. In the language of Ramsey comparisons, on any strict drop between two times the latter integer is smaller. Infinitely many drops would give a subsequence with this strict comparison on every forward pair. An integer lower bound excludes it.

For the zero-slack part, repeatedly delete states missing a predecessor or successor. Enlarge each surviving window by one column on the left, retaining common letters and carry bits across adjacent times, then repeat. On the new input window the next raw sums are computable except at its leftmost position. For that position, with unknown raw letter, the next code is either an ordinary interior value 1 through 8, an extreme \(9e\), or \(9+e-10h\) from a raw 9. Here \(e\) is the outgoing forward growth bit and \(h\) is the reverse bit arriving from the computed region. The code checks every visible overlap and leaves out-of-window data free. A spatial carry check also requires an actual lift of the retained codes with some boundary bits. Every infinite physical path sufficiently far from the edge must have a tail in each refinement.


The verified comparison admits every nonnegative displacement, and all backward displacements in phases 0 through 3 allowed by the bounds above. Define an **exceptional step** to be a strictly backward displacement in any of phases 4 through 7. The rank on the admitted graph has range from \(-16\) to 0. The program obtains the following counts after pruning.

| Additional columns | States | Edges |
| :- | -: | -: |
| 0 | 426 | 720 |
| 1 | 1,292 | 2,816 |
| 2 | 1,516 | 3,012 |
| 3 | 710 | 1,256 |
| 4 | 798 | 1,464 |
| 5 | 672 | 1,168 |
| 6 | 126 | 198 |
| 7 | 0 | 0 |

There are 89 pruning rounds in total. This is a finite computational argument about possible changes of a boundary at arbitrary width. It uses neither a bound on the decimal seed nor a list of candidate prefixes.

### A quantitative recurrence test

Let \(U_N\) be the sum of the distances moved backwards on exceptional steps among the first \(N\) pairs. Write \(M\) for the largest absolute potential, \(R\) for the sum of the pruning rounds, \(m\) for the larger of 5 and the last refinement depth, and \(L_*=2R+1\). Here \(M=16,\ R=89,\ m=7,\ L_*=179\). On any infinite guarded path either

* \(D_t\le m+18\) infinitely often, hence the path supplies a finite return, or
* \(\displaystyle \liminf_{N\to\infty}\frac{U_N}{N}\ge\frac{1}{(M+4)L_*+1}\).

To see this, if \(d_s<m\) infinitely often, the next raw position is at most \(m+2\). When the next pair index is odd, one further step gives raw position at most \(m+6\). Rounding at the resulting frame proves the first alternative. Otherwise work on the tail where \(d_s\ge m\), so all windows and backward tests fit. If a real path consists entirely of tight admitted steps, each pruning round can remove at most one vertex from each end. Enlarging the window costs no vertices, since the actual preceding letters and bits supply a consistent lift of every surviving subpath. Since the last graph is empty, every run of \(L_*\) admitted steps must contain at least one unit of positive slack.

Count from a fixed start on this tail. If \(B\) of \(N\) steps are exceptional with total retreat \(U\), the others form at most \(B+1\) runs. They give at least \((N-B)/L_*-(B+1)\) slack. Even on exceptional steps the same slack formula gives a lower bound of \(-2U-(M+1)B\) in total. Using \(B\le U\), the sum on the entire interval is at least
\[
 N/L_*-1-(M+4+1/L_*)U.
\]
The sum telescopes to \(2(d_{s+N}-d_s)-N+P(x_s)-P(x_{s+N})\), bounded above independently of \(N\) for this fixed physical start. Division and passage to the lower limit prove the bound. A finite initial segment has no effect.

Thus even a subsequence of times with vanishing average exceptional retreat forces a bounded recurrent prefix. Counting exceptional times alone would lose the distances in the next example.

### A shorter test for an actual return

The function `visit_return` implements this check. On visits to \(d_s<m\) record only \(s\bmod48\) and the first \(m\) codes, giving at most \(48\cdot12^m\) records. A repeated record suffices, provided the guards have been checked through the next strictly later even pair time after the second visit. Indeed the reference at absolute positions is identical after 48 pairs. All remaining codes already agree with that reference. The growth joins, and then all stay outputs, are therefore identical on the extended half rows. At the next strictly later even pair time the two entire extended inputs agree. This uses at most one more pair after the stay, with identical physical boundary data.

The two physical prefix lengths there differ by \(24b\) and the phase is the same. Reading the longer prefix in the equal extended row gives precisely the shorter prefix followed by \(2b\) tiles. The intervening segment is the required physical return. The argument works even if the two original raw words at the recorded times differ in many places. As a result, a finite guarded run with more than \(48\cdot12^m\) such visits and the closing steps already contains a witness. The test can stop at the first repetition.

### What a long retreat looks like on a physical row

Use the [two-frame merger](CARRY_ABSORPTION.md#2-a-finite-decimal-family-with-independent-substitutions) at frame phase 5. Write
\[
 L=(17,6,11,4,7,2,12,11,9,18,5,10,5,18),\quad
 J=(9,0,1,1,1,7,9,11,17,17,17,18).
\]
Start with \(LJ^k\) for any \(k\ge1\). At pair phase 4 of the resulting calculation the last changed code is at \(12k+14\). At phase 5 it is at 11 while the raw discrepancy still reaches \(12k+15\).

Indeed the phase-6 frame begins with a prefix of length \(15+12k\). Its last inserted half-block ends in 11 in place of 15, hence the last code differs there. The following mixed 9 has the usual polarity. After the next pair the final six entries are the reversed complement of the replacement row \(15,6,8,8,6,15\), whose six codes agree with the standard ones. This applies to every inserted copy. For the remaining endpoint, the 15-letter exterior in the merger proof is identical for every choice. Substitution at the next pair gives the last differing exterior code at 11. The checks replay the complete prefixes for \(k=1,2,5\). Thus even an arbitrarily large retreat can occur within two legal frames. These initial words are supplied directly. The [preceding-frame obstruction](CARRY_ABSORPTION.md#4-what-the-first-departure-from-a-standard-neighbor-requires) rules out that replacement with extra hypotheses on earlier seams.

### Controls and remaining construction

On the decimal family `finite_prefix(5)` the original prefix update, the counter and the one-frame automaton agree for 96 frames.

| Frames | Reduced length | Tile count | Minimum count needed for the next 24 frames | Net change |
| :- | -: | -: | -: | -: |
| 0 | 255 | 50 | 3 | −3 |
| 24 | 315 | 47 | 3 | −3 |
| 48 | 375 | 44 | 3 | −3 |
| 72 | 435 | 41 | 2 | −2 |
| 96 | 483 | 39 | | |

At frame 3 the bare step fails, while a single tile makes the step legal. The scale parameter in this family changes the initial exterior as well as the supply of tiles. Arbitrarily long finite runs therefore give no fixed initial core with an infinite path.

For a separate control I let the left inputs to the last six columns vary independently in each frame. The following four steps take the suffix to its complement.

~~~text
 7  1  8  6  4  7
 9 18  9  4 14  0
 6 14 14 17  5  7
18 13  1 14 10  5
11 17 10 12 14 11
~~~

The four complementary steps return to the start. The [test](../tests/test_reduced_prefix.py) supplies the preceding raw sum and incoming bits explicitly for each step and checks the terminal conditions. The [optional strip model](reduced_strip.py) permits this relaxation. The eight steps leave open whether one physical exterior can supply these bits at successive times.

An unconditional proof of recurrence by this argument would follow from showing that every indefinitely surviving physical path has a subsequence with \(U_N/N\to0\), or by finding a return on the paths with sustained retreat as well. Existence still requires a surviving path. The direct construction target is a repeated seven-code record at the same clock with the intervening history supplied by one exterior. A second sufficient target is one infinite reduced path with bounded initial tile requirement, even if the path never returns.

## Reproduction

Run from the repository root with assertions enabled. The finite proof uses Python integer arithmetic. The arithmetic controls and tests do not require a solver for the relaxed cycle.

~~~powershell
python -B -m research.reduced_prefix
python -B -m research.front_retreat
python -B -m unittest tests.test_reduced_prefix tests.test_ramsey_decimal tests.test_exceptional_dynamics tests.test_carry_absorption
~~~
