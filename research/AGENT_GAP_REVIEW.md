# Decimal Lychrel proof review and next agent assignment

[Agent handoff](agent_results/mixed-seam-prefix/2026-12-16_1710_agent/HANDOFF.md) · [Carry absorption](CARRY_ABSORPTION.md) · [Boundary equations](EXCEPTIONAL_DYNAMICS.md) · [Focused replay](check_agent_gaps.py)

**The remaining constructive task is to join the physical outer sum 17 to a periodic interior with a complete, repeatable carry history.** I recommend the five-position wave at 48 growth and stay pairs as the first target. Its surviving pulse is locally feasible even with both outward and inward carry constraints at the wave. A proof of impossibility at that period would still leave other periods and other interiors open.

## 1. What the report establishes and what needs review

I inspected the saved evidence and model code, replayed the two main representatives, and ran a separate constrained check at the primary odd pin. I did not rerun the large meet-in-the-middle computations or independently certify every solver exclusion.

* The primary width-17 representative fails the central sum in frame 12, counting from frame 0. The agent's primary width exclusions concern the specified return with a fixed exterior cut. Its left filter keeps prefixes in directed cycles. That filter needs periodicity, so the width bounds alone do not exclude aperiodic survival. A timeout or an unknown solver result supplies no exclusion.
* There is a small consequence of the reported phase-0 bound. A phase-7 return at width 16 would advance one successful frame to a phase-0 return at width 17. The insertion identity commutes with this shift. Thus under the reported exclusion, the first open width in phase 7 is at least 17. The bound concerns exact returns.
* The width-one descent is the right type of proof for excluding an entire mechanism. Its verifier checks the shorter cut explicitly at phase 0. For an audit, check that every transition used in advancing the shortened prefix has the required terminal polarity and closing bit at all phases. The complement of phase 0 handles phase 2. Supply the odd-phase step explicitly. For the other six waves keep the listed pair periods on every conclusion.
* In the geometry-2 result the 1,600 and 2,560 shells classify an event that gains a repeat. An orbit must also supply the next shell from its own output. The counts alone give no regeneration rate.
* The bridge code imposes alternative values as hard constraints. In the diagnostic scripts some loops record only satisfiable alternatives, dropping unknowns. Before using an allowed-value list in an exclusion proof, ask one solver query for any violation of the entire list, with no prior locks derived from that same list. Save the status, solver input and, when available, a checkable proof. In particular, the saved pin-2 run at eight free columns lists time 3 as unknown. Symmetry or a later direct query can settle it.

### The seven-position near miss fails a necessary condition

Let \(S\) be the sum of the entire mirror-sum row. This is twice the digit sum. Each reverse-and-add step doubles it modulo 9. A return after \(F\) frames, each of four additions, inserts complementary tiles whose total sum is zero modulo 9. Hence
\[
                 (16^F-1)S=0\pmod 9 .
\]
For \(F=16b\) and \(3\nmid b\), this requires \(S=0\bmod3\). In wave A both centers sum to 1 modulo 3, so the prefix must sum to 1 modulo 3. For wave B the required residue is 2. When \(3\mid b\) this test imposes no restriction. Likewise it does not restrict the primary \(24b\) clock.

The reported wave A prefix of length 15 at phase 1 sums to 110. Its starting row sums to 296, so it cannot return in 16 or 32 frames. The first period allowed by this test is 48 frames. Direct decimal replay already loses the center by frame 15 and differs in 14 of the 15 original prefix positions at frame 16. The frame counter measures survival. It gives no distance to a return.

Wave B at phase 0 is the complement of wave A at phase 1, and conversely at the next phase. Their periodic interiors agree after a phase change and a half-tile shift. Keep the physical edge fixed under any reduction, since complementing 17 would change the problem.

### The paired family has a uniform obstruction

After eight additions all members of the family in [section 2](CARRY_ABSORPTION.md#2-a-finite-decimal-family-with-independent-substitutions) with at least one insertion have a common prefix of 47 folded sums. It consists of the 16-position updated exterior, two copies of \(I_7\) and the seven-position center with seams. This follows by reflecting the complementary blocks for the shortest member and inserting more full tiles for the others.

A known prefix determines the low-end digits by forward addition with carry zero. The corresponding high-end digits require one unknown incoming bit. Retain just the common prefix of output sums under both bit values, checking that the width change agrees. Iterating from addition 9 leaves 21 known sums before addition 55, beginning \(6,18,11\). The first 54 additions alternate growth and stay. Addition 55 stays again and gives leading digit 7 and last digit 6. This rules out perpetual alternation for the entire family, independently of the choices of substitutions. It makes no prediction that a palindrome is eventually reached.

## 2. The two carries at a pinned boundary

A pin is a position \(m\) from which the entire inward tail agrees with the reference wave at every time. Write \(p,q,y\) for the input, post-growth and post-stay rows, and \(f,b,F,H\) for the forward and reverse growth and stay bits. For a periodic tail containing resets in both rows, the four interface bits \(f_m,F_m,b_{m+1},H_{m+1}\) are forced.

The reverse growth bits follow from the known tail. If \(p_m\ne9\), the forward growth bit is immediate. Otherwise take the first reset \(r>m\). The two possible values of \(f_m\) propagate unchanged to \(r-1\). Switching from 0 to 1 increases \(q_r\) by 1, since the low digit at the reset increases by 1 and the high digit from its neighbor is fixed. All later joins agree, so \(H_{r+1}\) is fixed. But
\[
 y_r \equiv 2q_r+F_{r-1}+H_{r+1}\pmod {10}.
\]
The change would be 1, 2 or 3 modulo 10, contrary to the pinned output. Thus \(f_m\) is fixed even at a 9. All joins from \(m+1\) onward are now fixed. The same digit equation at \(m+1\) fixes \(F_m\). The incoming reverse bits from the wave are fixed as well. At the pin itself the backward stay bit \(H_m\) is computed with the actual local join \(q_m\), which need not be the wave join.

The existing strip code supplies the two reverse bits from the right. Also impose the wave's forward bits \(f_m,F_m\) at the pin. This strengthens the relaxation and makes its right interface exact. At pin 1 with eight free columns and period 48, I checked the true wave as a positive control and queried the disjunction of all deviations outside the claimed list. In this model the neighbor must equal the wave except for \(6\to15\) at pair 13 and \(12\to3\) at pair 37. A single pulse at 13 with **no pulse at 37** is satisfiable. Do not force complement symmetry on the unknown part of the strip. Its incoming left data are still free.

Zero padding is also exact for a physical strip. Put an infinite row of zero sums before the physical 17. Those sums reset both growth bits to zero. The first physical join remains 8, so its backward stay bit is zero and the added zeros stay zero. This gives a direct small-width reduction whenever a free-left strip theorem uses only the local equations and permits such padding. It does not turn a free-left solution into a physical one.

## 3. Can a new 9 replace transmission without changing the center?

Assume the two initial seams are 9s with opposite reset flanks. Use the center table \(C,Q,B,Z,C'\) of [the mixed-seam calculation](mixed_seam.py). Suppose the next center and its two 9s have exactly their prescribed values. Consider one closing seam. Let \(r\) be the ordinary code of the nearest \(B\) letter, \(u\) the last prefix code and \(q=u+r\) the closing join. The first \(Z\) letter is a reset with bit \(h\). Its output fixes the bit arriving from the seam to \(1-h\), since changing one incoming bit changes the corresponding digit. The seam can give 9 only from 4, 9 or 14.

* If \(h=1\), a replacement for transmission must use 4, so \(u=4-r\).
* If \(h=0\), it must use 14, so \(u=14-r\).

For a high adjacent \(B\) letter, \(-1\le u\le9\). For a low letter, \(0\le u\le10\). The exceptional code 10 needs a low inward bit and the code \(-1\) needs a high one. The required alternatives for the primary wave are
\[
                11,-5,11,-4,-2,14,-2,13.
\]
All fail even the unrestricted code range. For wave A the alternatives are \(10,-4\), and for B they are \(13,-1\). The apparent endpoint cases fail the directional condition. The same test excludes births in the listed width-one and width-two waves. Thus the suggestion of injecting a 4 or 14 into the unchanged primary cycle cannot work. A construction using birth must alter at least one of these hypotheses.

### The three-position wave gives a genuine transient

For the cycle beginning at \((0,14,0)\), only phases 1, 4, 7 and 10 pass the range test. Complementation pairs 1 with 7 and 4 with 10. In phase 4 the last prefix sum \(x\) is high. Its output at the first stay is \(2x-19+i\ge1\), where \(i\) is the incoming forward bit. The required code 0 could then only come from a 9 between high resets, impossible next to the low \(B\) letter 4.

In phase 1 the center is \((5,8,5)\). The seed **949185342470948** has prefix \((17,8,18,1,15)\). It gives a closing join 4 and then the desired \(9,1,14,1,9\). At the next closing join it gives 7, yielding 15 instead of 9.

Here is a hand argument for the obstruction at that next frame, for independent review. Normalize the complementary phase locally. Let \(x\) be the high endpoint. At phase 1 its first-stay output is \(2x-19+i\), and a birth requires code 2. Hence \((x,i)=(10,1)\) or \((15,0)\). The next phase has \(B_0=2\) and must transmit, so the new endpoint \(x'\) must have \(2x'-19+i'\) equal to 7 or 16. Thus \(x'=13\) or 17.

The closing join immediately before the 4 is \(L=v+2\), where \(v\) is the penultimate prefix code after the first stay. This join must send zero into the 4 and receives zero back. Therefore \(L=6\) or 8 and the forward carry into \(L\) must be 1. In particular \(v=4\) or 6.

For \(x=10\) the join just before the exposed end in the first stay is at most 11 and sends 1. With zero received from the exposed end, it produces 9 at a mixed join or at most 3 at a high reset. Neither gives the required code.

For \(x=15\) this join is \(m=u_{\rm prev}+6\ge5\) and sends 0. To produce code 4 or 6 it must give 13 or 15, so \(m=6\) or 7 with incoming bit 1. Hence \(u_{\rm prev}=0\) or 1. The preceding join \(J\) is at most 11, sends 1 and receives zero from \(m\). If \(J=9\), its output is 9 beside a high reset, of code at most zero. A join of 10 yields at most 1. At 11 the previous growth code must be 10, which occurs in a run of 9s between a high and a low reset. The first join entering that run is low and the intervening 9s copy zero, so the bit entering \(J\) is zero. Its output is then 2. Consequently the join feeding \(L\) is at most \(2+6=8\), contradicting the required 1. At the physical outer end a missing earlier code is zero, and the first join is 8, or 10 under complementation. Neither supplies an additional case. This argument assumes the next frame retains the prescribed exposed ends.

## 4. Assignment for the independent agent

Save work in a new dated subfolder of `research/agent_results/mixed-seam-prefix/`. Keep the previous run intact. Include a short proof, exact reproducer, solver inputs, results with unknowns retained, and a candidate file for any positive result.

**First priority. Decide physical reachability of the 48-pair wave.** Implement a symbolic spatial reachability calculation at fixed period. In each time slice a cut after column \(j\) can carry the state
\[
             (u_j,f_j,b_{j+1},F_j,H_{j+1}).
\]
An edge to the next cut chooses the raw sum at \(j+1\), checks both growth carries and its code, forms \(q_{j+1}=u_j+\tau(u_{j+1})\), checks both stay bits and imposes the resulting raw sum at the next time, including the wrap. Use the exact threshold and digit equations. At the source use \(u_{-1}=f_{-1}=F_{-1}=0\), \(b_0=1,H_0=0\), and require the first raw sum 17 at all times. At the target match the periodic wave across the cut, either by one pinned column with the four constraints in section 2 or by testing compatibility with the first wave column. Do not require the last free column itself to equal the wave.

Work backwards from the odd pulse and forwards from the physical edge. Include even pins and their allowed residue changes before making any all-width claim. A symbolic inductive separator containing the source and closed under one spatial edge, disjoint from every terminal state, suffices for an exclusion at this period. A successful path gives a periodic half-line. Cut far enough inside its exact tail to place the moving center, reflect, and verify the full finite return and one extra inserted block. If there is no separator yet, report which interface traces survive both directions.

**Second priority. Use the 1,104-node exterior only with a proved attachment to the physical edge.** Check which states are reached from 17 with compatible reverse carries. Intersect those states with the backward set above. An infinite periodic left extension by itself supplies no finite seed. For the reported seven-position prefix the return multiplier would have to be divisible by three. Retain the residue test from section 1 for the seven-position wave. Do not assume the phase-13 defect must be paired with its complement.

**Third priority. Test departures which change the center and its neighbor together.** Audit the third-frame argument in [section 4 of the absorption note](CARRY_ABSORPTION.md#4-what-the-first-departure-from-a-standard-neighbor-requires) and the local calculation in section 3 above. If the physical strip cannot reach the fixed wave, seek a longer cycle of boundary data in which an exposed end changes polarity or the prescribed center is temporarily replaced. Require the prefix to regenerate the substitution. A one-time merger cannot renew the exterior.

**Acceptance.** For a witness record the seed, phase, clock, full prefix and inserted block. Verify the preconditions for every addition, the return at the declared clock, and the insertion identity for arbitrary copy count. The existing `research.check_seam_witness` verifier expects primary phase 0. For a different wave or starting phase, adapt the verifier and cross-check against direct integer addition. A complete impossibility proof must specify its wave, periods, and boundary assumptions.

## Reproduction

From the repository root run the focused arithmetic checks. The second command also uses the agent's existing Z3 installation and eight-column strip builder. It does not rebuild any candidate census.

~~~powershell
python -B -m research.check_agent_gaps
python -B -m research.check_agent_gaps --pin
~~~
