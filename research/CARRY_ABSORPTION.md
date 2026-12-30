# Carry absorption at a finite decimal boundary

16 December 2026 · [Mixed seams](EXCEPTIONAL_DYNAMICS.md) · [Decimal replay](carry_absorption.py) · [Local arithmetic in Lean](../formal/Continuum/Absorption.lean) · [Tests](../tests/test_carry_absorption.py)

**Decimal existence remains open.** For every \(k\ge1\) there are \(2^k\) distinct decimal seeds of width \(35+24k\) which follow alternating growth and stay for eight additions and then coincide as integers. A pair of neighboring blocks changes the intervening carry, preserves the two exterior interfaces and disappears into the original wave. The same finite prefix works for every \(k\). That prefix does not return after the eight additions.

## 1. When a difference disappears

Use mirror sums in units-first order. A pair consists of a growth G and a stay S. Two pairs form a frame. The symbols \(C_t,Q_t,B_t,Z_t,C_{t+1}\) describe five consecutive rows of one block in the [eight-frame cycle](mixed_seam.py). An exposed end is next to a 9 with opposite reset bits on its two sides. A transmitted closing seam is a 9 in \(Z_t\) whose incoming bits differ. These definitions concern the actual sums, including their neighbors.

Let \(f,b\) be the two outgoing growth bits at a site with sum \(p\). Write
\[
 u=p+f-10b,\qquad v=p+b-10f.
\]
Then \(v=\tau(u)\), where \(\tau\) exchanges \(-1,10\) and fixes \(0,\ldots,9\). The growth joins are \(q_j=u_{j-1}+v_j\), with missing end codes zero.

**Exact absorption criterion.** Two physical growth inputs of equal width have identical next mirror sums exactly when their entire \(u\) words agree. Indeed \(u_{-1}=0\) and \(u_j=\tau(q_j-u_{j-1})\) reconstruct the unique candidate from the joins. One further addition then gives the same integer, since the folded sums determine that addition. The two integers just after growth can differ.

For \(1\le x\le8\), changing \(x\) to \(x+9\) leaves its own code unchanged. Each run of raw 9s must also retain its directional bits if the run itself is unchanged. For example, reflect the half words \((17,3,9,6,12)\) and \((17,3,9,15,12)\). The adjacent 9 changes code from 9 to \(-1\), so the growths differ. This is why a reset on only one side does not certify the whole row.

## 2. A finite decimal family with independent substitutions

Use \(C=C_5=(0,13,8,13,0)\), \(D=(0,1,1,1,7)\), and write \(\bar X\) for digitwise subtraction from 18 on mirror sums. Define
\[
 L=(17,6,11,4,7,2,12,11,9,18,5,10,5,18),\qquad
 J(X)=9\,X\,9\,\overline{X^{\rm rev}}.
\]
Choose \(X_i\) independently from \(C,D\). Put \(A=LJ(X_1)\cdots J(X_k)\) and form the row \(A\,9\,C\,9\,A^{\rm rev}\). Split the mirror sums into ceiling and floor halves with the larger digit at the leading end. The central sum 8 is even, the initial digit is 9 and the choices differ at actual sums. The width is \(2(14+12k)+7=35+24k\).

**Proof of the merger.** For \(k=0\), the two checked prefix updates from phases 5 and 6 give, in order,
\[
 (17,13,14,5,14,4,3,6,13,9,16,5,18,5,15),\qquad
 (17,6,11,4,7,2,13,13,1,1,12,2,13,4,8,13).
\]
These are direct substitutions in [cap](mixed_seam.py). All-standard insertions follow by the insertion identity. To replace an individual insertion, here are the two frame calculations for its first half, omitting the transmitted 9s at the ends of each closing join row.

~~~text
          Standard                      Replacement
C5        0 13 8 13 0                   0 1 1 1 7
Q5        10 4 12 12 4 10               10 1 2 2 8 17
B5        0 10 5 5 10 0                 0 3 4 4 17 14
Z5        1 6 10 6 1                    3 7 8 12 13
C6        3 13 0 13 3                   7 14 17 5 7
Q6        13 7 4 4 7 13                 17 12 13 13 12 17
B6        6 15 8 8 15 6                 15 6 8 8 6 15
Z6        12 14 16 14 12                12 14 16 14 12
C7        5 10 14 10 5                  5 10 14 10 5
~~~

The second half is the reversed complement at each row, since reversing interchanges directional bits and complementing inverts both. At the shared cut the two \(B_5\) end codes change from \(0,9\) to \(5,4\). Their sum stays 9. The neighboring \(Z_5\) joins change from \(1,17\) to \(13,5\), so the opposite incoming bits exchange sides. At the two *outside* cuts, the first code stays 0 and the first internal join stays low, with complementary data on the other end. The exposed joins in each \(Q\) retain their reset polarities. Thus the exterior receives exactly its original bits, including when two replacements touch. In \(B_6\) all six codes agree. At addition seven the entire mirror-sum rows coincide by section 1, and at addition eight so do the integers. The outer 17 at growth inputs and the alternating schedule are inherited from the all-standard row.

For \(k=1\) the following two seeds merge into the third integer.

~~~text
93624166593539507470593539507460492529406460492529456132538
93624166593539501114569999507460498885430000492529456132538
935241671061624703575296424703575296424703575296427161067132638
~~~

The first six exterior sums return, but at zero-based index 6 the input 12 becomes 13. The two frames also advance the center from phase 5 to phase 7. The substitutions are erased at every chosen site, so changing their initial number or placement cannot repair subsequent behavior of the common orbit at that width.

### Three other finite connections

[The replay](carry_absorption.py) reconstructs the digits, adds the reversed integer at every step and compares every folded sum with the column recurrence. All three examples alternate growth and stay for the ten additions checked. No claim about their eventual orbits follows.

* **949910220947649012009848** joins the prefix \((17,8,17,18,1,0,4,3,0)\) to the first six sums of the phase-11 periodic row, counting phases in pairs here. One may insert complete copies of that 12-position row before the six sums and reflect the prefix. At phase 13, positions 8 and 9 carry \((6,15)\) in place of \((15,6)\). The neighbors are 8 and 12. Restoring the latter pair and its reflection gives the same next growth. At phase 14 the six positions starting at 9 agree with the wave. At phase 16 position 9 is 12 rather than 14.
* **97732223134322243031213768** gives the central seven sums \((14,13,9,8,9,13,14)\) after one addition and \((9,7,9,18,9,7,9)\) after two. Both outside 9s come from 14. The center reaches phase 7 after six additions and phase 0 after ten. The extracted prefix completes frame 0, then loses the required outer 17 in frame 1.
* **9441309259341214214120429429020448** supplies an asymmetric input at positions 6 through 11. Its codes are \((9,4,-1,9,5,8)\). The next seven sums are \((9,13,14,8,14,13,9)\), so both seams transmit. Two additions from the start give the same seven sums as the second example at that time. After six additions the recovered block and seams are \((9,5,10,14,10,5,9)\). After ten they are \((2,10,14,12,14,10,17)\).

The last two examples have different ancestry even though their recovered blocks agree. The asymmetric input pairs the code \(-1\) with 9 at the central join, giving 8. A symmetric input cannot do this. In both examples the intermediate six sums \((15,15,17,17,15,15)\) differ from the standard \((6,15,8,8,15,6)\) in four positions. They have the same six codes, and the full reflected growth agrees with the one obtained by substituting the standard five sums two additions earlier.

## 3. What can be absorbed inside one block

Normalize complementary blocks by replacing each sum \(p\) by \(18-p\) and each bit by its opposite, which sends \(u,v\) to \(9-u,9-v\). This is local to a block with its incoming bits. In normalized coordinates let both ends of \(C_6\) be low resets, exposed to mixed seams as in the standard wave. Require the six \(B_6\) codes to be
\[
                    (6,6,8,8,6,6).
\]
Then the five internal joins of \(Z_6\) are \((12,14,16,14,12)\). Transmitted seams give \(C_7=(5,10,14,10,5)\).

Here is the reverse calculation without assuming reflection symmetry of the block. Read from each end toward the middle, interchanging the directional conventions on the right. Write \(x\) for the end sum, \(u,v\) for the codes of the next sum and \(c\) for the facing code of the middle sum. The first three joins are \(10+x,m=x+v,r=u+c\). Since \(x\) is low, \(v\ge0\). The joins \(m,r\) are resets, since a stay at 9 gives only 0, 9 or 18. Write \(j,k\) for their high bits and \(t\) for the bit of the corresponding \(r\) from the other end. The exposed join receives a zero from outside. Thus
\[
 2x+j\in\{6,15\},\quad 2m+1+k-20j\in\{6,15\},\quad
 2r+j+t-20k\in\{8,17\}.
\]
The first two equations give \(x=3,m=7,k=0\) or \(x=7\) with \((m,k)=(12,1),(17,0)\). In the middle alternative \(u=5\), so \(k=1,t=0\) would require \(r=18\) and \(c=13\). Thus \(k\le t\) at either end and the two bits agree. Substitution gives the following possibilities.

* In form P the end is 3, the next sum is 4 or 13 and the facing middle code is 0.
* In form O the end is 7, the next sum is 5 or 14 and the facing middle code is 8.
* In form M the end is 7, the next sum is 9 and the facing middle code is 9.

The middle codes from the two sides are partners under \(\tau\), so the form agrees at both ends. The middle raw sum in P is 0 or a 9 between high resets. In O it is 8 or 17. In M the inner 9s require a high middle, so it is 18. A physical odd center has even middle, which eliminates the extra lifts 9 and 17 there.

If only the final \(C_7\) is given, the six-code hypothesis follows with one extra boundary datum. Assume both closing seams transmit and the last \(B_6\) code is 6. All five \(Z_6\) joins are resets. Parity of \(5,10,14,10,5\), with the exterior incoming bit opposite the first join bit, forces all five bits equal. The low branch would end in join 2, impossible with a last code 6 and a preceding code at least \(-1\). The high branch gives the five joins above. Inverting from the right gives exactly the six codes. A shared join 9 then passes the complementary end code to the next block.

## 4. What the first departure from a standard neighbor requires

Consider any strip of consecutive phase-5 blocks, normalizing alternate blocks as in section 3. Suppose each \(C_5\) has low exposed ends, all closing seams of \(Z_5\) transmit, and each \(C_6\) has low exposed ends and the prescribed six \(B_6\) codes. Start beside a standard neighbor, so the first code of \(B_5\) is 0 and the first internal join of \(Z_5\) sends bit 0 toward the seam.

**First departure rule.** Either the block produces the standard \(C_6\) and passes the starting data on to its neighbor, or it produces \((7,14,17,5,7)\) and passes code 5 and bit 1 in normalized coordinates. In the second case the input \(C_5\) has codes \((0,1,1,1,7)\). This gives the replacement of section 2 up to code-preserving lifts. In particular, a nonstandard first block requires a change also on the neighboring side of the cut. The rule imposes no length bound on the strip and does not require symmetric blocks.

**Proof.** From either end of \(Z_5\) call the first two internal joins \(l,m\) and the middle join \(r\). At a reset \(l\) let its bit be \(i\). Transmission makes the outside incoming bit \(1-i\). All end sums in section 3 are odd and different from 9, so \(l\) is a reset and the bit reaching it from \(m\) must be \(i\) as well. Thus the end sum is \(2l+1-20i\). At the starting side \(i=0\), so \(l=1\) in P or \(l=3\) in O and M. The first code being 0, the next code is exactly \(l\).

**M cannot start here.** To produce the adjacent 9 the bit from \(r\) must be 1, opposite \(i=0\). The bit coming back from \(m\) toward \(l\) is 0, so \(m\) must be the low reset 4. It sends 0 into \(r\). The middle output 18 now requires equal zero inputs at \(r=9\), which sends 0 back. This contradicts the required 1.

**P propagates the data.** Now \(l=1\), the second code is 1 and \(m=2\) or 6 according as the second output is 4 or 13. The third code is therefore 1 or 5. If the middle output is 0, both inputs at \(r\) are 0. The low case \(r=0\) would need code \(-1\) from the far side. Its partner 10 would make the far join \(m\) at least 9, whereas it must equal 2. The high case \(r=10\) forces 5 on both sides. Both \(m\)'s equal 6, hence the second codes are 1 and the outside codes are 0.

The only other P middle is a 9 flanked by two 13s. Its inputs are opposite. The far \(m\) sends 1, so parity of the two 13s requires \(r\) to transmit opposite bits, hence \(r=9\). The near code is 5 and the far one 4. The far \(m\) would equal 16, requiring a code \(16-4=12\), impossible.

**O changes the cut.** At the starting end \(l=3\) and \(m=2\) or 7. The third facing code is thus \(-1\) or 4, giving inward code 10 or 4. A middle output 8 requires equal inputs 0. If \(r=4\) the far side would have to supply 0, and if \(r=14\) it would have to supply 4. The far side also has bit 0 in this case. Its \(l=3\) permits a second facing code at most 4. For \(r=4\) the far \(m=7\) would need a second code 7. For \(r=14\) the far \(m=2\) would need a second code \(-2\). Both fail.

For output 17 the far side sends 1, making \(r=8\) or 18. The internal joins from left to right must be \((3,7,8,12,13)\) or \((3,2,18,16,13)\) by the stay equations. Inverting the growth from the starting code 0 gives \(B_5\) codes \((0,3,4,4,8,5)\) or \((0,3,10,8,8,5)\). In the second case the third letter is a mixed 9, high on the left and low on the right.

Now use the preceding growth and stay. Write the joins in \(Q_5\) as \(10+x,M,N,R,S,10+y\) with low ends \(x,y\) in \(C_5\). From the right, \(2y+[S>9]\) is 5 or 14, and the adjacent output is 8 or 17. If \(y=2\) the high \(S\) must be at least 13, exceeding \(y+10\). For \(y=7\) the low \(S\) is 3 or 8, and \(S\ge y-1\) forces 8. Thus the penultimate code of \(C_5\) is 1 and \(R\) sends 0 toward \(S\). In the second branch the fourth output is 8, so \(R\) is a low reset. The third output 9 needs opposite inputs. Yet the first code of \(B_5\) is 0 and its second is 3, forcing \(M\) low as shown below. This eliminates the second branch.

Indeed the first output is 0 or 9. A 9 with code 0 requires the second output to be 12 and \(x=4\) with \(M\) high, forcing \(M=15>4+10\). Hence \(x=0\) and \(M\) is low. For the remaining branch \(R\) gives 4 or 13 and is low. The second output 3 or 12 gives \(M=1\) or 5, respectively. The third output 4 or 13 then gives \(N=2\) or 12 respectively, since its two incoming bits are zero. The third code of \(C_5\) is 1 or 7, so \(R=2\) or 8. At 8 its output would be 17. Only \(R=2\) remains, proving the asserted input codes. Direct substitution gives the table in section 2.

The far code and bit pass through a transmitted 9 and normalize to the same data at the next block. Induction therefore applies until the first change. At that point a reflected complementary replacement can restore the original outside data in just one further block. This argument does not claim that every possible continuation has length two.

### A third frame gives a strip obstruction

Add two hypotheses to the first departure rule. Require the preceding \(Z_4\) seams to transmit as well, and require the first inward \(B_4\) code at the starting cut to be the standard 6. Then **no first departure exists anywhere along the strip**. This does not exclude the pair in section 2, whose initial row is supplied directly.

First suppose O occurs. Its \(C_5\) ends must be 0 and 7 and its three interior sums each 1 or 10. Use \(l,m,r\) now for the first three internal joins in \(Z_4\). Output 0 at the first join under a transmitted seam forces \(l=10\), with a 1 sent into \(m\) and a zero returned. Indeed both output digits must be zero, and a join 9 with two incoming ones would violate transmission. The starting code 6 forces the next code to be 4. Thus \(m\ge3\), and its output 1 or 10 requires \(m=4\) with a 1 arriving from the middle. The third code is 0, so \(r\le10\). It receives 0 from \(m\) and sends 1 back. Output 1 or 10 forces \(r=10\), with a 1 from the far side. That requires facing code 10 on the far side, whose partner is \(-1\). The next join can be at most 9 and cannot send 1 into the middle while giving 1 or 10. This excludes O for all the allowed lifts.

To propagate the earlier boundary data through P we need its possible \(C_5\) inputs. Here \(B_5\) has codes \((0,1,5,5,1,0)\). Read \(Q_5\) from either end as \(10+x,M,N\), with bits \(1,j,k\), and denote the bit at the opposite inner join by \(t\). These joins are resets. The first three outputs obey
\[
 2x+j\in\{0,9\},\quad 2M+1+k-20j\in\{1,10\},\quad
 2N+j+t-20k\in\{5,14\}.
\]
If the first output is 9 its code 0 forces the second output 10. This gives \(x=4,M=14,k=1\), so the next facing code is 10, its partner is \(-1\), and \(N\le9\), impossible. Thus \(x=j=0\). Either \(M=0,k=0\) or \(M=4,k=1\). In the latter case \(t=0\) would require \(N=17>4+10\), so \(k\le t\) from each end. Equality gives just two code words for \(C_5\), namely \((0,0,7,0,0)\) and \((0,4,8,4,0)\).

In both cases the raw ends are 0. Hence the first and last joins in \(Z_4\) are again 10. The second raw letter cannot have code 0. Its low neighbor rules out a 9 with that code, and the join \(m\) receives 1 and returns 0, which rules out output 0. Thus both second letters have code 4. On the starting side \(m\ge3\), so output 4 or 13 forces \(m=6\), returning 0 from the middle and leaving third code 2. At the far end the second join also sends 0 toward its outside neighbor, so it must be a low reset since its output is 4 or 13. The middle receives two zeros and its output is 8 or 17. Its low outgoing bit forces \(r=4\). The other third code is therefore 2 as well. The far second join now has to be 6, giving second code 4 and end code 6. Both starting codes and the required bits are restored across the transmitted seams after complement normalization. Induction proves the claim for any number of blocks.

The additional frame matters. A source of repeated replacements must change the earlier boundary data, introduce a seam birth or leave another hypothesis of the proposition. The two-frame merger by itself supplies no such source.

## 5. How the asymmetric input gets around the central obstruction

At a physical odd center the preceding central join is even, since its two sources are equal mirror positions. In the notation of section 4, for O with middle 8 the only possible preceding internal joins on one side are \((13,6,14)\) with incoming bit 1 and first code 3. For M they are \((13,9,8)\) with incoming bit 1 and first code 8. These follow from the two digit equations at each join and the partner rule, checked in the Lean lemmas named ordinary_parent and forced_parent. Both cases require a flanking output 9 with outgoing bit 1 toward the block and incoming bit 1 from it. The join must be 14. In O the largest possible value is \(10+3=13\). In M the second seed realizes the required 14.

Off center, M can instead have two transmitted seams. On either side the adjacent output 9 forces the bit sent into the middle and the returning bit to be opposite. The middle output 18 forces equal incoming bits, hence a join 8 with both inputs 1. On each side the join producing 7 is 13 and the join producing 9 is 14. Write the first three inward codes of \(B_5\) as \(w,u,s\). The equations \(w+\tau(u)=13,\ u+\tau(s)=14\) give either \((9,4,-1)\) or \(5\le s\le9\). The two inward values of \(s\) sum to 8, forcing \(-1,9\) up to reflection. The latter forces \(u=5,w=8\). This gives exactly the asymmetric codes in section 2.

Even without the standard starting cut, that asymmetric predecessor cannot itself come from a full preceding frame with both ends exposed and reset. Orient it with the \(-1\) on the left. Its first five raw sums must be \(9\) or \(18\), then \(4,9,18\), then \(5\) or \(14\). For either polarity of the exposed left end, the first two stay equations force the second join high. The second growth code is 7 if the incoming bit from the third join is 1 and 3 otherwise. The next two outputs 9 and 18 force the fourth join to send zero to the fifth. If the fifth sends 1 back, the fourth growth code is 1 or 2, so the fifth join is at most 11 with a reset at the far end. It needs at least 12. If the fifth sends 0 back, the fourth growth code is 8, so the fifth join is at least 8 and cannot give 5 or 14 with a zero input and low outgoing bit. The Lean lemmas left_end, middle and right_end verify these implications. This explains why the third seed supplies a transient input.

## 6. A finite return test and its limitation

Let \(T^n\) denote successful successive prefix frames from phase zero, \(I=9\,C_0\,9\,\overline C_0\) and \(F=24b\) for \(b\ge1\). Set \(X=T^F(A)\) and \(D=A I^{2b}\). Suppose \(X\) ends low and the two physical rows formed by adjoining the phase-zero center with seams and reflecting the prefixes have identical growth codes. This suffices for decimal existence.

Indeed the first growths coincide by section 1. Both starting cuts have the required polarity, so all remaining checks in the frame coincide. By the [insertion identity](EXCEPTIONAL_DYNAMICS.md#6-insertion-a-finite-return-criterion-and-real-decimal-seeds), \(D\) follows the successful first eight frames of \(A\) with the inserted copies. It follows that
\[
 T^{F+8}(A)=T^8(D)=T^8(A)I^{2b}.
\]
Since the clock resets after eight frames, \(T^8(A)\) is itself an exact return witness. Thus code equality can recognize an earlier entry to a returning orbit. It does not enlarge the class of periods certified by exact returns.

On the 373-digit control the 207-position prefixes after 24 frames differ at 72 raw sums and 71 codes. The first discrepancy is still 1 versus 2 at index 42. No rearrangement of code-preserving lifts fixes it. The unresolved construction needs the finite exterior to supply and recover the correct residues. A possible way to avoid section 4 is to allow a 4 or 14 to create a seam and then recover both cuts and the exterior over a longer period. The second seed realizes the birth alone.

## Verification

The Lean file checks local arithmetic implications over integer sums and bits. The correspondence with decimal addition, the strip induction and the return argument are hand proofs. The tests cover the paired family, the three other explicit seeds, larger versions of the first, the inverse code calculation, a neighboring 9 and the failed control. No pattern search is used.

~~~powershell
python -B -m research.carry_absorption
python -B -m unittest tests.test_carry_absorption tests.test_exceptional_dynamics tests.test_three_boundary tests.test_self_similar_interior tests.test_regeneration_ancestry tests.test_binary_relay tests.test_alternating_center
Set-Location formal
lake env lean Continuum/Absorption.lean
~~~
