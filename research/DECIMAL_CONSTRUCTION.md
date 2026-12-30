# Constructing a decimal orbit with alternating growth

16 December 2026 · [Plan](LYCHREL_PLAN.md) · [Arithmetic and center maps](alternating_center.py) · [Tests](../tests/test_alternating_center.py) · [Lean theorem](../formal/Continuum/AlternatingGrowth.lean)

**Open.** No finite decimal seed is proved here to alternate forever. We have an explicit family for every prescribed finite duration, and a map on finite symmetric center words for which **any periodic point** would give an infinite construction. The latter is a sufficient theorem with an unproved existence hypothesis. Neither result settles 196.

## 1. Why alternation suffices

Put \(T(n)=n+\operatorname{rev}_{10}(n)\). G adds one digit, S keeps width fixed. Use the full symmetric word \(p_i=d_i+d_{w-1-i}\) of opposite digit sums, with a doubled center at odd width. Each legal word is realized by splitting a sum \(p\) as \(\lceil p/2\rceil,\lfloor p/2\rfloor\), the larger digit toward the leading end. All splittings have identical futures after one addition.

For any positive seed of width at least two, perpetual GS alternation forces outer sums \(17,8,17,8,\ldots\). If \(a\) is the outer sum before growth, it cannot be 9, since this would give outer 10 and a second growth. Hence \(10\le a\le18\), and the next outer sum is \(a-9\). The following stay gives \(a'=2(a-9)+u\) with \(u\in\{0,1\}\). Thus \(18-a'=2(18-a)-u\). A deficit of at least two would increase without limit. The only possibilities are 17 and 18.

An 18 produces a 9 with second sum at least 8. A stay there forces outer 18 with second sum at least 16. The next growth then gives outer 9 with second sum at least 10, forcing a second growth. This uses the [two-column inequalities](../formal/Continuum/OrderedSpeed.lean). Thus only 17 remains. A growth from 17 cannot produce a palindrome by the [decimal criterion](../formal/Continuum/Criterion.lean), and the output of the stay has odd outer sum 17, impossible for a palindrome.

The new Lean theorem *decimal_alternation_suffices* checks this implication including overflow. Its hypotheses include the entire infinite schedule. A second theorem *decimal_alternating_family* derives the conclusion from an indexed family with a positive initial integer of width at least two, a fixed positive number of GS pairs per block, and a return to the next member's mirror sums after each block. Matching integers are unnecessary because the full mirror sums determine the next integer and the present width. The specific family and center arguments below are mathematical proofs with Python checks.

## 2. A family with a uniform proof for every duration

Use the [three recorded exteriors](agent_results/2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json). In phase \(t\bmod8\) write \(U_t=A_tB_t^\infty\) from outside inward. These are formal one-sided words. The two carry directions have to agree with the actual exterior of a finite integer. In the Python file, *Exterior.check* verifies the low and high column equations on the stem and a whole repeat, loop closure of both carries and the pending high digit for G. The two outer sums are 17 and 8. A spatial repeat by itself gives no center closure.

For the third exterior let

~~~text
A = HDE5E436ACH
B = 388205HB51BGG8H366624EHC3206640239H39D20A5FADA3H
~~~

Here A through I as letters denote 10 through 18. Let \(D_k\) be \(AB^k\) with its final letter removed. Its length is \(10+48k\). For **any** finite symmetric middle \(C\) with sums between 0 and 18 and an even central sum if odd in length, including the empty word, use the full row

\[
              D_k\, C\, \operatorname{reverse}(D_k).
\]

**Theorem.** For \(k\ge1\), 80 additions follow GS alternation, contain no palindrome and return a row \(D_{k-1} C' \operatorname{reverse}(D_{k-1})\) with \(|C'|=|C|+136\). Consequently every member is safe for at least \(80k\) additions. The initial width with empty center is \(20+96k\).

**Proof.** Suppose the first \(h\) letters match the exterior at phase \(t\). Let \(j<h\) be the last matched letter unequal to 9. The carry from the center through column \(j\) is determined by that letter. Thus all outward carries up to and including \(j\) match the exterior. Low-side digits through \(j\) agree. High-side digits through \(j-1\) agree. On G the alignment shifts and the common output prefix has length at least \(j+1\). On S it has length at least \(j\). The outer letter fixes which step occurs.

Starting at length 58, the 40 stays each cost one position. Skipping trailing 9s costs an additional eight positions, at zero-based steps 13, 21, 23, 26, 42, 58, 58 and 60. The remaining length is 10. Translating the starting cut by 48 translates each cut by 48 because all inspected letters in the periodic part repeat. The script also checks the translation 58 to 106 at every intermediate step to cover the stem boundary. All larger translates lie in the periodic part. The 80 phases return to phase zero. The final outer sum is 17, so the safety proof in section 1 applies throughout this finite interval. The width grew by 40 while the two matched sides each lost 48, giving the stated center length. Induction proves the result.

For example, using the stated split with one repeat and an empty center gives this 116-digit seed with 80 certified alternating additions by the argument above.

~~~text
97737223569244103963168849233312796210332012592571053857521565725016418411023301168721333184885025820144186531272768
~~~

The direction of the family index matters. This is \(k\mapsto k-1\). Choosing larger \(k\) cannot supply a single finite seed for infinite time.

## 3. Separating the center from the number of repeats

For any of the three exteriors, let \(A=A_0\), \(B=B_0\), \(L=|B|\). Write \(W(C)=A C A^{\rm rev}\) and \(E(C)=B C B^{\rm rev}\). Let \(\mathcal T\) act on full mirror-sum words by exact decimal addition and refolding. Define \(F(C)\) by

\[
 \mathcal T^8 W(E(C))=W(F(C)).
\]

This is a total map on legal center words. The common prefixes guaranteed after eight steps from lengths \(|A|+L\) are 55, 54 and 54 respectively. The stem lengths are 39, 39 and 11. All intermediate cuts remain in the periodic region. Thus every input has eight safe steps, and \(|F(C)|=|C|+2L+4\).

**Commutation.** For every legal \(C\),

\[
                 F(E(C))=E(F(C)).
\]

Compare the two inputs one repeat apart. At each step their guaranteed exterior lengths differ by exactly \(L\). The remaining central words are identical initially. In the matched portions the last non-9 positions \(j\) differ by \(L\). From \(j\) to its reflected position, the two old words agree after translation, including skipped 9s and the common middle. The carry entering this segment at the low end agrees by periodicity of the forward carry. Its output digits are therefore identical. On S these digits supply exactly the new middle after the prefix of length \(j\) is removed on both sides. On G the new middle after the prefix of length \(j+1\) uses a subset of those same digits. This proves the induction. Removing the common stem at time eight leaves exactly one additional copy of \(B\) on each side.

Consequently, given \(k\ge1\) copies,

\[
        \mathcal T^8 W(E^k(C))=W(E^{k-1} F(C)).
\]

This identity works for arbitrary middles and explicitly accounts for both boundaries. It turns the question of replenishing a repeat into a question about the center alone.

Strip as many whole \(E\) layers as possible, writing \(F(C)=E^v(C')\) uniquely with \(C'\) reduced. The reduced map sends \(C\) to \(C'\), and the available repeat count changes by \(v-1\). The exact length equation is

\[
          |C'|=|C|+4-2L(v-1).
\]

**Cycle theorem.** A cycle of length \(r\) for the reduced map gains \(2r/L\) repeats, a strictly positive integer. Rotate the cycle to start at a longest center. Every partial repeat gain is nonnegative by the same length equation. One initial repeat suffices. The return maps the entire family with \(k\ge1\) to the family with \(k+2r/L\) repeats. Thus any such cycle yields a decimal Lychrel seed by the splitting recipe. In particular a bounded forward orbit of reduced centers suffices by finiteness.

For an aperiodic construction it suffices that \(\sup_j (|C_j|-4j)<\infty\). Given an explicit upper bound \(D\), take \(k\ge 1+\lceil(D-|C_0|)/(2L)\rceil\). The same telescoping length equation guarantees at least one repeat at every checkpoint. This allows a growing center and measures the growth in the same coordinates as the available exterior.

## 4. Both 20-column exteriors reduce to one two-phase map

Label the first two exteriors by \(i=0,1\). Their entire repeating regions satisfy

\[
 B_{1-i,t}[j]=B_{i,t+2}[j-5]
\]

with indices modulo 20 and phases modulo 8. This identity is checked directly in *check_phase_alignment*. After GS, move the cut five places toward the exterior and switch \(i\). The rule below requires no stem, whole integer or guessed carry.

Let \(\operatorname{emit}(C,c)\) normalize the word from left to right with carry \(c\), returning the digit word and the outgoing bit. Write \(P(d)=d+d^{\rm rev}\) entrywise. The constants at the old cut are

| Phase | Last G input \(a\) | Last S input \(s\) | Four exposed letters \(V\) |
|---|---:|---:|---|
| 0 | 1 | 6 | 12, 15, 9, 7 |
| 1 | 14 | 8 | 7, 4, 15, 0 |

Use juxtaposition for concatenation. Define

\[
 \begin{aligned}
 (d,e)&=\operatorname{emit}(C,\lfloor a/10\rfloor),\\
 Q&=P(d\,[(a\bmod10)+e]),\\
 (u,\_)&=\operatorname{emit}([s]\,Q\,[s],1),\\
 H_i(C)&=V P(u) V^{\rm rev}.
 \end{aligned}
\]

Indeed \(a\ne9\) fixes the carry entering the center. On G the shifted pairing includes one more high digit, the normalized copy of \(a\) with incoming \(e\). For S the two copies of \(s\) delimit the exposed middle. The low carry entering the first \(s\) is 1 in both phases. The high copy transmits no carry farther out because \(s<9\). The remaining four newly exposed letters on either side are precisely \(V\) and its reverse. This proves the displayed formula even for an empty or odd center.

The alignment gives \(H_i E_i = E_{1-i}H_i\). Inserting an old repeat before GS inserts the phase-shifted repeat in the result, since both cuts are in the periodic region and all other emitted digits agree by the two boundary equations. Four alternating applications move the cut by 20 and return to the original phase. Starting with one actual repeat, these four operations give exactly \(F_i\).

**Smaller construction target.** Apply \(H_i\), switch phase, and strip maximal whole repeats of the new type. If \(v\) are removed, the center length changes by \(11-40v\). Any periodic point, with phase included, must have period divisible by 40 since 11 and 40 are coprime. Grouping the pairs four at a time gives a cycle of the eight-step reduced map. More specifically, a 40-pair return would give \(T^{80}\) adding one full repeat to each side. No periodic point has been established.

One can produce arbitrarily large *one-time* reductions by changing the second sum of the first 20-column repeat from 4 to 13 and reflecting the change. Its neighbors 7 and 15 are non-9s. Growth erases this change because both sums reduce to 4 after subtracting nine times their carry. The altered word can have arbitrarily many repeats inside. This observation cannot supply recurring gain. The remaining question is whether the two-phase map **regenerates** the necessary alignments on its own images.

## 5. A restriction even when the center is allowed to vary

Suppose that at successive eight-step checkpoints a fixed-size central region is flanked by a growing exact prefix of one of the three exteriors and its reflection. The cut advances by two positions each time. Let \(s_j\) be the actual digit sum and \(c_j\) the contribution from the center, including half the doubled center sum when applicable. Decimal reversal preserves digit sum modulo 9, so \(s_{j+1}\equiv 4s_j\bmod9\). The difference \(s_{j+1}-s_j\equiv3s_0\bmod9\) is constant. Consequently

\[
 c_{j+1}-c_j\equiv3s_0-B[h+2j]-B[h+2j+1]\pmod9
\]

for a starting cut offset \(h\) in the repeating region. For either cut parity the sequence of added pair sums has primitive period \(L/2\). To check this, for each prime divisor \(p\) of \(L/2\), compare position 0 to position \(L/(2p)\). They differ in every case, as verified by *verify_period*. All other starting offsets rotate one of these two sequences. Thus any eventual center period at the eight-step checkpoints is a multiple of 10, 10 or 24 respectively. Even a fixed center of arbitrary length cannot work in these growing-prefix constructions. This argument says nothing against a genuinely aperiodic or expanding middle.

## 6. Checks and scope

From the repository root run

~~~powershell
python -B -m research.alternating_center
python -B -m unittest discover -s tests -p test_alternating_center.py -v
Set-Location formal
lake env lean Continuum/AlternatingGrowth.lean
~~~

The direct checks include ordinary integer reversal, the family with arbitrary center samples, the commutation and the two-phase formula. The Lean check returned only propext, Classical.choice and Quot.sound. It covers section 1. Sections 2–5 are separate mathematical arguments.

Two targeted symbolic center equations were also tried with the existing local Z3 installation. The call *system(Exterior(i),10,0)* with \(i=0,2\) returned unsatisfiable at the respective single-period returns. These models require the prescribed cut at every intermediate time. A relaxed moving-interface attempt with free interior returned unknown under a time limit. These diagnostics have no bearing on the correctness of the general proofs and do not exclude larger centers, other alignments, or more general returns. No exhaustive enumeration of patterns was used.
