# What the binary Lychrel proof needs from decimal arithmetic

16 December 2026 · [Decimal construction](DECIMAL_CONSTRUCTION.md) · [Arithmetic](binary_relay.py) · [Tests](../tests/test_binary_relay.py) · [Timing lemmas](../formal/Continuum/RelayTiming.lean)

**Verdict.** Decimal has the same mechanism for passing a carry across growing runs as binary. It also admits a center that returns exactly under a nine-step schedule. That schedule is impossible at the outside of a decimal integer. In fact no permanently transmitting construction with at most four active center positions works in decimal, even if the schedule changes. A second obstruction applies to the binary four-step return with arbitrarily long centers. Neither settles decimal existence.

## 1. The binary construction, in mirror sums

The historical source is [Trigg, Versum Sequences in the Binary System (1973)](https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf). Trigg credits earlier work including Duncan and studies other families as well. [Gaudin's certificate](https://zenodo.org/records/24161949) gives the entry at the eleventh step from 22. [Kusayama's method](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/METHOD.md) separates ends and center by carry signals. The derivation here uses the full symmetric word of sums of opposite digits. A symbol 2 in a binary **sum** word is legal. Concatenation is indicated by spaces, and powers mean repetition.

Starting at 22 in decimal notation, the eleventh binary iterate is 1581. Its sum word is the first line below with \(k=3\). For all \(k\ge1\), the exact four additions are

~~~text
     2  1^k      020    1^k      2
 G   10 1^(k−1)  2112   1^(k−1)  01
 S   2  1^(k+1)  00     1^(k+1)  2
 G   10 1^k      202    1^k      01
 S   2  1^(k+1)  020    1^(k+1)  2
~~~

G adds a digit and S keeps the width. These identities follow from column addition. At the exterior 2 sets the carry to one and the lower 1s pass it to the center. The center returns zero, so the opposite run emits ones. On G the leading 1 is appended, shifting the pairing. In the S rows the 0 just inside the exterior 1 blocks the carry from reaching the top. The center rules below give the middle entries. On S the outer pair 10 becomes 21, adding a 1 to the run, and the first stay also absorbs one pair of center positions.

For a direct safety check, a G output starts with 1 and ends with 0. An S output has outer sum 2 and its two next-to-outer digits differ. In the S input the two second sums are both 0, with incoming carries 0 and 1 respectively. Thus all four outputs are nonpalindromic. The finite entry and the return are checked separately in the tests.

**What grows is the distance between two synchronized computations.** The center returns, the ends return, and an extra position on each side carries the same signal. A longer finite agreement with an infinite exterior would not give this induction.

## 2. The exact center operation in any base

Write \(b\) for the base, \(w=b-1\). The outgoing carry from a column of sum \(a\) and incoming bit \(c\) is \(\lfloor(a+c)/b\rfloor\). It depends on \(c\) exactly when \(a=w\). Consequently, even a multi-column word transmits *both* possible incoming bits unchanged precisely when all of its letters equal \(w\). Every other letter resets the carry, and later columns cannot recover the lost distinction. This rules out replacing a binary transmission line by a nonconstant decimal word if both signals have to pass unchanged.

Take long runs of \(w\) on both sides of a finite symmetric center \(C\). Absorb terminal \(w\)s into the runs. Require a nonempty center and opposite carries through the two runs, so their outputs are complementary and the runs survive. These conditions must hold at every phase. Write \(a=C_0\). The incoming bit is forced to be \(c=[a<w]\), since the last letter is also \(a\) and forces the outgoing bit to be \(1-c\).

Normalize \(C\) in base \(b\) starting with bit \(c\), obtaining digits \(d\) in units-first order. Let \(P(d)=d+d^{\rm rev}\) entrywise. The new middle before removing \(w\)s is

\[
 S(C)=P(d), \qquad G(C)=P(d\,[cw]).
\]

The extra digit under G is the first digit emitted in the opposite run. Remove matching \(w\)s from the ends of the result. An empty result cannot invert the signal. Under G the new first sum is \(b+a\) when \(a<w\) and \(a-b\) when \(a>w\). It is never \(w\). Every G therefore adds one active center position and reverses the signal.

Replacing every sum \(a\) by \(2w-a\) and every bit \(c\) by \(1-c\) complements the emitted digits. Both maps commute with this operation. We can choose the orientation with first sum below \(w\) when analyzing lengths. Actual signals must be restored before fitting an exterior.

## 3. Why the binary clock works only in base two

A two-position center in low orientation is \((a,a)\). Define

\[
 U(h)=(h-1,2h,h-1), \qquad 1\le h\le b-1.
\]

Growth from \((a,a)\) produces \((b+a,2a,b+a)\), the complement of \(U(b-1-a)\). For **even** \(b\), a stay on \(U(h)\) preserves three positions and, after orientation, gives

\[
 U\left(\min(2h,2b-1-2h)\right).
\]

Indeed, with \(e=[2h\ge b]\) the outside sum becomes \(2h-1+e\), and the middle becomes \(2(2h-be)\). For \(e=0\) this is already normalized. For \(e=1\) complement it. This is doubling modulo \(2b-1\) with opposite residues identified.

**Theorem.** In every even base greater than two, starting with two active positions, a growth, any number of stays, another growth and one stay cannot restore the two positions.

After the first growth and stays the normalized triple is \(U(h)\). The next G gives first sum \(b+h-1\). On S that becomes \(2h-2+e'\) for an incoming bit \(e'\) from the inside. Absorption requires \(h=b/2\) and \(e'=1\). But then the triple is \((b/2-1,b,b/2-1)\), whose growth has the two interior sums \(b/2,b/2\). For \(b>2\) they reset the carry to zero. For \(b=2\) they are 1s and transmit the needed bit. This is precisely the difference between \(2112\to00\) in binary and a failed return in higher even bases.

In particular directly transplanting the binary seed's center gives
\(00\to(10,0,10)\to020\to(10,2,2,10)\to0550\) in decimal. The proof covers every choice of the original pair and every delay before the second growth.

## 4. Decimal can close the center under a different schedule

Here is a compatible *internal* nine-step computation. The entries in the middle column are sums. No whole decimal integer is asserted to realize the schedule.

| Next operation | Center before operation | Bit entering center |
|---|---|---:|
| G | 2,2 | 1 |
| S | 12,4,12 | 0 |
| S | 4,10,4 | 1 |
| S | 10,0,10 | 0 |
| G | 0,2,0 | 1 |
| S | 10,2,2,10 | 0 |
| S | 0,5,5,0 | 1 |
| S | 1,10,10,1 | 1 |
| S | 4,1,1,4 | 1 |
| Return | 2,2 | 1 |

The first growth produces the complement of \(U(7)\). Three stays give folded doubling \(7\to5\to9\to1\) modulo 19. The last stay of the table produces \(9,2,2,9\) before absorption, returning exactly to the starting center.

**Why it cannot be the entire construction.** A decimal growth followed by four stays gives an outer sum of at least 16 after those stays, since the positive outer sum at least doubles on each stay. The next growth gives outer sum at least 7. After at most one stay, growth is compulsory. The table instead demands three stays there. The contradiction uses only the exterior. Coordinates deep inside the number cannot change it.

## 5. No indefinitely transmitting decimal center of size at most four

This statement allows the clock to vary without a period bound. It assumes an uninterrupted pair of transmitting runs flanking a symmetric center whose active length after absorption is always at most four. The runs must be present for the center formulas at each step. This does not apply to general periodic backgrounds.

There must be infinitely many growths since positive reverse-and-add orbits strictly increase. At most four stays can occur successively. A surviving one-place center becomes two on growth. A two-place center stays at two on S unless it disappears. Upon G it enters the triples \(U(h)\) up to complementation. These stay at three until the next G, which produces four. Another G from four would violate the size limit. A surviving shrink from four must be to two. Even if the initial center is an unrelated triple or quadruple, a putative infinite trajectory must therefore eventually follow this cycle of lengths.

Normalize a four-place word to \((x,y,y,x)\) with \(x\le8\). Directly after G on a triple \(U(h)\) we have \(x=9-h\) and

\[
 y=\begin{cases}3x+1&x\le4,\\3x-8&x\ge5.\end{cases}
\]

For a stay set \(e=[y\ge10]\). The unnormalized pair becomes \((2x+1+e,2y-19e)\). If the first coordinate is 9 the ends are absorbed. Otherwise reflect both coordinates about 9 when the first exceeds 9.

The absorbing set is \(x=4,\ y\le9\). The first inverse image on still-active words consists of \(x=1,\ 10\le y\le14\) or \(x=6,\ 14\le y\le18\). This follows by setting \(2x+1+e\) equal to 4 or 14. Pulling those inequalities back once more gives

\[
 (0,[5,7]),\quad(8,[2,4]),\quad(2,[17,18]),\quad(5,[10,11]).
\]

None of these three sets intersects the two straight lines from the triple. Pulling the last set back once and intersecting with the lines forces \((8,16)\). The resulting stays give \((0,5)\), \((1,10)\), \((4,1)\), then the center \(2,2\) up to complement. The [Lean inequalities](../formal/Continuum/RelayTiming.lean) establish these implications by integer arithmetic. No center words were enumerated.

Thus four stays are compulsory and the incoming triple had \(h=1\). From the returned pair the next G starts at \(h=7\), and the exterior permits at most one stay before another G. Neither 7 nor 5 is 1. There is no second return. This proves the claim.

## 6. A separate four-step obstruction for centers of arbitrary length

Assume continuous transmission and strict GS alternation. Even allowing a complemented return, an active center cannot return after four steps. Here is a direct column proof, independent of the bounded-size argument.

There are two growths, so exactly one pair of ends must be absorbed over the two stays. Rotate to just after that absorption, and complement if necessary. Write the successive centers as \(X,Y,Z,W\), with \(X_0=x<9\). The first stay removes no pair. The last gives \(9,X',9\), with \(X'=X\) or \(18-X\). Continue each center on its right with the transmitting 9s when reading more columns than it contains. Opposite incoming bits on the two sides still define all these equations.

For a word \(P\), call the two outgoing carries \(f_i,b_i\) in the low and high directions. Put \(v_i=P_i+b_i-10f_i\), \(u_i=P_i+f_i-10b_i\). Off 9 these coincide and equal \(P_i-9[P_i>9]\). At 9 the possibilities are 0,9 or the opposite pair \(-1,10\). On G the child at \(i\ge1\) equals \(u_{i-1}+v_i\). On S it equals \(2P_i+f_{i-1}+b_{i+1}-10(f_i+b_i)\).

We have \(Y_0=10+x\). To make the final 9, \(Z_0\) must be 4 or 14. As \(Z_0=2x+b_1(Y)\), this forces \(x=2\) or 7 and \(b_1(Y)=0\).

* If \(x=7\), \(W_0=4\) and \(b_1(W)=0\). Now \(7\le Y_1\le9\). Values below 9 give \(Z_1\ge15\) and \(W_1\ge11\), impossible. Thus \(Y_1=9,\ X_1\in\{2,11\},\ Z_1=9\). Hence \(W_1\) is 4 or 5. Its stay output must be 7 or 11, forcing 5, an inward bit 1 and the complemented return. Now \(u_1(Z)=0\) and \(v_2(Z)\le9\) because the previous forward carry is 1. Thus \(W_2=9\) with opposite carries, giving 9 instead of the required 16 or 7.
* If \(x=2\), \(W_0=14,\ b_1(W)=1\). Since \(W_1=4+v_1(Z)\le14\), the required output 2 or 16 forces \(W_1=10,\ b_2(W)=1\), an ordinary return and \(Z_1=6\) or 15. If \(Z_1=6\), then \(Y_1=2,\ X_1=0,\ b_2(Y)=1\). To give zero at the next column we need \(W_2=9\), so \(v_2(Z)=3\). But \(Y_2\) is 9 or 10 and hence \(Z_2\) is 9, 0 or 1, a contradiction.
* For the remaining \(Z_1=15\) we get \(Y_1=7,\ b_2(Y)=0,\ X_1\in\{5,14\}\). Then \(4\le Y_2\le9\), \(Z_2\ge8\) and \(W_2=6+v_2(Z)\le15\). Its stay output forces \(X_1=5,\ W_2=12,\ b_3(W)=0\). Thus \(Z_2=15,\ Y_2=7,\ b_3(Y)=1,\ X_2\in\{2,11\}\). Now \(5\le W_3\le9\). Its output forces \(X_2=11,\ W_3=5,\ b_4(W)=0\). Hence \(v_3(Z)=-1,\ u_3(Z)=10,\ Z_3=9\). Since \(9\le Y_3\le12\), this requires \(Y_3=9\) and \(X_3\in\{7,16\}\). But \(W_4=10+v_4(Z)\ge9\) with no outward carry. It is 9 with both incoming bits zero and produces 18, contradicting either value of \(X_3\).

## 7. Eight-step check with no width cutoff

At a maximum active length \(M\) among G inputs of a putative four- or eight-step cycle, rotate and complement to begin with a low first sum. For each group of four phases use padded lengths \(M,M+1,M+1,M\). Each length is sufficient because G reverses parity and S preserves it. Phase two, just before the second growth, starts with a 9 since its length before padding is at most \(M-1\). That growth discards one spacer on either side. Extend on the right by 9s even if the physical center is shorter than the prefix being examined. This extension is valid for the ideal transmitting boundary because both carries pass through it unchanged. The center need not be bounded by the prefix length.

The [scalar model](relay_strip.py) and [packed Lean check](../formal/Continuum/Relay.lean) retain twelve positions, leave the inward boundary free, and impose only necessary equations. The first G emits with the preceding high digit \(9c\). The second does the same, discards the initial 9 and leaves the new last exposed sum unspecified. Every stay uses both output digits in place. These equations reject both direct and complemented returns at periods 4 and 8. The scalar model accepts the actual padded binary cycle \(020,2112,1001,202\). A separate exploratory 24-step relaxation timed out and establishes nothing for that clock.

The Lean model packs twelve six-bit lanes. Adding 13 tests the bound 18 via bit 5. Adding 22 detects a carry at 10. Checked operands cannot overflow a lane. The statements proved in Lean are contradictions for the packed constraints. The reduction from a center to those constraints is the argument above. The check uses native *bv_decide* verification and its printed axioms include the native verification step. The arithmetic timing lemmas use only standard axioms.

## 8. Implication for the decimal project

The [known 20-column exteriors](DECIMAL_CONSTRUCTION.md) contain non-9s. They cannot transmit an arbitrary input bit unchanged. Their two-addition maps instead transmit a fixed, phase-dependent boundary condition. The impossibility results here do not exclude their 40-pair return. Nor do they exclude larger transmitting centers on longer clocks, nonperiodic constructions, or other binary mechanisms.

The essential constructive question is synchronization. The [exact regeneration criterion](REPEAT_REGENERATION.md) shows that the two-phase model requires a specified code prefix and one bit from the remaining center. A 29-position center produces one complete repeat on each side. A gain of complete repeats must recur on actual images of the center map. A periodic orbit of that map automatically synchronizes with its prescribed exterior. The nine-step decimal relay shows why solving a center in isolation would be insufficient.

Related computational work on two-run templates is reported in [Kusayama's results](https://github.com/dew-web/lychrel-self-similar/blob/main/results/SUMMARY.md) and [Hughes's unrefereed no-go results](https://mathdiscoveries.org/results/lychrel-base10-4run). The center-only statements above have different hypotheses. No priority claim is made.

### Reproduction

~~~powershell
python -B -m research.binary_relay
python -B -m unittest discover -s tests -p test_binary_relay.py -v
python -B -c "import sys; sys.path.insert(0,'.tmp/lyc48solver'); from research.relay_strip import audit; audit()"
Set-Location formal
lake env lean Continuum/RelayTiming.lean
lake env lean Continuum/Relay.lean
~~~

The scalar solver check uses the local Z3 installation in this workspace. The arithmetic and unit tests use only Python's standard library.
