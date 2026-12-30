# Opposite inequalities for a signed order-two score

[Exact replay](order_two_threshold.py) · [Order-two quotient](ORDER_TWO.md) · [Vanishing tests](SIGNATURE_ALGEBRA.md)

I obtained a contradiction for a signed linear threshold on the complete ordered counts of one and two carry events. At time 30 the orbit of 196 forces a strict preference for \(XY\) over \(YX\), where \(X,Y\) are two zero-carry loops. Three substitutions preserving the full order-two signature force the opposite preference at time 95.

## The predicate

Let \(p(n)\) be the row of sums of opposite digits, \(F\) the map induced by reverse and add, and \(\tau\) the first time all sums are below ten. Put \(S_h=\{p:\tau(p)\ge h\}\). I require
\[
 J_0(p(196)),\qquad
 J_t(p)\implies p\in S_1\ \text{and}\ J_{t+1}(Fp).
\]
Every accepted row then has \(\tau=\infty\). Write \(w(p)\) for the seven-field event word and \(N_{ef}(w)\) for the number of positions \(i<j\) carrying \(e,f\). The signature \(\pi_2\) consists of all these counts and all single-event counts.

**Theorem.** No such predicate on the legal rows is given on \(S_{10}\) by a positive threshold on
\[
 H_t(w)=b_t((N_e(w))_e)+\sum_{e,f}c_{ef}N_{ef}(w)
\]
with fixed real pair coefficients. The function \(b_t\) of the histogram is arbitrary, so it may include the width, the two endpoint records and a time-dependent threshold. The proof applies equally to a nonnegative threshold. It also applies if the other coefficients depend on time and histogram, provided \(c_{XY}-c_{YX}\) cannot change sign.

## Three substitutions and two controls

Use
\[
 X=(0,0,0,0,0,1,0),\qquad Y=(0,0,0,0,0,3,0).
\]
Swapping adjacent \(XY\) to \(YX\) decreases \(N_{XY}\) by one and increases \(N_{YX}\) by one. Every other count stays fixed, because each position outside the pair precedes both or follows both.

At time 30 the folded sums are \(4,4,1,3,6,9,10,6\) with even width. Swapping the records at indices 2 and 3, counting from zero, gives the word of \(2221355335430122\), whose first free time is 10. Since this control must be rejected while the orbit input is accepted, \(c_{XY}-c_{YX}>0\).

I continue from the actual orbit input, making substitutions just before the additions at times 40, 83 and 86. Each substitution exchanges two disjoint adjacent pairs in opposite directions. Here the numbers in each pair indicate the sums in the incoming word, and the indices mark the first record of each pair.

~~~text
Time    Indices    First pair    Second pair
 40       5, 7        9,6            6,9
 83       6, 8        4,8            8,4
 86       9,14       12,10          10,12
~~~

The [verifier](order_two_threshold.py) checks by ordinary integer arithmetic that the two pairs have precisely reversed full records at each step, that the two exchanges together give the legal event word of the specified substitute and that each substitute lies in \(S_{10}\). Their two changes in ordered counts cancel, so equality of \(\pi_2\) forces acceptance of each substitute. Induction through the following additions therefore gives an accepted row at time 95 with folded pairs
\[
 1,3,5,10,12,11,7,4,7,12,9,4,6,5,3,1,1,7,9,8,10,9,8
\]
and even width. This is a row forced by the predicate. The orbit itself was followed directly through time 40.

The records at indices 14 and 15 are now \(YX\). Replacing them with \(XY\) gives the word of
\(1235664246523312145455444544301023246323565210\), whose first free time is 18. Acceptance of the forced row and rejection of this control imply \(c_{YX}-c_{XY}>0\), the contradiction.

## Scope

Both exchanges compare rows with the same histogram. More generally, any successful test of \(\pi_2\) must reverse its direction of preference along this one coordinate difference between the two contexts. This excludes any globally monotone dependence along that direction, including a nonlinear one. The argument leaves arbitrary decision functions on \(\pi_2\) open and does not settle the fate of 196.

The certificate uses only the three displayed substitutions and the two controls. It can be verified without enumerating any quotient layer by running `python -B -m research.order_two_threshold` from the project root.
