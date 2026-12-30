# Ramsey comparisons and persistent decimal carries

17 December 2026 · [Literature and definitions](REWRITING_LITERATURE.md) · [Clique checker](ramsey_clique.py) · [Arithmetic checks](ramsey_decimal.py) · [Symbolic check](ramsey_pin.py) · [Tests](../tests/test_ramsey_decimal.py)

**Universal termination remains open.** I obtained a quadratic bound on the duration of a fixed carry bit, a forced eight-addition pattern if the first two cuts stay covered together, and a counterexample to the proposed comparison of aligned resets. The pattern applies to an infinite tail under an assumption. No decimal seed has been shown to maintain that assumption. The proofs here have arithmetic and automaton checks but no Lean formalization.

## 1. Which event must happen

Write \(T(n)=n+\mathrm{rev}(n)\) for a positive decimal integer and continue even after a hit. In a row of width \(w\), number digits \(d_j\) from the units end. Put
\[
 p_j=d_j+d_{w-1-j},\qquad f_0=0,\qquad
 f_{j+1}=\lfloor(p_j+f_j)/10\rfloor .
\]
The bit at cut \(i\) is \(f_i\), for \(1\le i\le w\). A growth G has \(f_w=1\), and a stay S has \(f_w=0\). On S the outer sum at least doubles. A G sends an outer sum \(a\ge10\) to \(a-9\), and sends 9 to 10. This gives at most four consecutive stays and three consecutive growths.

A free row has all bits zero, equivalently all sums at most 9. By the [decimal criterion](../formal/Continuum/Criterion.lean), an addition hits a palindrome precisely on a free input or an input entirely in \(\{0,11\}\). The latter gives a free output. Thus universal positive-time termination is equivalent to every seed eventually visiting a free row. Restarting at arbitrary times gives infinitely many such visits on every orbit if universal termination holds.

## 2. A size-change proof for every single cut

**Theorem.** In any interval of consecutive additions on which cut \(i\) exists and its bit is constant, the number of additions is at most
\[
 B(i)=\min\{10^i-1,\,5i(i+1)/2+40i\}.
\]
In particular, every block of \(B(k)+1\) additions starting with width at least \(k\) sees both bit values at **each** of the first \(k\) cuts. The times can differ.

### A regular comparison

Write \(L=n\bmod 10^i\) and \(J=\mathrm{rev}(n)\bmod10^i\). Since the leading digit is positive, \(1\le J<10^i\), even if the number ends in zeros. Then
\[
 L'=L+J-10^i f_i .
\]
Throughout a constant-bit interval, \(10^i-1-L\) strictly decreases for bit 0 and \(L\) strictly decreases for bit 1. This proves the exponential bound. On actual digit words written units first, insert a common cut marker after digit \(i-1\). A synchronous automaton can remember the last unequal digit before that marker. This tests the strict comparison on the two endpoints for any \(i\), covers an entire constant-bit segment and has no infinite directed clique. All members of such a clique would have to share a single finite cut. The [checker](ramsey_clique.py) verifies both comparisons. They use digit words, since a folded sum row alone need not determine its original low digits.

### Reducing the bound to a quadratic

Fix a common bit \(b\). At position \(i-1\), let \(a,h\) be the units-side digit and its mirror. For \(b=1\) replace both by their complements to 9. In either convention the next normalized units-side digit satisfies
\[
 a'=a+h+[f_{i-1}\ne b].
\]
Consequently it is nondecreasing and there are at most nine strict increases. A plateau step has \(h=0,\ f_{i-1}=b\). Split the plateau steps according to \(a\).

* At \(a=9\) the steps form a final interval and the same bit persists at cut \(i-1\). This reduces the cut by one. At \(i=1\) such an interval is impossible. For \(b=0\) it would require leading digit zero, and for \(b=1\) it would require \(f_0=1\).
* For each \(1\le a\le8\), a stay on a plateau produces a positive normalized mirror digit at the next time. For bit 0 that digit is \(a+r\), with \(r\) the physical carry entering the mirror. For bit 1 it is \(a+1-r\). Hence a stay must be the last plateau step at that value. At most three growths can precede it. All eight intermediate levels cost at most 32 steps.
* At \(a=0\), both physical digits are 0 for bit 0 or both are 9 for bit 1. I claim that this initial plateau contains at most \(i-1\) growths. For cut 1 the plateau is impossible by the same boundary argument. At a growth followed by another plateau step, the next mirror digit comes from the old column paired with position \(i-2\). Its incoming bit is \(b\), forced by the extreme pair at \(i-1\). For bit 0 the old sum there is at most 9 since \(f_{i-1}=0\), and producing digit 0 forces sum 0. For bit 1 the old sum is at least 9 and producing digit 9 with incoming 1 forces sum 18. In either case the normalized lower digit is zero before **and after** this growth, since the outgoing bit at cut \(i-1\) is \(b\). It is nondecreasing throughout the plateau. Taking the last growth with a following plateau step therefore gives an initial zero plateau at cut \(i-1\) containing all but at most one growth. This proves the claim by induction. With at most four stays between growths or at either end the cost is at most \(5(i-1)+4\).

Writing \(U_0=0\) for the empty terminal case, the bound thus satisfies
\[
 U_i\le U_{i-1}+9+32+5(i-1)+4=U_{i-1}+5i+40.
\]
Summation proves the theorem. It uses the same cut for each plateau, and the recursive call keeps the same physical bit value. The proof does not combine different cuts into a decreasing thread when the bit changes.

## 3. Two cuts force an eight-step pattern

Call a step covered if \(f_1=1\) or \(f_2=1\), equivalently \(p_0\ge10\) or \(p_1\ge10\). Consider the tail after the width is at least six.

**Theorem.** The following three eventual properties of any one orbit are equivalent.

1. Every step is covered.
2. Growth and stay alternate indefinitely.
3. The first three sums at successive growth inputs follow this cycle, up to phase.

| Phase | Input to G | Input to S |
| :- | :- | :- |
| A | \(17,5,0\) | \(8,13,5\) |
| B | \(17,6,11\) | \(8,14,8\) |
| C | \(17,8,17\) | \(8,16,16\) |
| D | \(17,13,14\) | \(8,12,9\) |

The result applies even when the initial seed has already hit. A seed at the start of such a tail would escape, because neither outer sum allows a hit and each stay has a high second sum.

### Outer sum

On a covered step with outer sum \(a\le9\), the second sum is high. Hence the next outer sum is \(2a+1\) for \(a<9\) and 10 for \(a=9\). For \(a\ge10\) it is \(a-9\). The map has the cycle \(17,8\), the cycle \(2,5,11\) and paths into these or into 9. The following two inequalities exclude the other possibilities.

At 9, the second sum is at least 10. The growth gives outer 10 and second sum at most 8. The next growth gives outer 1 and second sum at most 9, contradicting coverage. At 11 a growth gives outer 2 and second sum at most 11. Indeed the high-side digit from the outer sum is at most 2 and the low-side digit is at most 9. If covered, the following stay gives outer 5 and second sum at most 3, also impossible. Thus a permanently covered tail reaches \(17,8\). The [outer rank check](ramsey_decimal.py) counts at most eight transitions before reaching 8, 17, 2 or 9.

Conversely perpetual alternation forces \(17,8\) by the [outer-sum argument](DECIMAL_CONSTRUCTION.md). To obtain 17 after a stay from 8 requires a carry into the leading digit. The second sum must be high or be 9 transmitting that carry. In the latter case the next second sum is 9, since the two incoming bits there are 0 and 1. Growth from \(17,9\) then gives \(8,7\) or \(8,8\), preventing the next return to 17. This proves eventual coverage.

### Second sum

Write \(b,c\) for the second and third sums at growth. The following second sum \(s\) at the stay is \(b+8\) for \(b\le8\), and \(b-1\) for \(b\ge10\). At 9 it is 7 or 8. Since \(s\ge10\), one must have \(b\in[2,8]\cup[11,18]\). At the next growth
\[
 b'=2(s-10)+e,
\]
where \(e\) is the bit from the third sum on the high side at the stay. After one return \(b'\le15\), and after two \(b'\le13\). Values 2 and 11 immediately leave the allowed set, and 7 leads to 10 or 11. Removing these leaves
\[
 3\to3,\quad 12\to3,\quad 4\to4,5,\quad
 5\to6,\quad6\to8,\quad8\to12,13,\quad13\to4,5.
\]

### Third sum

Let \(r\) be the carry entering the high-side copy of \(c\) on G. For \(b\le8\) define \(x=(c\bmod10)+[c+r\ge10]\), and at \(b=13\) take \(x=((c+1)\bmod10)+[c+r\ge10]\). The third sum at the stay is \(d=b+x\) in the first case and \(d=3+x\) in the second. With \(\eta\) the reverse incoming bit at the third sum on S,
\[
 e=[d+\eta\ge10],\qquad
 c'=\begin{cases}
 2d+1+\eta&d\le8,\\
 9(1-\eta)&d=9,\\
 2d-19+\eta&d\ge10.
 \end{cases}
\]
The middle line accounts for both ways in which a 9 can transmit a carry.

**The self-loop at 3 ends.** It requires \(e=1\), so \(6\le x\le10\). At \(d=9\) it gives \(c'=0\), otherwise \(c'\le2x-12\le x-2\) and \(c'\le8\). Thus \(x'=c'\) strictly decreases. This excludes 3 and 12 on an infinite tail.

**The self-loop at 4 ends.** It requires \(e=0,\ x\le5\). At \(x=5\) the next \(c'=9\) precludes another self-loop. For \(x<5\) one has \(c'=2x+9+\eta\). If \(c'=9\), the loop again ends. Otherwise \(x'=2x+\eta\), strictly larger even from 0 because \(c'\ge10\). Here \(5-x\) supplies descent on repeated loops.

**A visit to 5 fixes the future.** Such a visit must occur by the two preceding descents. The forced transitions are now \(5,6,8,13\) followed by 4 or 5.

* At 5, \(e=0\) gives \(x\le4\). Equality gives \(c'=9\), incompatible with \(e=0\) at 6. Otherwise \(c'=11+2x+\eta\), so the next \(x'=2+2x+\eta\) must be at most 3. Thus \(x=c=0\).
* At 6 the alternatives are \(c=11,12\). For a third sum of 12 the stay has \(d=9,\eta=0\), giving \(c'=9\) at 8. Then \(d=17,18\) at its stay, so \(c\ge15\) at 13. For a third sum of 11 the stay gives \(c'=17,18\) at 8. These lead respectively to \(c=13,14\) or \(15,16\) at 13.
* At 13 the possible \(c\) now lie in \(13,\ldots,18\), with \(d=c-5\). A value \(c\ge15\) gives \(e=1,\ c'>0\), impossible on a return to 5. At \(c=13\) one goes to 4 with \(c'=17,18\). At \(c=14,\eta=0\) one goes to 4 with \(c'=9\). All three arrivals have \(x\ge8\) at 4, so they force 5 with a positive third sum. This is impossible. The sole continuation has \(c=14,\eta=1\) and returns to \(5,0\).

Reading these implications back gives exactly the displayed cycle. The argument is a size-change proof on the transient cases. The cycle itself admits no such descent on the three sums.

### Independent finite-window check and a false projected cycle

The [symbolic audit](ramsey_pin.py) uses the low and high digit equations directly. The reverse carry entering the innermost observed position is independent at every step. This enlarges the possible traces and includes every physical trace of sufficient width. The 6-bit signed expressions stay in range, since a digit before its legality check lies between \(-10\) and 19 and an output sum is at most 18. On 22 consecutive GS pairs starting with outer 17 and a high second sum at every stay, a departure from the indicated transition between growth inputs 10 and 11, counting from zero, is UNSAT. A legal transition in the same model is SAT. This proves a finite-window restriction on all widths where the observed pairs exist. The mathematical proof above also gives the unbounded implication.

The [verified periodic exteriors](DECIMAL_CONSTRUCTION.md) give arbitrarily long finite examples. In particular the first exterior has second sums \(12,13,14,16\) at successive stays. Thus every single cut can be forced to change bit within a bounded time while simultaneous clearance of just the first two cuts has **no uniform waiting bound independent of the initial width**.

There is an additional obstruction when extending the proof inward. In phases A through D a proposed fourth sum at G can follow
\[
 7,\ 14,\ 14,\ 8,\ 7 .
\]
The fourth sums at S are \(7,7,13,13\), and the required incoming bits from the fifth position on S are \(0,0,1,0\). The four-position equations admit this projected loop. Already its first two transitions are impossible with a fifth position.

Indeed at A the fifth sum on S is at least 7, because the high-side digit from the fourth sum 7 on G is at least 7. It must send zero toward the fourth position. Its incoming low-side bit on S is zero. Hence its value at the next G lies between 14 and 18. At B the low-side incoming bit at the fifth sum on G is 1, producing a low-side digit at least 5. The high-side digit coming from the fourth sum 14 is 5, since the fifth sum is high. The fifth sum on S is therefore at least 10, contradicting the second required zero. This proof leaves other fourth-position histories open.

## 4. Exact Ramsey test for a proposed comparison

A checkpoint is an input to G. Let \(R\) take a folded checkpoint to the next one when every intervening addition, including the addition producing the next checkpoint, avoids a palindrome. Each edge increases the width by one. If a synchronous regular relation \(H\) contains \(R\) and \(H(x,y)\land R(y,z)\Rightarrow H(x,z)\), then it contains all forward pairs on each safe path. Excluding an infinite directed clique in \(H\) suffices for termination. This is the [transition-invariant and Ramsey approach](REWRITING_LITERATURE.md). An infinite clique in an overestimate can be spurious.

I implemented the following deterministic specialization of the [automatic Ramsey test](https://arxiv.org/pdf/2205.09015). Write \(q\cdot(x,y)\) for running the comparison automaton from state \(q\) with right padding of the first tape. The empty word is \(\epsilon\). Include any legal-domain tests in the automaton.

**Criterion.** An infinite directed clique exists exactly when there are words \(u,v,w\), with \(|w|<|v|\), and states \(q,r\) such that
\[
 q=q_0\cdot(u,u),\quad
 q\cdot(v,v)=q,\quad q\cdot(w,v)=r,\quad
 r\cdot(\epsilon,v)=r,\quad r\cdot(\epsilon,w)\in F.
\]
These equations make all forward pairs from the distinct words \(uv^j w\) accepted.

For necessity, thin the clique in its given order to increasing lengths and take a subsequence converging on every finite prefix to an infinite word \(\alpha\). This uses only a finite alphabet. Choose lengths \(l_i\) and clique words \(x_i\) agreeing with \(\alpha\) up to \(l_i\), with \(l_i\le|x_i|<l_{i+1}\). Thin again so the diagonal state after the first \(l_i\) letters is a fixed \(q\). Color \(i<j\) by the state after reading \(x_i\) against the first \(l_j\) letters of \(\alpha\), padding \(x_i\). Infinite Ramsey gives a subsequence with fixed color \(r\). Choose three indices \(h<i<j\) in it. Take \(u=\alpha[:l_i]\), \(v=\alpha[l_i:l_j]\), \(w=x_i[l_i:]\). The pair \(i,j\) supplies the mixed equation. Comparing \(h,i\) and \(h,j\) supplies the padded loop. Finishing the accepted pair \(h,i\) gives the final equation.

The [finite algorithm](ramsey_clique.py) searches a product of four runs with a flag for the start of padding. This decides the clique condition for a supplied deterministic comparator. A relation accepting only a one-letter length increment passes the no-clique test despite having infinite chains. This is why inductive coverage of nonconsecutive pairs is essential.

## 5. The proposed aligned comparison still permits a clique

Here is a direct obstruction that needs no approximation of the reachable pairs. Let \(X,Y\) be the even folded pair words on 196 at times 4285 and 5713, omitting the constant final marker. They have lengths 895 and 1191. The 1428 additions are safe, both checkpoints have outer sum 17 and both integers are 77 modulo 99. Put each pair in one of six classes, low, high, or 9 with its two incoming bits. In the order low, high, \(9_{00},9_{01},9_{10},9_{11}\) the counts are

| Word | Low | High | \(9_{00}\) | \(9_{01}\) | \(9_{10}\) | \(9_{11}\) |
| :- | -: | -: | -: | -: | -: | -: |
| \(X\) | 380 | 403 | 21 | 27 | 31 | 33 |
| \(Y\) | 545 | 518 | 25 | 33 | 37 | 33 |

Consider the joint color recording all of the following.

* Outer sums, parity, the pair-sum totals modulo 9, pair lengths modulo 296 and the length gap capped at 296.
* The relative order, including ties, of the first and last interior low and high positions in both words, skipping position zero.
* The complete set of ordered pairs of the six classes at common positions. For low and high classes also count each of the four aligned combinations up to 170.
* The six individual class counts in each word up to 20, and in the unmatched suffix of the longer word up to 6.

All are finite-state observations. The carries can be verified on additional tapes and projected away. In particular, this color captures changes between low and high, entry and exit from 9, and changes of either bit at a shared 9.

Take \(V\) equal to \(Y\) followed by 288 zeros and one letter in \(0,\ldots,8\) making its sum divisible by 9. Its length is \(5\cdot296\). The infinite family
\[
 X_j=V^j X,\qquad j\ge0
\]
consists of legal even checkpoints. Every forward pair in it has the color of \((X,Y)\).

To check this, the two original words start and end with non-9 sums, so the tags on each copy are independent of its neighbors. The common part of a comparison consists of diagonal copies of \(V\) followed by \(X\) against the beginning of \(Y\). All six diagonals already occur among the 31 observed class pairs. The four low and high combination counts are already at least 170. The unmatched part includes the original suffix \(Y[895:]\), containing at least six instances of each class. The first interior low and high occur at 1 and 2 in both words. Their last low and high are at 889 and 894 in \(X\), and 1189 and 1190 in \(Y\). For the constructed pair the final occurrences in the longer word are both later than those in the shorter word, in the same order. The length and residue claims follow from the choice of \(V\). The [replay](ramsey_decimal.py) checks the finite arithmetic facts.

Any union of these colors containing \(R^+\) must include the entire clique. This excludes all coarsenings as well. No step from \(X_i\) to \(X_j\) is asserted.

**Size-change consequence.** Even the uncapped six counts, the four absolute interior extremum positions and the length are individually nondecreasing on the actual segment \(X\) to \(Y\). Thus no union of strict decreases in coordinatewise nondecreasing functions of this vector covers \(R^+\). With equal endpoint control labels, ordinary size-change graphs of sound weak and strict decreases on these parameters cannot certify the path either. Repeat the abstract control path and at each junction increase the starting parameter vector from its value at \(X\) to its value at \(Y\). This preserves every weak and strict comparison directed from source to target on the first edge. The resulting infinite assignment prevents any infinite strict descent thread. This argument is for ordinary size-change graphs and the stated controls, excluding extra equality guards or internal constraints at the junction.

## 6. The residual obligation

Let \(m_t\) be the first cut with a carry, or infinity if there is none. After discarding any finite initial time, a putative infinite safe orbit falls into exactly one of the following cases.

1. Eventually \(m_t\le2\). The forced cycle in section 3 applies. The fifth-column contradiction eliminates one projected continuation. The known exterior families still need closure or a proof of eventual failure at the physical center.
2. The least eventual upper bound on \(m_t\) is a finite \(k\ge3\). Cut \(k\) must be reached infinitely often with every earlier cut clear. The one-cut bound forces repeated changes of the responsible cut. There is no proof that these changes exhaust a finite resource.
3. The values \(m_t\) are finite and unbounded. Every fixed prefix is simultaneously clear at some arbitrarily late times. Its length can still be less than half the current width. One needs clearance through the entire folded row at one time, including an odd center.

The third case distinguishes clearing arbitrarily many columns from clearing all columns at once. None of the three cases has been excluded in full. There is no verified global \(H\), and no escaping finite seed follows from these calculations.

### Reproduction

~~~powershell
python -B -m research.ramsey_clique
python -B -m research.ramsey_decimal
python -B -m research.ramsey_pin
python -B -m unittest tests.test_ramsey_decimal tests.test_rewrite_pumping tests.test_ordered_descent tests.test_termination tests.test_structural_separator tests.test_alternating_center
~~~

The symbolic checks use the existing local Z3 installation. The direct arithmetic checks and clique test use the standard library. The infinite repetitions and the cut bound rely on the proofs above.
