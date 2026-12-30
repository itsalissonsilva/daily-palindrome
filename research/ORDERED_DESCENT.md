# Ordered descent and the boundary of a decimal rewrite

17 December 2026 · [Plan](LYCHREL_PLAN.md) · [Previous results](UNIVERSAL_TERMINATION.md) · [Implementation](ordered_descent.py) · [Checks](../tests/test_ordered_descent.py)

**Universal termination remains open.** I found an obstruction to descent at width changes, a concrete failure of ordinary contextual rewriting on the orbit of 196, and a different rule for exactly when a decimal computation can be placed inside another. For that last rule a terminal carry of 1 is necessary for a cyclic return, and one intervening stay places a parity constraint on the run of 9s that can transmit it. The proofs below are working mathematical arguments with executable controls. They have not been checked in Lean.

For \(T(n)=n+\operatorname{rev}(n)\), write \(p_i=d_i+d_{w-1-i}\) from the units end, at the full width \(w\). The nonempty row \(P\) is symmetric, has values between 0 and 18, a positive edge and an even center if its length is odd. Conversely every such row is realizable. Let \(\Phi(P)\) be the next row. A growth G increases width by one and a stay S preserves it. By the [palindrome criterion](../formal/Continuum/Criterion.lean), a step hits a palindrome exactly when all sums are below 10 or all belong to \(\{0,11\}\). In the latter case the output is itself carry-free. Restarting at any later integer makes universal termination equivalent to infinitely many carry-free additions on every positive orbit.

## 1. No additive adjacent-column descent, even at selected checkpoints

A checkpoint is the input to a G. Call it marked when the next addition is S, so a run of consecutive growths contributes only its last checkpoint. Both types recur within bounded time. A stay at least doubles the positive outer sum. Growth sends \(a\ge10\) to \(a-9\) and sends 9 to 10. Hence there are at most four consecutive stays or three consecutive growths.

**Theorem.** Choose any one of these comparison times.

* Every input.
* Every checkpoint.
* Every marked checkpoint.

There is no bounded-below real rank of the form
\[
 V(n)=B(n)+\sum_{i=0}^{w-2} v(p_i,p_{i+1})
\]
with \(B\) of finite range that strictly decreases from one comparison time to the next whenever the intervening additions avoid a palindrome. The conclusion still holds if comparison starts only at a nonpalindrome. With an arbitrary bounded correction, nonincrease on such blocks rules out a uniform positive decrease. This includes any fixed table of ordered neighboring sums, together with single-column costs, width and bounded discrete edge or phase labels. A single-column term can be split equally across its neighboring edges and the two missing halves absorbed into \(B\).

### Reducing the order dependence exactly

Since the *full* row is symmetric, every edge is paired with its reverse, with equal letters at a self-paired edge. Thus the edge sum is unchanged under
\[
 D(a,b)=\tfrac12(v(a,b)+v(b,a)).
\]
This preserves adjacency. It does not identify different orders of the same multiset of letters. A rank applied to an oriented half alone need not have this symmetry.

Put \(h=\min_{a,b}D(a,b)\). Every alternating two-letter word can occur with arbitrary length between fixed exterior guards. Consequently \(h\ge0\) by the lower bound on the rank. To derive the required inequalities, use the following two physical comparisons. In each case append four 2s, \(k\) copies of a test word, and four more 2s to the exterior shown. Reflect this half to obtain the full even-width input.

| Exterior | Successive outer sums up to the next checkpoint | Block |
| :- | :- | :- |
| \(17,16\) | \(17,8,17\) | GS |
| \(13,0,0,8,8,0,0\) | \(13,4,8,16\) | GSS |

For the first exterior the second sum after G is 15. This supplies a carry at S. For the second, the initial growth gives the prefix \(4,4,0,8,16,8\). The first stay gives \(8,8,0,17,12,17\). The two zero separators and the sums 4 and 8 fix the leading carries. Both stays have a carry and neither growth begins with outer sum 11. Each endpoint is itself a marked checkpoint, since growth from 17 or 16 gives 8 or 7. These are consecutive checkpoints even under the marked convention. The comparisons also follow by composing any one-step nonincrease along those blocks.

Divide each inequality by \(2k\) and pass to the limit. For these words the interior has the claimed period up to a bounded number of edge effects. A constant run of 9s transmits its two incoming bits unchanged and is treated explicitly below. No assumption of independent carries is needed.

### The minimum is attained on an entire cycle

For a non-9 letter let \(u(a)=a-9[a\ge10]\) and \(f(a)=2u(a)\). In a constant interior either type of step gives \(f(a)\). Consider first a pair \(a,b\) achieving the edge minimum. In a repeated alternating input, growth gives the constant sum \(u(a)+u(b)\) in the interior. For a 9 between two copies of its neighbor use code 9 if that neighbor is low and 0 if it is high. A constant input of 9s has low 2s at both ends, giving 18 in the interior on growth. The formulas follow by adding the two decimal digits on the join, with each carry into the opposite letter determined by its neighbor.

The following stay still gives a constant interior. If its input is 9 throughout, the two constant carry streams give a sum of 0, 9 or 18. Therefore the GS comparison gives \(D(c,c)\le h\) for some \(c\), implying equality.

For a constant non-9 letter, GS and GSS give
\[
 D(f^2(a),f^2(a))\le D(a,a),\qquad
 D(f^3(a),f^3(a))\le D(a,a).
\]
A minimum at 9 gives a minimum at 18 using the low guards. All other constant letters lead to 0, 18 or one of the two cycles
\[
 (2,4,8,16,14,10),\qquad (6,12).
\]
Once the minimum reaches either cycle it covers that whole cycle, since advancing by two and three generates all phases.

It remains to treat a minimum at 0 or 18. On the first cycle, repeat \(0,a,0\). Growth gives a cyclic shift of \(0,u(a),u(a)\) and a stay gives \(0,f(a),f(a)\). The edge comparison is
\[
 2D(0,a)+D(0,0)\ \ge\ 2D(0,f(a))+D(f(a),f(a)).
\]
Sum round the six-cycle. The mixed edges cancel. If \(D(0,0)=h\), all six diagonal costs are \(h\). For a minimum at 18, complement every letter of the three-letter test to 18. The growth result is the complement of the previous result and the stay has both carries high. The same cancellation applies. This proves the assertion without solving for any of the 190 symmetric edge weights.

### Contradiction from a finite family

Select the complementary pair \(2,16\) in the first cycle or \(6,12\) in the second, using a cycle of minimum cost. Use the marked exterior \(17,16\), followed by a long constant block of each chosen value, and reflect. Initially the excess of the edge sum above \(h(w-1)\) is bounded independently of both block lengths. At every step a constant block loses at most one controlled site at either end. The surviving interiors follow \(f\), remain complementary and one always contains a sum in \(\{10,12,14,16\}\). Both routes to a hit are excluded for an arbitrarily prescribed number of steps by taking the blocks long enough.

The width gains at least one in every five additions. If \(h>0\), the lower bound \(h(w-1)+\inf B\) eventually exceeds the initial cost. If \(h=0\), all edge costs are nonnegative. A bounded initial cost and nonincrease allow only a bounded number of positive-cost edges, since the table is finite. There are then only finitely many possible edge sums along all these stretches. The finite range of \(B\) allows only a bounded number of strict decreases, contradicting the arbitrarily many comparison times. A bounded correction alone also prevents a uniform positive drop over those stretches.

This argument concerns a proposed universal rank. A rank restricted to a smaller set of states with a proved entry theorem, or a nonlinear function of ordered intervals, needs a separate test.

## 2. A genuine obstruction to an ordinary string rewrite order

In rewriting theory a reduction order can prove termination when comparison is preserved by placing expressions in larger contexts. For background on reduction orders and interpretations that propagate information, see [Termination of 3-Polygraphs](https://doi.org/10.1017/9781009498968.015). I tested the context assumption directly on the decimal process.

Write \(C_B(P)=B P B^{\rm rev}\) for adding a fixed nonempty outside word. Index the orbit of 196 from zero. The [integer replay](ordered_descent.py) gives
\[
 P_1=(15,16,15),\qquad P_{475}=C_B(P_1),\qquad |B|=102.
\]
Both inputs are pre-growth checkpoints. All inputs from 1 through 475 have carries and are nonpalindromic. There are 204 growths in the 474 transitions. The word \(B\) is specified exactly as the first 102 sums of \(T^{475}(196)\).

Any well-founded strict order on these words which decreases along that segment and preserves strict comparison under \(C_B\) would give
\[
 P_1\succ C_B(P_1)\succ C_B^2(P_1)\succ\cdots .
\]
Hence even this single symmetric context obstructs such an order. Equivalently the system obtained by freely closing the safe rewrites under symmetric contexts really does admit an infinite derivation. The original arithmetic need not follow it.

The failure is visible on the very first step. The expected inner word is \((6,13,13,6)\). The actual middle four sums at step 476 are \((12,13,13,12)\). The next flag also changes from S to G. The second interval of 474 steps has only 184 growths, reaching width 391 at step 949. Literal repetition would require 411. Thus a commuting square for this insertion fails. Identifying the two routes by a homotopy would discard the arithmetic obstruction.

## 3. When insertion really commutes

Take a legal full inner word \(P\), a nonempty exterior \(B=(b_0,\ldots,b_{m-1})\) with \(b_0>0\), and \(x=b_{m-1}\). A decimal scan with input bit \(e\) emits \((b_i+e)\bmod10\) and replaces \(e\) by \(\lfloor(b_i+e)/10\rfloor\). Denote by \(g\) the growth of \(P\). Scan \(B\) from the outside with bit 0, giving low digits \(L\) and terminal bit \(c\). Scan \(B^{\rm rev}\) with initial bit \(g\), giving high digits \(H\) and terminal bit \(d\).

**Exact one-step rule.** The whole word has the same growth and the same inner result as the isolated computation,
\[
 \Phi(C_B(P))=C_{B'}(\Phi(P)),\qquad |B'|=m,
\]
if and only if \(d=g\) and the following condition holds.

| Step | Allowed boundary |
| :- | :- |
| S | \(c=0\) |
| G | \(x=0,c=0\), or \(x=9,c=1\) with \(p_0\ge10\) |

The new exterior is the entrywise sum \(B'=L+J\). On S take \(J=H^{\rm rev}\). On G take \(J=(1)\) followed by the reversal of \(H\) with its first digit removed.

**Proof.** The low digits inside the insertion are the isolated addition with an extra incoming \(c\). On S compare the first and last of those digits. With \(c=1\), an outer sum \(a<9\) raises the first digit by one and cannot decrease the other, since its value before the increment is at most 9 and its new incoming carry is still just a bit. If \(a=9\), a stay means the carry into the highest position was zero. The first digit decreases by nine and the other cannot compensate. In width one the doubled output digit also changes. Thus equality requires \(c=0\). With this condition the entire inner scan agrees.

On G the outer sum \(a\) is at least 9. The overflow from the inner digits remains one after adding the bit. The low digit \((a+c)\bmod10\) must now pair with \((x+1)\bmod10\) to give \(1+(a\bmod10)\). With \(c=0\) this requires \(x=0\) or 10, and 10 would emit a carry. With \(c=1\), \(a=9\) cannot give the required sum 10. For \(a\ge10\) equality requires \(x=9\). In this case only the first inner digit is increased, since \(a\bmod10\le8\). The displaced high digit falls from 1 to 0, exactly compensating. In every accepted case the terminal high carry has to equal \(g\) for the widths to match. Pairing the remaining digits gives the stated \(J\).

### Checking all numbers of copies with two copies

Start with the one-step test above. The same update holds simultaneously for \(B^k P (B^{\rm rev})^k\) for every \(k\ge0\) if and only if it holds for one and two copies, with each \(B\) replaced by \(B'\). The only extra condition is \(b_0\ge10\) when \(c=1\). Indeed a further wrap sees the same growth and has inner outer sum \(b_0\). The one-step rule then applies by induction.

Consequently a finite certificate would consist of a safe period of length \(l>0\) on \(P\), compatible exteriors \(B_t\) of fixed length for that period with the two-copy check, and
\[
 B_l=B_0,\qquad \Phi^l(P)=C_{B_0}(P).
\]
Every wrap is safe when the inner step is safe, since the witnesses against the two hit conditions persist as letters of the input. The next period therefore works for any number of existing copies and adds one more. This is a sufficient criterion for decimal existence. The function `certify` implements it. No passing seed has been found. It concerns a copy at the *outside* of the full row. The [mixed-seam construction](EXCEPTIONAL_DYNAMICS.md) inserts a block at an interior cut and is not subject to this criterion.

## 4. What a returning exterior must transmit

Write \(j(B)=\max\{i:b_i>0\}\). In a compatible step with \(c=0\), a stay cannot decrease \(j\), and growth increases it by exactly one. At a stay, a last nonzero value leaves a nonzero digit or sends a carry into the next zero. If it is at the end, \(c=0\) prevents the latter case. At growth \(x=0\), so the last nonzero value has a zero on its right. The next position receives that value modulo ten plus the outgoing carry, giving a positive sum. All following positions remain zero. This is the motion of extremes used in the [support estimate](UNIVERSAL_TERMINATION.md).

There is also an arithmetic check. With \(V(B)=\sum b_i10^i\),
\[
 V(B')=V(B)+V(J)-10^m c.
\]
A closed period containing growth needs at least one \(c=1\), since \(J\) is nonnegative and starts with 1 on G. The position \(j\) gives more. Every sequence of \(m\) growths along a matching exterior must include such a transfer, since \(0\le j\le m-1\). A certificate adding one exterior on each side has \(2m\) growths, so needs at least two transfers.

### Necessary conditions for a transfer at the end of GSG

Let \(B,Y,Z\) be the exteriors at the inputs of three compatible steps G, S, G. Suppose the final growth has \(c=1\), so \(Z\) ends in 9. On S the terminal forward bit and initial reverse bit are zero. Thus \(9=2Y_{m-1}+e\) where \(e\) is the carry entering that site from its left. In particular \(Y\) ends in 4 and \(e=1\). The last non-9 before the 4 must exist and be high to supply that carry. Write the ending as
\[
 Y=\cdots v\,9^r\,4,\qquad v\ge10,\qquad r\ge0.
\]
Here \(9^r\) means a repeated letter. On S, the run of 9s passes a forward 1 and a reverse 0. It outputs \(r\) nines. Write \(f\) for the forward bit entering \(v\). Its new value is \(2(v-10)+f\). To transmit a carry across the terminal 9s at the next G, that value must itself be at least 9. Thus \(v\ge15\), or \(v=14,f=1\) with a further carry supplied from the left.

I use the [growth codes](CARRY_ABSORPTION.md) of the original exterior \(B\). At site \(i\), write \(u_i=b_i+F_i-10R_i\), where \(F_i,R_i\) are the outgoing forward and reverse growth bits, including reverse input 1 at the inner end. Let \(\tau\) exchange \(-1,10\) and fix \(0,\ldots,9\). Then \(Y_i=u_{i-1}+\tau(u_i)\) with \(u_{-1}=0\). The initial G cut guarantees \(u_{m-1}=0\) in both allowed cases. Reading the final 4 backward gives \(u_{m-2}=4\). Each earlier 9 exchanges the required values 4 and 5. At the position \(i\) of \(v\) the code is therefore 4 for even \(r\) and 5 for odd \(r\).

If \(u_{i-1}=10\), the forward stay bit \(f\) entering \(v\) is zero. Indeed, on the run of codes 10 ending at \(i-1\), the first output is at most 8 since the preceding code is at most 9 and \(\tau(10)=-1\). The remaining outputs are 9s, so no carry enters \(v\).

For even \(r\), the largest possible \(v\) is 14 and equality requires \(u_{i-1}=10\), contradicting \(f=1\). Thus **\(r\) must be odd**. There are just two possibilities for the preceding sum.

* \(v=15\) forces \(u_{i-1}=10\) and \(f=0\). The exterior \(Z\) ends in \(10\,9^{r+1}\).
* \(v=14\) forces \(u_{i-1}=9\) and \(f=1\). The new value at that position is 9 too, so \(Z\) ends in at least \(r+2\) nines. A high sum further left must supply the incoming bit.

Both alternatives occur for arbitrarily long odd runs in a single GSG segment. Fix \(P=(17,16,16,17)\), an odd \(r\ge1\) and take
\[
 B=(17,16,e)\,(5,4)^{(r+1)/2}\,(0),\qquad e\in\{9,18\}.
\]
At \(e=9\) the two neighboring sums are 16 and 5, so its growth code is 10 and its reversed code is \(-1\). The initial growth gives \(Y=(8,15,6,15)\,9^r\,4\), then S gives \(Z=(17,10,14,10)\,9^{r+1}\). At \(e=18\) the corresponding rows are \(Y=(8,15,16,14)\,9^r\,4\) and \(Z=(17,11,14)\,9^{r+2}\). In both cases the isolated inner row evolves first to \((8,15,14,15,8)\) and then to \((17,11,10,11,17)\). The terminal bit on the third addition is 1 and the context test passes. This calculation does not establish regeneration of the starting exterior.

### A short ending dies two growths later

If \(Z\) has exactly two terminal 9s, the only possible ending is \(10,9,9\). With the transfer, the two nines have both directional bits high, and their growth codes are zero. The preceding 10 has code 1. Thus the next exterior ends in \(1,0\). After S the ending is \(a,0\) with \(a=2\) or 3. After the next G the final value is \(a\), then S gives a final value between 4 and 7. No further G is compatible. Therefore a cyclic alternation of matching exteriors requires **at least three terminal 9s at every transfer**. Longer runs are open.

More generally let \(H\) be the number of terminal nines at a transfer. A preceding high sum must supply the bit. The \(H\) nines have zero growth code, and the preceding high sum has code in \(1,\ldots,9\). The rightmost occupied site therefore retreats by exactly \(H-1\). Until the next transfer each ordinary growth advances it by one, and each stay advances it by zero or one. If \(d\) counts the growths from one transfer inclusive to the next exclusive and \(s\) counts the advancing stays there, then
\[
 d+s=H.
\]
For alternating steps, \(\lceil H/2\rceil\le d\le H\). This is a timing condition at a fixed exterior. It does not apply to the moving insertion cut of the earlier center search.

### Two controls against stronger claims

An initial argument wrongly excluded transfers at GSG by treating an intermediate value 9 as if the carry stopped there. The inner seed \(9978\) and wrapped seed \(9995409978000078\) give
\[
 (17,16,9,5,4,0)\xrightarrow{G}
 (8,15,6,15,9,4)\xrightarrow{S}
 (17,10,14,10,9,9).
\]
The next G transmits 1. The immediate inner computation is preserved. This is the short ending in the preceding proof.

For two stays, the inner seed \(90080004\) and wrapped seed \(90062090080004000004\) give another example.

| Step | Exterior before the step | \(c\) |
| :- | :- | -: |
| G | \(13,0,0,6,2,0\) | 0 |
| S | \(4,4,0,6,8,2\) | 0 |
| S | \(8,8,0,12,16,4\) | 0 |
| G | \(16,16,1,5,13,9\) | 1 |
| S | \(7,14,8,6,9,4\) | 0 |

The first five steps are safe and satisfy the two-copy test. The next exterior ends in 8, which fails the growth condition. This example permits a single terminal 9 after two stays.

## 5. What the proof still needs

One route to termination would require every infinite safe path to contain a pair of rows related by a compatible insertion with a returning exterior. The step-475 example shows why an ordinary repeated factor does not establish this. Even that stronger recurrence would still require excluding the compatible returns. In particular the transfer conditions leave longer runs and other growth schedules unresolved. A proof in the other direction can use a single complete finite certificate from section 3. Neither conclusion has been established.

Run the controls from the repository root.

~~~powershell
python -B -m research.ordered_descent
python -B -m unittest tests.test_ordered_descent -v
~~~

The controls compare adjacent counts after adding one spatial repeat, using ordinary decimal arithmetic. They check the two carry scans against direct updates, include the borderline 14 after runs of up to 25 nines, and replay the two-stay example with zero, one, two and five copies. The proofs supply the unbounded quantifiers. No enumeration of candidate seeds or solver timeout is used as a proof.
