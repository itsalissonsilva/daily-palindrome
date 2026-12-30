# Regeneration on actual decimal images

16 December 2026 · [Center equations](DECIMAL_CONSTRUCTION.md) · [One-pair criterion](REPEAT_REGENERATION.md) · [Arithmetic](regeneration_ancestry.py) · [Lean](../formal/Continuum/Regeneration.lean)

**Open.** We can characterize an infinite return with growth-code prefix \(7,4,6\) by a particularly simple carry law. The law has not been realized for all time by a finite center. It is a sufficient construction for decimal existence, with no necessity claim for other decimal constructions.

## 1. One complete block costs just one layer

Use the two 20-column exteriors, zero-based indices from the low end and the phase-0 cut. Let

\[
 P=H_0(C),\quad U=H_1(P),\quad V=H_0(U),\quad W=H_1(V)=F_0(C).
\]

A physical block consists of eight additions. If \(W=E_0(Y)\), strip **exactly one** layer and write \(T(C)=Y\). Then \(|Y|=|C|+4\). Keep any extra layers. The actual decimal row with stem and one layer around \(C\) goes to the same stem and one layer around \(Y\). Thus infinite iteration of this partial map suffices, even when its centers grow.

For each input \(X\) use its phase to form the growth code \(z(X)\) and growth middle \(Q(X)\) from the one-pair criterion. Write \(b_j(X)\) for the reflected carry leaving column \(j\) of \(Q(X)\) in the stay. It is 1 precisely when the first non-9 from there inward is high, using the low sentinel after \(Q\). The output at position \(5+j\) is

\[
 2Q_j+a+b_{j+1}-10(f+b_j),
\]

where \(a,f\) are the low incoming and outgoing carries. In particular \(Q_j=\operatorname{flip}(z_{j-1})+z_j\) at interior positions. The partner flip exchanges \(-1,10\). A sum other than 9 has code equal to itself below 9 and itself minus 9 above 9. For a 9, the code is 9 or 10 with low incoming bit 0 and \(-1\) or 0 with low incoming bit 1.

**Block test, valid for every legal center including the empty one.**

\[
 \boxed{T(C)\text{ exists}\quad\Longleftrightarrow\quad U_9=4\ \text{and}\ b_{10}(U)=1.}
\]

In particular the two code entries \(z(C)_{0:2}=(7,4)\) suffice for one block.

**Proof.** \(P\) starts with \(12,15,9,7\), then \(P_4=13+b_0(C)\). The first four entries of \(Q(P)\) are \(8,9,5,17\), followed by 11 or 12. Thus \(U\) starts with the first nine letters of \(B_0\) and \(U_9=3+2b_0(C)+b_5(P)\). In particular \(3\le U_9\le6\).

Now \(Q(U)_{0:9}=(8,11,10,6,8,15,16,11,8)\). Hence \(V\) starts with the first 13 letters of \(B_1\), and \(V_{13}=17+b_9(U)\). The one-pair test on \(V\) needs code entries 9 and 1 at 13 and 14, followed by a low carry. The 9 requires \(b_9(U)=1\). At \(Q_9(U)=6+U_9\) the low incoming bit is 0. A mixed 9 would produce \(V_{14}=9\) with previous letter 18, which cannot encode 1. Otherwise \(V_{14}=2Q_9(U)-20+b_{10}(U)\) lies between 0 and 5. It must equal 1, giving precisely the stated test.

Conversely \(U_9=4\) requires \(P_4=13\) and \(b_5(P)=1\). Since \(P_4\) is high, \(z_5(P)\le9\), so \(9\le Q_5(P)=4+z_5(P)\le13\) and \(0\le U_{10}\le8\). With \(b_{10}(U)=1\), we have \(9\le Q_{10}(U)=4+U_{10}\le12\), giving \(0\le V_{15}\le6\). Thus \(Q_{15}(V)=1+V_{15}\le7\), the required low carry. This proves sufficiency. For the prefix \(7,4\), \(Q(C)\) starts with \(8,11\), so \(P_4,P_5=13,17\) and \(P_6=2\) or 3. Hence \(Q_5(P)=12,\ Q_6(P)\ge10,\ U_9=4,\ U_{10}=6\), as required.

## 2. A binary law for an infinite fixed prefix

Consider centers of length at least four with \(z(C)_{0:3}=(7,4,6)\). Define

\[
 t=z_3(C),\qquad (d,e,h,l)=(b_4(C), b_9(P), b_{14}(U), b_{19}(V)).
\]

**Theorem.** If this three-entry prefix persists forever under \(T\), then at every block \(t\in\{0,1\}\) and

\[
 \boxed{(d,e,h,l)=(0,1,t,t_{\rm next}).}
\]

Conversely, starting with this prefix and a binary fourth entry, the three equalities \(d=0,\ e=1,\ h=t\) guarantee one return to the prefix, with fourth entry \(l\). In fact the first four **sums** of \(T(C)\) are then \(7,4,15,l\). Thus it would suffice to realize these three equalities indefinitely. There is no assumption that the fourth entry stays constant.

### Why the fourth entry must be binary

The prefix fixes \(P_5,P_6,P_7=17,3,1+b_3(C)\) and \(U_9,U_{10},U_{11}=4,6,3\). Therefore \(Q_{11}(U)=9\). A low \(b_{11}(U)\) gives \(V_{15}=1\), hence \(W_{20}=5\) or 6, losing the prefix. (The carry entering the stripped center is zero since \(B_0\) ends in 1.) We must have \(b_{11}(U)=1\).

If \(b_3(C)=1\), then \(Q_7(P)=5,\ U_{12}=11\) or 12, and \(Q_{12}(U)\le6\), a contradiction. So \(Q_3(C)=6+t\le9\). Also \(Q_7(P)=4\), giving \(U_{12}=9+b_8(P)\). To keep \(b_{11}(U)=1\) requires \(b_8(P)=0\) and \(z_{12}(U)=10\). Now \(Q_{12}(U)=13,\ V_{15},V_{16}=2,0\), and \(V_{17}=7+b_{13}(U)\). To produce code 6 at \(W_{22}\) we need \(b_{13}(U)=0\) and \(b_{18}(V)=1\), since \(W_{22}=14+2b_{13}(U)+b_{18}(V)\).

* At \(t=3\), the mixed 9 gives \(P_8=9\) after a low 1, so \(Q_8(P)\ge10\), impossible.
* At \(t=-1\), \(P_8=11\) or 12, so \(Q_8(P)=3\) or 4 and \(U_{13}\le9\). To give \(z_{12}(U)=10\), \(U_{13}\) must itself be a 9 transmitting a high carry. Thus \(z_{13}(U)=10,\ Q_{13}(U)=9,\ V_{18}=9\). With previous sum 7, this gives \(Q_{18}(V)=16\) or 17, so \(W_{23}\) is 12 through 15. The next fourth code is at least 3, already excluded.
* At \(t=2\), \(P_8=17+d\) forces \(d=e=0\) since \(b_8(P)=0\). Then \(U_{13}=18\), and \(7\le Q_9(P)\le9\) gives \(14\le U_{14}\le18\). Thus \(h=1,\ Q_{13}(U)=8,\ V_{18}=18\). Again \(Q_{18}(V)=16\) forces a next code at least 3.

### The exact one-block calculation

For \(t=0,1\), ordinary column arithmetic gives

\[
\begin{array}{c|c|c}
 & Q\text{ at the moving position} & \text{output sum}\\ \hline
 C &6+t &P_8=13+2t+d\\
 P &5+2t+d &U_{13}=10+4t+2d+e\\
 U &4t+2d+e &V_{18}=1+8t+4d+2e+h
\end{array}
\]

In particular \(V_{15:18}=(2,0,7)\), giving \(W_{20:22}=(7,4)\). Put \(r=8t+4d+2e+h\), \(A=2(r\bmod9)+l\). At the last pair use \(Q_{18}(V)=7+z_{18}(V)\). The preceding sum is 7, so \(z_{18}=1+(r\bmod9)\) except that \(r=8\) can also give 10. Neither outcome at 8 works. The output needs \(b_{18}(V)=1\) for \(W_{22}=15\), then \(W_{23}\in\{0,1,9,10\}\), with 9 requiring a high carry from \(W_{24}\) inward in the **next growth**.

Consequently the next prefix with binary fourth entry is obtained exactly for

* \(A=4,5,14\), giving \(W_{23}=0,1,10\), respectively, or
* \(A=3,13\), giving \(W_{23}=9\) with that additional high carry.

This is just inversion of one stay column. The local equivalence is checked by Lean as *signal_gate*.

### One more inward column removes the exceptional cases

**First, \(d=1\) cannot survive.** At \(t=0\), \(Q_4(C)\) must be 9 or 10, so \(P_9\) is 9, 0 or 1 after a high 14. This forces \(Q_9(P)\le6\), hence \(e=0\), which misses the test. At \(t=1,d=1\) only \(A=13\) can work, requiring \(e=h=l=1\). Now \(9\le Q_4(C)\le11\), so \(z_9(P)\le3\) and \(Q_9(P)\le10\). With \(e=1\), \(U_{14}\) is 9, 0 or 1 following 17. Therefore \(Q_{14}(U)\le9\). To have \(h=1\) this must be a mixed 9, giving \(V_{19}=9\) following 16. Then \(Q_{19}(V)\le7\), contradicting \(l=1\).

**At \(t=0,d=0\), the only alternative to \(e=1,h=0\) is \(e=0,h=l=1\).** It needs \(A=3\) and a high carry through \(W_{23}=9\). But \(U_{13}=10\), so \(Q_{14}(U)\le10\) and \(h=1\) gives \(V_{19}\) equal to 9, 0 or 1. Since \(V_{18}=2\) and \(l=1\), only 9 is possible. Hence \(Q_{19}(V)=11\) or 12 and \(W_{24}\le5\), killing the high carry.

**At \(t=1,d=0\), the only alternative to \(e=h=1\) is \(e=1,h=0,l=1\).** Again \(A=3\). Here \(V_{18}=11,\ Q_{18}(V)=9,\ Q_{19}(V)\le12\). The required high carry forces \(W_{24}=9\) too, since a value of \(Q_{19}(V)\) above 9 gives \(W_{24}\le5\). Both 9s transmit high from each side. The next center has \(t'=0,\ z'_4=0\), so \(Q'_4=0,\ P'_9\le1\) and \(e'=0\). We just proved this impossible on a continuing branch. This is where looking two blocks ahead matters.

The remaining possibility \(d=0,e=1,h=t\) gives \(A=4+l\), proving both directions.

## 3. What breaks on the known center

Start at the [29-position center](REPEAT_REGENERATION.md). These are exact block computations. The carry column is \(b_{10}(U)\), a different cut from the four signals.

| Block | First four input codes | Signals \(d,e,h,l\) | \(U_9\) | Carry | Layer restored |
|---|---|---|---:|---:|---|
| 1–6 | 7,4,6,0 | 0,1,0,0 | 4 | 1 | yes |
| 7 | 7,4,6,0 | 0,1,1,1 | 4 | 1 | yes |
| 8 | 7,4,6,3 | outside binary branch | 4 | 1 | yes |
| 9 | 6,2,3,3 | outside prefix | 4 | 0 | no |

This is a counterexample to self-induction of the visible signals alone, even with six consecutive identical observations. It does not show that the decimal orbit terminates or that all centers fail. The missing step is a property of the **interior** that keeps the three required equalities true, including after the cut moves. The last bit can change freely in the local formula, but is determined by the actual center.

### Repair can imitate renewal

Let \(D\) be \(B_0\) with its first three sums replaced by \(12,3,2\). For every middle \(X\), replacing \(B_0\) by \(D\) on both sides gives a different first image but exactly the same second image. Indeed the initial four growth-middle sums change from \(8,11,10,6\) to \(4,6,5,2\). Both segments end with a low reset, and both start low. Thus \(P_{5:9}\) changes from \(17,3,1,13\) to \(8,12,10,4\) between unchanged non-9 neighbors. The growth codes of these two segments agree. No adjacent 9 transmits a changed carry. Reflection gives the same conclusion at the other end, so \(U\) agrees exactly. This explains genuine delayed restoration without a net source of new layers.

## 4. An empty reduced center cannot recur

Here strip whole layers after each **pair**, as in the earlier construction. The empty center has a one-pair predecessor but no two-pair predecessor, in either phase. In particular a periodic reduced orbit cannot pass through it.

By commutation we can restore all stripped layers before testing the claim. The one-pair criterion excludes a final \(H_1\) at this length. Thus a two-pair predecessor would give \(Y=H_1(X)\) with \(H_0(Y)=E_1^r(\varnothing)\), \(r\ge1\). We have \(|Y|=40r-11,\ |X|=40r-22\). Read from the center of \(Y\) out toward its low side, calling the sums \(y_0,y_1,\ldots\). Its required codes are \(5,2,10,3,6\). Central parity forces \(y_0=14\). Code 10 forces a 9 with low outgoing bit 0 and reflected outgoing bit 1. Since neither neighbor is a 9, the inner neighbor is high and outer neighbor low. Thus

\[
 (y_0,y_1,y_2,y_3)=(14,11,9,3),\qquad y_4\in\{6,15\}.
\]

But the first four force \(y_4=18\) in any such image. To see this, index the low half of even \(X\) from its inner end by \(j=1,2,\ldots\). Let \(v_j=z_j\) in this indexing, \(u_j=\operatorname{flip}(v_j)\). The growth middle has central sum \(q_0=2u_1\) and \(q_j=v_j+u_{j+1}\). Use \(f_j,b_j\) for the low and reflected outgoing stay bits here, with central bit \(g=f_0=b_0\). Incoming bits are \(f_{j+1},b_{j-1}\) away from the center.

* The central 14 gives \(f_1=1,\ q_0=6+10g\). The 11 requires \(b_1=1,\ q_1=15,\ f_2=1-g\). If \(g=0\) then \(u_1=3\) and \(u_2=12\), impossible. Thus \(u_1=8,\ u_2=7,\ f_2=0\).
* The 9 requires \(q_2=4\) or 9. Since \(q_2=7+u_3\ge6\), we get \(q_2=9,\ b_2=1,\ f_3=0,\ u_3=2\).
* The 3 gives \(q_3=1,\ b_3=f_4=0,\ u_4=-1\). Then \(v_4=10\) and \(q_4\ge9\). The low outgoing bit 0 forces \(q_4=9,\ f_5=0\). Both incoming bits are zero, giving \(y_4=18\).

Lean verifies this local implication as *fifth_forced*. The reduction from words and the surrounding arguments here are hand proofs. Neither Lean lemma asserts infinite persistence.

## Reproduction

~~~powershell
python -B -m research.regeneration_ancestry
python -B -m unittest discover -s tests -p test_regeneration_ancestry.py
python -B -m unittest discover -s tests -p test_binary_relay.py
python -B -m unittest discover -s tests -p test_alternating_center.py
Set-Location formal
lake env lean Continuum/Regeneration.lean
~~~
