# An exact decimal repeat from a shorter center

16 December 2026 · [Binary relay](BINARY_RELAY.md) · [Two-phase center map](DECIMAL_CONSTRUCTION.md) · [Inverse audit](relay_regeneration.py)

Use the two 20-position repeat words from the construction. The letters A through I encode sums 10 through 18.

~~~text
B0 = 74F0HGIBF4639B51FH51
B1 = CF97DH31DHBE3I12073E
~~~

Write \(E_i(C)=B_i\,C\,B_i^{\rm rev}\). The two-addition map \(H_i\) increases the length of a center by 11, switches to phase \(1-i\) and permits stripping layers of \(E_{1-i}\). This note determines exactly when that stripping is possible, including the inward signal from the remaining center.

## A constructive identity

For any \(r\ge1\), take the first \(20r-6\) letters of \(B_0^\infty\), call them \(D\), and set \(C=D\,[14]\,D^{\rm rev}\). Then

\[
 |C|=40r-11,\qquad H_0(C)= E_1^r(\varnothing).
\]

For \(r=1\) this starts at the 29-position center

~~~text
7 4 15 0 17 16 18 11 15 4 6 3 9 11 14 11 9 3 6 4 15 11 18 16 17 0 15 4 7
~~~

and gives exactly \(B_1B_1^{\rm rev}\). This is the shortest possible input by length. For \(r>1\) the extra \(r-1\) layers were already there. The general identity follows from the \(r=1\) case and \(H_0 E_0=E_1 H_0\). Only **one** layer has been generated.

The phase matters. In phase 1 there is no input of length \(40r-11\) with \(H_1(C)=E_0^r(\varnothing)\). This follows from the carry test below. The construction is a single return to the empty center. To close the shortest possible cycle through it, the reduced map from phase 1 and empty center would have to return to that state after 40 pairs. Direct replay instead removes 9 layers and leaves 80 positions after those 40 pairs. This calculation says nothing about other starting states or longer periods.

## Criterion for any number of layers

For a symmetric center \(C\) start the low carry at \(i\), the phase bit. Let \(f_j\) be the outgoing carry at position \(j\), and \(b_j\) the outgoing carry reflected from the opposite position. Define

\[
 z_j=C_j+b_j-10f_j,\qquad u_j=C_j+f_j-10b_j.
\]

The value of \(z_j\) lies between \(-1\) and 10. To get \(u_j\) from it, exchange \(-1\) and 10 and fix every other value. This follows by distinguishing equal and unequal outgoing carries. Unequal carries require a sum of 9. The two periodic reference codes, computed with the actual carries of the two exteriors, are

~~~text
Z0 = 7 4 6 0 8 7 9 2 6 4 6 3 10 2 5 1 6 8 5 1
Z1 = 3 6 -1 7 4 8 3 1 4 8 2 5 3 9 1 2 0 7 3 5
~~~

Put \(n=|C|\), \(L=20r-5\). For \(n+11\ge40r\) the growth middle \(Q\) in the earlier note is

\[
 Q_0=\alpha_i+z_0,\quad Q_j=u_{j-1}+z_j\quad(0<j<n),\quad Q_n=u_{n-1}+\alpha_i,\quad
 (\alpha_0,\alpha_1)=(1,5).
\]

Here the boundary value includes the carry entering the first column from the exterior. Let \(s_0=6,s_1=8\).

**Theorem.** \(H_i(C)\) has at least \(r\) complete layers of type \(1-i\) exactly when all three conditions hold.

1. \(n+11\ge40r\).
2. The first \(L\) values of \(z\) equal the first \(L\) values of \(Z_i^\infty\).
3. In \(Q_L,\ldots,Q_n,s_i\), the first value other than 9 is below 9.

Condition 3 is one bit. It specifies the carry returning into the prescribed part of the stay. The low sentinel guarantees termination. Thus an arbitrarily long interior has just one remaining obligation after the code prefix has been fixed.

### Proof

The first four letters of the desired output are supplied by the fixed pad of \(H_i\). The next \(20r-4\) are the low-high sums from a stay on \([s_i]Q[s_i]\). Invert that stay from the outside. Given the low incoming bit \(a\), high outgoing bit \(b\) and target sum \(t\), the next high incoming bit is \(e=(t-a)\bmod2\). With low outgoing bit \(f\), the parent sum is

\[
 p=(t+10(f+b)-a-e)/2 .
\]

The next state is \((f,e)\). Unless \(t=9\), \(f=b\). A mixed alternative at 9 requires \(p=9\), \(f=a\) and \(e=b\). Recover the growth code concurrently from each recovered \(Q_j\) by subtracting the preceding \(u\), starting at \(\alpha_i\).

The initial 16 output constraints start with \((a,b)=(1,0)\) and first recover \(s_i\). The next 15 recover the first 15 code entries above. The resulting state \((a,b,u)\) is \((0,0,5)\) in phase 0 and \((1,0,1)\) in phase 1. Each further group of 20 output constraints returns to that same state and recovers the last five then the first fifteen entries of the respective code. These identities are checked by the integer recurrence in *inverse_segment*.

There is just one target 9 per full group. In phase 0 the mixed lift forces successive growth-code entries \(3,10,17\), outside the permitted range. In phase 1 it forces \(6,-1,-8\), also impossible. The initial partial group omits the phase-0 ambiguity and retains the phase-1 one. This establishes uniqueness for every \(r\), leaving the terminal bit \(b=0\). The next non-9 test supplies exactly that bit. Conversely these same decoded letters and boundary bits give the required output by forward column addition. Reflection supplies the other side.

At the shortest input length \(n=2L-1\), the middle sum \(Q_{L-1}\) is reflected to \(Q_L\). The decoded value is 7 in phase 0 and 10 in phase 1. Thus only phase 0 passes. At the meeting position of the constructed phase-0 word, sum 14 has the same code value 5 as the reference sum 5. The adjacent sum 11 resets the carry, so the earlier code agrees as well.

### Proof boundary

The construction and criterion are mathematical deductions supported by direct arithmetic checks. They have not been formalized in Lean. The unresolved step is to establish recurring production of the code prefix and the required bit on actual images of \(H_i\). The [cycle theorem](DECIMAL_CONSTRUCTION.md) would then apply if the reduced centers return with phase, or if the stated bound on their excess length holds.

Run from the root with Python.

~~~powershell
python -B -m research.relay_regeneration
python -B -m unittest discover -s tests -p test_binary_relay.py -v
~~~
