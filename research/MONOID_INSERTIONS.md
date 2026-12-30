# Finite monoids and insertions of several carry events

[Exact verifier](monoid_insertions.py) · [The single loop at time 14](SIGNATURE_ALGEBRA.md) · [Modular signatures](SIGNATURE_COLLISIONS.md)

At time 13 of the orbit of 196 I can insert **any nonempty concatenation of the three blocks \(2,12,112\)** at the same cut, where each digit denotes an ordinary sum. Every resulting input first becomes free six additions later. This lets me test products of different transitions in a finite automaton even when each transition by itself has a long transient part. I also obtain a common invariant subspace for the three products in a linear representation.

## Which predicates the argument tests

Write \(p(n)\) for the symmetric row of opposite digit sums, \(F\) for reverse and add on rows, \(\tau\) for the first index of a row with all sums below 10 and \(S_h=\{\tau\ge h\}\). The orbit starts at \(p(196)\). Suppose
\[
 J_0(p(196)),\qquad
 J_t(p)\implies p\in S_1\ \text{and}\ J_{t+1}(Fp).
\]
Induction forces acceptance of the orbit and rejection of every eventually free row. At time \(t\) I allow the automaton to specify \(J_t\) only on \(S_h\), so a contradiction at delay \(d\) applies whenever \(h\le d\). The transition tables and final decisions can depend on \(t\).

I use the [full seven-field event word](SIGNATURE_ALGEBRA.md#the-hypotheses), including the end symbol. The letters
\[
 X_s=(0,0,0,0,0,s,0),\qquad 0\le s\le8
\]
are loops on a stay with both carry bits zero. Put \(A=X_2,\ B=X_1,\ C=X_0\). In the raw encoding I retain just the ordinary sums and the end symbol. This removes the distinction between the initial sum 2 and \(A\).

## A binary language with a six-step formula

The thirteenth integer is \(111589511\). Its folded pairs are \(2,2,6,14\), with central sum 16. Denote the word by \(U A V\), with \(U\) the first event. For any \(W\) over \(A,B\), all the words \(U W A A V\) are legal, since the whole substitution is at the same zero-carry cut. I obtain
\[
 \boxed{\quad \tau(U W A A V)=6
          \quad\Longleftrightarrow\quad
          W\text{ has no contiguous }BBB .\quad}                    \tag{1}
\]
In particular, for \(\Gamma=\{A,BA,BBA\}\) the words \(U\Gamma^+ A V\) all have \(\tau=6\). Indeed, a binary word ending in \(A\) with no \(BBB\) factors uniquely by cutting after each \(A\).

**Proof.** Replace \(W\) by its sequence of sums \(w_1,\ldots,w_r\) and let \(b_i=[w_i=1]\), with \(b_0=b_{r+1}=0\). Write \(d_i=b_{i-1}+b_i\) and \(e_i=10+2d_i-[i=1]\) for \(1\le i\le r+1\). In the following display \(kw\) means scalar multiplication of the sum sequence. The last column gives the central sum, with \(\varnothing\) for even width.
\[
\begin{array}{c|l|c}
 j&\text{folded pairs of }F^jp&\text{center}\\ \hline
 0&2,w,2,2,6,14&16\\
 1&4,2w,4,4,13,9&14\\
 2&8,4w,8,9,7,0&10\\
 3&16,8w,16,18,14,1&0\\
 4&7,(14+d_i)_{i=1}^{r+1},16,14,6,1&\varnothing\\
 5&15,(e_i)_{i=1}^{r+1},14,9,13,2&\varnothing\\
 6&6,e_1-3,(e_{i-1}+e_i-18)_{i=2}^{r+1},e_{r+1}-4,5,4,6&4
\end{array}
\]

The first three stays follow by carrying from each end of the folded row. The last 2 before the fixed suffix becomes 9 at layer two because its neighbor is 13 at layer one. On the growth from layer three, each adjacent pair of entries \(s,t\) in \(16,8w,16\) contributes
\[
 (s\bmod 10)+[t\ge10]+(t\bmod 10)+[s\ge10].
\]
An entry 16 contributes 7 and an entry 8 contributes 8, giving \(14+d_i\). On the following stay both incoming bits are one in that region, except for the first low bit, which comes from the leading 7. This gives \(e_i\). In the next growth \(e_1\) can be 9, which passes the carry from 15 on the low side and a one on the high side. All other \(e_i\) are at least 10, so the internal outputs are \(e_{i-1}+e_i-18\). These arguments also give the displayed boundary entries when \(r=0\).

Every layer through five contains a high sum. At layer six the only possible high sums are
\[
 2+2(b_{i-2}+2b_{i-1}+b_i)-[i=2],\qquad 2\le i\le r+1.
\]
They reach 10 precisely at three consecutive ones, proving (1). When \(BBB\) occurs the calculation gives \(\tau>6\). Its subsequent fate is unrestricted by this result.

## A joint obstruction to recurrence

Let \(q\) be the state after \(U\), with right actions written \(q\cdot R\). For a finite reader valid on \(S_6\), the directed graph of the three maps \(A,BA,BBA\) must satisfy
\[
                q\notin q\cdot\Gamma^+ .                             \tag{2}
\]
A return would give the same final state after appending \(A V\) to both paths. In particular, every state reachable by a positive number of these blocks belongs to a closed set disjoint from \(q\). This is a test on the three maps together, since returning paths can use any mixture of them.

The function `return_word(q, a, b)` in the [verifier](monoid_insertions.py) uses breadth-first search on this graph. A shortest positive return has at most as many blocks as states, since any repeated interior state would allow deletion of a cycle. The test therefore takes linear time in the number of states for explicit transition tables.

One can supply an arbitrary additional finite group product as an input to the final decision. If \(q\cdot R=q\) for \(R\in\Gamma^+\), use \(R^m\) where \(m\) is the order of its group image. The added product agrees on the two words, while (1) still gives delay six. This includes a finite list of width residues and ordered subsequence counts modulo arbitrary integers. The latter come from multiplying \(1+X\) in the truncated free algebra over a finite residue ring, where positive-degree terms are nilpotent and every \(1+X\) is a unit. The same argument works with finite group factors in the periodic insertion tests below.

**Generalized inverses.** Write \(a,b\) for the actions of \(A,B\). Suppose \(q\) belongs to the image of \(a\), as it does automatically for a raw reader. Then for every word \(W\) avoiding \(BBB\),
\[
                         a\,\phi(W)\,a\ne a,                         \tag{3}
\]
where \(\phi\) denotes the transition product. Indeed \(q=z\cdot a\), so equality gives \(q\cdot WA=q\), and \(WA\) factors over \(\Gamma\). Thus \(b\) and \(b^2\) cannot serve as inner inverses of \(a\). If \(b^3\) equals one of \(1,b,b^2\), reducing each long run of \(b\) proves that \(a\) cannot be regular in the submonoid generated by \(a,b\). Regularity here means the existence of \(y\) in that submonoid with \(aya=a\).

For example, consider a raw reader in which 2 increases a counter by one, clipped at its upper bound, and 1 decreases it by one, clipped at zero. For any bound, \(aba=a\), so no such reader works even with arbitrary transitions on the other sums. This applies to products of these counters and finite groups. The counter actions can each have arbitrarily long transients. More generally, in a family of counters initialized at zero with positive increments \(d\) on 2 and decrements \(r\) on 1, allow different bounds and different \(d,r\) with \(d\le2r\) in every coordinate. After the initial 2 the block \(BBA\) returns every counter to its current value. Equation (2) again excludes the family.

**Invariant subspaces.** Suppose instead the test is nonvanishing of \(f(w)=\alpha M_w\beta\) over a field. Define
\[
 v=M_A M_V\beta,\qquad H=\operatorname{span}\{M_Rv:R\in\Gamma^+\},
 \qquad K=H+\operatorname{span}\{v\}.
\]
Then \(\alpha M_U\) vanishes on \(H\) and is nonzero on \(v\), so \(K/H\) is one-dimensional. Every \(M_D\) for \(D\in\Gamma\) maps \(K\) into \(H\) and leaves \(H\) invariant by concatenation. The induced actions on this common quotient all vanish. This requires a quotient on the specified cyclic space, without asserting that the full matrices have a common kernel.

## Two exact unary restrictions

Equation (1) gives \(\tau(U A^k V)=6\) for every \(k\ge2\). Deleting \(A\) gives the row of 1378731 with \(\tau=6\) as well. Thus, on this entire family a reader valid on \(S_6\) must accept exactly \(k=1\). In the raw alphabet the two initial 2s merge into one run. Deleting both yields the row of 37873 with \(\tau=2\), so on \(S_2\) the accepted run length is exactly two.

At time 17 the integer is \(1794102596\), with folded pairs \(7,16,14,6,1\) and even width. Write \(U' B V'\) for its word, ending with the event \(V'\). The second calculation gives
\[
\begin{aligned}
 \tau(U'V')&=20,\\
 \tau(U' B^k V')&=7 &&(k\ge2),\\
 \tau(U' X_s^k V')&=7 &&(s=2,3,\ k\ge1).
\end{aligned}
\]
On \(S_7\) the reader therefore accepts exactly one copy of \(B\) among all these unary substitutions. The image of \(B\) in its transition monoid must lie outside both cyclic submonoids generated by \(X_2,X_3\). The calculations proving the delays appear below.

For a finite monoid, define the index of \(x\) as the least \(j\ge0\) such that \(x^j=x^{j+d}\) for some \(d>0\). An accepted exponent \(r\) followed by a rejected tail forces index at least \(r+1\), since otherwise a multiple of the period reproduces exponent \(r\) in that tail. The same bound holds starting at the actual prefix state. Consequently the actions of \(A\) at time 13 and \(B\) at time 17 each require index at least two, and the raw 2 at time 13 requires index at least three even on \(S_6\). This last bound needs only the rejected tail.

In particular no completely regular monoid can suffice, because each element belongs to some subgroup and hence has index at most one. This covers bands, where every element is idempotent, and arbitrary products of bands and groups. The exact unary tests also rule out assigning a fixed direction of monotonicity to insertion of the tested letter, in either direction, since both deletion and duplication of the single accepted copy lead to rejection.

## Products on both sides of the observed letter

Returning to time 13, put \(D=CB\), the pair of sums \(0,1\). The two placements have different first free times,
\[
 \tau(U D^k A V)=14\quad(k\ge4),\qquad
 \tau(U A D^k V)=8\quad(k\ge3).
\]
If \(e=\phi(D)^\omega\) denotes the unique idempotent power in a finite monoid, on \(S_8\) both
\[
             \phi(U)e a\phi(V),\qquad \phi(U)a e\phi(V)
\]
must differ from \(\phi(U)a\phi(V)\). Indeed a sufficiently large multiple of the eventual period realizes \(e\) in each tail. In particular \(ea\ne a\) and \(ae\ne a\). The first constraint alone still holds on \(S_{14}\). The product \(D\) contains no occurrence of \(A\), so these requirements constrain how another part of the transition monoid acts on \(a\).

At time 19, write the word as \(U'' P Q V''\) where \(P=X_4\) and \(Q=X_6\) are the final two ordinary pairs. In this context the replacements
\[
 \varepsilon,\quad P,\quad Q,\quad QP,\quad QPQ,\quad PQP^k\ (k\ge1)
\]
have respective delays \(5,5,3,12,3,5\). Writing \(p=\phi(P),\,q'=\phi(Q)\), a reader on \(S_5\) must satisfy
\[
                   pq'\ne q'p,\qquad pq'p^\omega\ne pq'.
\]
The first inequality is the [known exchange](EVENT_HISTOGRAM.md). The second disallows moving an idempotent power of \(P\) across \(Q\) when that power fixes \(P\). On \(S_3\) both \(P\) and \(Q\) have a rejected deletion and a rejected insertion in this one context.

## Verification of the periodic insertions

I use the [closed carry path rule](SIGNATURE_ALGEBRA.md#three-insertions-into-the-actual-orbit) for blocks of one or two sums. At a cut with state \((g,a,b,h)\), pass the low carry \(a\) through the block in its written order and the high carry \(b\) through it in reverse order. Require that both return to their original values. In written order let the resulting low and high digits be \(\ell_i,r_i\) for \(1\le i\le m\). A stay emits \(\ell_i+r_i\). On growth require \(r_m=h\), set \(r_0=h\) and emit \(\ell_i+r_{i-1}\). This restores the pending digit at the far end of the block. All exterior and interior positions thus see their original carries. Repeating the block repeats its output at the same cut, and induction applies through successive additions if the final block is low.

The following data give the base exponent, the cut numbered from zero and the successive blocks, including the last one. The [verifier](monoid_insertions.py) checks the carry equations and row maxima at each layer. It also checks every claimed smaller exponent by ordinary addition.

~~~text
Time   Pattern     Base   Cut   Successive inserted sums
 17    B^k           6     8    1 2 4 8 16 14 10 2
 17    X_2^k         8     8    2 4 8 16 14 10 2 4
 17    X_3^k         8     8    3 6 12 6 12 6 12 6
 19    PQ P^k        4     8    4 8 16 14 10 2
 13    D^k A         5     8    (1,0) (2,0) (4,0) (8,0) [8 16 14 10 2 4 8 16 14 10 2]
 13    A D^k         3     5    (1,0) (2,0) (4,0) (8,0) [8 16 14 10 2]
~~~

Each number in square brackets stands for two equal sums. Both cuts for \(D\) fall between a 0 and a 1 inside the alternating run, so inserting \(1,0\) there increases its exponent by one. The proof for the unrestricted binary language is (1). The script checks its boundary terms and local triples independently.

## Limit of a finite set of orbit contexts

These tests leave general finite monoids open. For any fixed finite list of orbit words one can store every word up to the largest listed length and send all longer products to one absorbing element. Multiplication is concatenation with this length cutoff. This finite aperiodic monoid separates the listed words from every distinct substitute, regardless of how many substitutes the tests generate. It provides no inductive closure under \(F\). An exclusion of all finite monoids would need additional information, for instance a condition forcing returns as the orbit advances.

Run `python -B -m research.monoid_insertions` from the project root.
