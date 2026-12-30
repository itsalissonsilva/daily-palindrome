# Invariant subspaces forced by the free basin

[Exact arithmetic checks](basin_subspaces.py) · [Spatial minors](MATRIX_MINOR.md) · [Separated inputs](TENSOR_TRANSFER.md)

The matrix for pair sum zero must have rank at least four in an ordered nonvanishing witness through 196, or at least seven if the support equals its killed preimage. I obtain these bounds by constructing a proper invariant subspace **inside the row space of that matrix**. This also restricts products of the other letters compressed to that space.

## The representation

Write \(T(n)=n+\operatorname{rev}_{10}(n)\), let \(p(n)\) denote the row of opposite digit sums and put \(Fp(n)=p(T(n))\). Call a row free if all sums, including the doubled center, are below ten. I use the folded word of ordinary pair sums read from the outside inward, with end symbol 19 at even width and \(20+a\) for center digit \(a\).

Consider a scalar or vector readout over a field, given on nonempty pair words by
\[
       X(h w,e)=l_h M_w R_e,\qquad M_w=M_{w_1}\cdots M_{w_k}.
\]
The initial row \(l_h\) can depend on the outer sum. Assume \(X(p(196))\ne0\) and that \(X(p)\ne0\) implies both that \(p\) is nonfree and that \(X(Fp)\ne0\). Thus all eventually free inputs give zero. For the stronger bounds I assume the converse implication as well. An eigenfunction of the killed pullback at any nonzero eigenvalue satisfies this equivalence.

## A family of invariant subspaces

For a sum \(s\) set \(r(s)=s-9[s\ge10]\). Call a sequence separated when adjacent entries \(s,t\) satisfy \(r(s)+r(t)\le9\). If a full symmetric row is separated and begins with a high sum \(h\ge10\), the next input is free. Indeed, each 9 is flanked by zeros and receives no carry, so the outgoing carry at every column is the high flag of its sum. The addition grows. In the new alignment each interior pair combines digits from adjacent old columns, with each column contributing its residue modulo ten and the carry from the other column. Their total is \(r(s)+r(t)\). The new outer sum is \(r(h)\).

Write \(V\) for the row space of the representation and \(W=V M_0\). For \(0\le j\le9\), let \(U_j\) be the span of \(l_h M_w\) over separated prefixes \(hw\) beginning with \(h\ge10\) and ending with a letter of reduced value at most \(j\). The empty \(w\) is allowed. These spaces satisfy
\[
 U_0\subseteq U_1\subseteq\cdots\subseteq U_9,\qquad
 U_j M_s\subseteq U_{r(s)}\quad\text{if }j+r(s)\le9.
\]
In particular \(U_j\) is invariant under all letters with \(r(s)\le\min(j,9-j)\). The only sum of reduced value zero is zero, so \(U_0\subseteq W\). For every \(s\),
\[
                  U_0 M_s M_0\subseteq U_0 .
\]
This includes every possible intervening sum, since the neighbors on both sides are zeros. More generally \(U_0 M_w M_0\subseteq U_0\) for every separated word \(w\), including the empty word.

For any suffix \(v e\) completing **every** such prefix ending in zero to a separated symmetric row, \(U_0 M_v R_e=0\). At even width one checks the adjacency of the last pair to itself. At odd width one checks its adjacency to the doubled center. I use both closures below.

## Dimensions inside the image of the zero letter

**Two directions in \(U_0\).** The folded rows at times 12 and 20 of the orbit are
\[
    (11,0\mid15,8,19),\qquad (13,0\mid9,8,12,24).
\]
Both prefix rows \(l_{11}M_0,l_{13}M_0\) lie in \(U_0\). They are independent since their own suffixes give nonzero values and interchanging the suffixes gives first free times 35 and 6 respectively.

**Independent directions modulo \(U_0\).** The rows at times 15 and 31 are
\[
   (8,9,7,0\mid25),\qquad(8,8,2,6,13,9,0\mid13,19).
\]
Both prefix vectors belong to \(W\). The two suffixes annihilate \(U_0\) by separated completion, since \(r(10)=1\) at the first center and \(r(13)=4\) at the second midpoint. The first prefix with the second suffix reaches a free input at time 9. The resulting triangular minor gives two independent vectors in \(W/U_0\).

Under the converse implication, insert three cuts between these two, in the displayed order. Each integer reaches the row at orbit time \(t\) after \(h\) nonfree inputs, so each is forced into the support.

| Integer | \(h\) | \(t\) | Prefix | Suffix |
| :- | -: | -: | :- | :- |
| 17720302760 | 4 | 21 | \(1,13,14,4,0\) | \(23\) |
| 8202112027 | 1 | 19 | \(15,4,0\) | \(4,2,19\) |
| 2937006391 | 1 | 17 | \(3,18,6,13,0\) | \(19\) |

The three new suffixes also annihilate \(U_0\). The first free times above the diagonal in the five by five minor, read by rows, are
\[
              (0,0,0,9),\quad (1,1,1),\quad (3,19),\quad (28).
\]
For a vector output choose one nonzero diagonal coordinate per column. The five independent rows modulo \(U_0\) give the stronger bound. In particular
\[
     \dim U_0\ge2,\qquad \dim(W/U_0)\ge2\ \text{or}\ 5,\qquad
     \operatorname{rank}M_0\ge4\ \text{or}\ 7.
\]

## Consequences for the matrix algebra

Factor \(M_0=P Q\) through its rank \(r\), with \(P\) of full column rank and \(Q\) of full row rank. The identification \(x\mapsto xQ\) of the \(r\)-dimensional row space with \(W\) carries the action of \(Q M_w P\) to multiplication by \(M_wM_0\). Thus the algebra generated by \(Q M_w P\) for separated words \(w\) must preserve a subspace of dimension at least two and codimension at least two, or five under equality. Even the smaller family \(Q M_s P\) cannot act irreducibly.

The whole alphabet cannot preserve \(U_0\), since \(U_0R_{19}=0\) but \(l_{11}M_0 M_{15}M_8R_{19}\ne0\). Consequently, **if \(W\) is invariant under all letters, then zero must have a Jordan block of size at least two in \(M_0\)**. Otherwise \(M_0\) would act invertibly on \(W\), hence on its invariant subspace \(U_0\). For \(u\in U_0\) we would have \(uM_s\in W\) and \(uM_sM_0\in U_0\), forcing \(uM_s\in U_0\) for every \(s\).

There is also a constraint on the two-sided ideal \(I=\mathcal A M_0\mathcal A\) in the unital algebra generated by all pair matrices. Let \(D\) be the linear span of \(M_0M_w\) for separated \(w\) ending at reduced value at most one, including \(w\) empty. Then the two matrices
\[
        M_0 M_{15} M_8,\qquad M_0 M_9 [M_8,M_{12}]
\]
are linearly independent modulo \(D\). Here \(I/D\) denotes a vector space quotient. The separation bound makes both \(l_{11}D R_{19}\) and \(l_{13}D R_{24}\) zero. The latter end has doubled center 8, explaining the bound one. Under the second contraction the first matrix gives zero, by first free time 6 on \((13,0,15,8,24)\). The second matrix gives the nonzero time-20 value since the exchanged word \((13,0,9,12,8,24)\) has first free time 11. The first contraction then detects the first matrix by the time-12 value.

These conditions allow a larger algebra in which some letters move vectors out of \(W\). They give necessary tests for a fixed matrix product and leave the existence of a witness through 196 open. The finite arithmetic checks use ordinary integer reversal and addition.

~~~text
python -B -m research.basin_subspaces
~~~
