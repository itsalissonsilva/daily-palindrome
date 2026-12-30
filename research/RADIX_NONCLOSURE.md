# Finite ordered subsequence signatures fail to close in every radix

[Integer checker](radix_nonclosure.py) · [Decimal construction](SIGNATURE_COLLISIONS.md) · [Seven-field event convention](SIGNATURE_ALGEBRA.md)

I extended the decimal separation to every integer base \(b\ge2\). Even the order-one event counts of the **next** addition cannot be recovered from any fixed finite order of the current counts. The two inputs can have the same width and the same first three width changes. One produces its first palindrome on addition three and the other does not produce a palindrome on any of those three additions.

## Statement

Let \(T_b(n)=n+\operatorname{rev}_b(n)\). Number the \(w\) digits from the units end and write \(p_i=d_i+d_{w-1-i}\). An input is free if all \(p_i<b\). The next row \(F_b(p)\) is obtained by ordinary normalization,
\[
 p_i+c_i=y_i+b c_{i+1},\qquad c_0=0,\qquad 0\le y_i<b,
\]
followed by forming the mirror sums of \(y\), with the new leading digit 1 appended if \(g=c_w=1\). I write G for growth and S for a stay. Define
\[
 \tau(p)=\inf\{j\ge0:F_b^j(p)\text{ is free}\},\qquad S_h(p)=[\tau(p)\ge h].
\]

On reading one pair from the outside toward the center, record the event
\[
       ([i=0],g,c_i,c_{w-i},h_i,p_i,c_{w-1-i}),
 \qquad h_i=\begin{cases}y_{w-i}&g=1,\\0&g=0.\end{cases}
\]
At the end \(i=\lfloor w/2\rfloor\) replace the sixth field by \(2b-1\) for even width or \(2b+d_i\) for odd width, and the seventh field by 2. Let \(E(p)\) be the resulting word. The signature \(\pi_k(p)\) records the exact number of occurrences of each word of at most \(k\) events as an ordered subsequence of \(E(p)\), allowing gaps.

**Theorem.** For every \(b\ge2\), every \(k\ge1\), and every width \(w\) at least the bound below, there are legal rows \(p,p'\) of width \(w\) with
\[
 \begin{gathered}
 \pi_k(p)=\pi_k(p'),\qquad \pi_{k+1}(p)\ne\pi_{k+1}(p'),\\
 \tau(p)=2,\qquad \tau(p')>2,\qquad
 \pi_1(F_b(p))\ne\pi_1(F_b(p')).
 \end{gathered}
\]
Both schedules begin SGS. The first positive palindrome occurs at step three for \(p\) and strictly later, if at all, for \(p'\). The sufficient widths are
\[
 w_0(b,k)=
 \begin{cases}
 2+5\cdot2^k & b=2,\\
 6+3\cdot2^k & b=3,4,\\
 6+2\cdot2^k & b\ge5.
 \end{cases}
\]
These are sizes of explicit constructions. I make no minimality claim.

The difference in \(S_3\) is the earliest possible disagreement of the free-input survival indicators at order \(k\ge1\). Indeed the present sums are recorded, and each event fixes its output sum or terminal output. On S the two emitted digits are determined by the input sum and the incoming bits. On G the low digit is paired with \(h_i\). An even end on G gives a central digit \(h_i\), and at an odd end the normalized central digit is doubled on S or paired with \(h_i\) on G. Hence the event histogram determines whether the current and the next row are free. Applied at the next time, this also proves the claimed difference of the two next histograms from the different values of \(\tau\).

## The construction

Put \(m=\lfloor b/2\rfloor\). Use a common prefix \(P\) of pair sums and two blocks \(U_0,V_0\) as follows.
\[
\begin{array}{c|c|c|c}
 b&P&U_0&V_0\\
 \hline
 2&(1)&(0)&(0,2,0,0)\\
 3,4&(m,b,m-1)&(0)&(1,0)\\
 b\ge5&(m,b,m-1)&(0)&(1)
\end{array}
\]
For \(j\ge0\) set
\[
                  U_{j+1}=U_jV_j,\qquad V_{j+1}=V_jU_j .
\]
The two halves start with \(PU_k\) and \(PV_k\). For \(k\ge1\) each uses \(2^{k-1}\) copies of each original block. This gives equal lengths, and doubling them gives the displayed width bounds. For a larger width append as many zero pairs as needed, with a central zero at odd width. Reflect the half around this end. Splitting each sum into its ceiling and floor halves with the larger digit on the leading side realizes an ordinary integer of the required width.

### Why the complete signatures agree through exactly order \(k\)

The first addition is a stay. In bases at least three the prefix has just one high sum \(b\), followed by a reset \(m-1\le b-2\). The variable letters 0 and 1 are all low resets, with both carry bits zero at each block boundary. In binary the outer 1 is followed by a zero at the start of either block. That zero fixes the reverse bit at the prefix. The only high sum in \(V_0\) is surrounded by zeros, and the two bits at every block boundary are again zero. Consequently each block has a fixed complete string of event labels regardless of its neighbors. The prefix and end events are common to both words.

Work in the free associative algebra over \(\mathbb Q\) with an indeterminate for each event. For an event string \(e_1\cdots e_s\), the product \(\Sigma=\prod_i(1+e_i)\) has exactly the ordered subsequence counts as coefficients. Write \(X_j,Y_j\) for these products on the event strings of \(U_j,V_j\), and \(u,v\) for the degree-one parts at \(j=0\). They are linearly independent, since \(V_0\) contains an event with a nonzero sum absent from \(U_0\).

With \(D_j=X_j-Y_j\), concatenation gives
\[
 D_{j+1}=[D_j,Y_j-1].
\]
The lowest term of \(D_1\) is \(uv-vu\). At \(j\ge1\) the linear part of \(Y_j\) is \(2^{j-1}(u+v)\). Thus the degree-\((j+1)\) part \(L_j\) of \(D_j\) satisfies
\[
       L_1=uv-vu,\qquad L_{j+1}=2^{j-1}[L_j,u+v].
\]
No term of lower degree occurs. To see that \(L_j\ne0\), extend \(u,v\) to a basis of the event space. Every monomial in \(L_j\) contains \(v\), so the coefficient of \(vu^{j+1}\) in \(L_{j+1}\) is \(2^{j-1}\) times that of \(vu^j\) in \(L_j\), starting at \(-1\). The common prefix and suffix products both have constant term one, leaving the first differing degree unchanged.

### The arithmetic in bases at least three

Let \(z_1,\ldots,z_s\) denote the variable pair sums after the prefix, including any zero padding. The first entry is zero in \(U_k\) and one in \(V_k\). After the first stay the folded pairs are
\[
                (2m+1,0,2m-1,2z_1,\ldots,2z_s).
\]
The doubled center, when present, remains zero. Indeed the sum \(b\) emits zero on both sides and sends a carry to each neighboring pair. The outer sum is now at least \(b\), so the next addition grows. No internal carry occurs on this growth. The inner sums are at most \(b-1\) and the zero at position 1 stops the carry from the outer pair.

Write \(h=2m+2-b\), which is 1 at odd bases and 2 at even bases. The new pairs begin
\[
               (h,h,2m-1,\ 2m-1+2z_1).
\]
Subsequent ordinary joins have values \(2z_i+2z_{i+1}\). At \(b=3,4\) the inserted zero after each 1 bounds these by 2. At \(b\ge5\) they are at most 4. An even parent gives a doubled central sum \(4z_s\), which is safe since \(z_s=0\) at bases 3 and 4. An odd parent gives a final pair sum \(2z_s\). Thus the only possible high sum is \(2m-1+2z_1\). It is low for \(U_k\) and high for \(V_k\).

### Why binary needs a different block

For \(b=2\), each \(V_0\) creates a single high sum 2 at some pair position \(j\), with distinct such positions at least four apart. The first position is \(j=2\) if the word begins with \(V_0\) and \(j\ge3\) if it begins with \(U_0\). There is at least one such position because \(k\ge1\).

The first stay gives a row \(q\) with outer sum 2. Each isolated 2 contributes a 1 at \(j-1\) and \(j+1\), and zero at \(j\) itself. All other interior entries are zero, apart from the reflected copies. The spacing and the two zeros at the end of \(V_0\) ensure that no two of these ones are adjacent, including across the center.

In the \(U_k\) case \(q_1=0\), so the next growth has only the outer carries. Each outer 2 reduces to 1, every interior entry retains its value and the next row consists of adjacent sums of these reduced values with zero endpoints. There are no adjacent ones, so this row is free.

In the \(V_k\) case \(q\) begins with \((2,1,0)\). The growth carry passes through the 1 from the low side while the high side receives zero there. The next row therefore starts with \((1,0,2)\). It is nonfree and the following addition is a stay, since the second entry resets the carry reaching the leading 1.

### Palindrome times

In every base a stay gives a palindrome exactly on a free input. Equality of opposite emitted digits implies equality of their incoming bits by reduction modulo the base, and then equality of their outgoing bits by the column equations. The two reflections give \(c_i=c_{i+2}\) wherever defined. Both \(c_0\) and \(c_1=c_w\) are zero, proving the claim.

The first stay is nonfree. On the second addition the new leading digit is 1. In binary and at odd bases the units digit is zero. At even bases at least four the low digit at position 2 is \(2m-1\) and its opposite is zero. Thus neither second output is a palindrome. The third addition is a stay, by the binary calculation or by \(h\le b-2\) at larger bases. The free input gives the first palindrome and the nonfree input does not.

## Additional arithmetic data

The construction can retain any prescribed position classes modulo \(d\ge1\) in the event labels, and can preserve the starting integer modulo any fixed \(M\) coprime to \(b\). Choose a common block length \(D\) at least the original two lengths, divisible by \(d\) and satisfying \(b^D\equiv1\pmod M\). Such a multiple exists by finiteness of the group of units modulo \(M\). Pad the two starting blocks on the right by zeros to length \(D\) before applying the recursion. These zeros preserve the carry argument and reset state. Every copy of a block now has the same position labels. The two final words contain the same numbers of the two blocks. With the specified digit split their contributions to the integer are therefore congruent modulo \(M\), since corresponding digits on each side differ in position by multiples of \(D\). This strengthens the data at the expense of width.

The theorem rules out any universal update from the current \(\pi_k\) to even the next \(\pi_1\), and any test of \(S_3\) from \(\pi_k\), even with exact width. It does not exclude an invariant on a restricted family of rows. Neither member is required to lie on the orbit of 196, and the second member is not claimed to avoid forever.

The proof is independent of enumeration. Run the [checker](radix_nonclosure.py) from the project root with `python -B -m research.radix_nonclosure`. It compares integer addition, complete event signatures through degree \(k+1\), and palindrome and free-input times at selected bases through order four, including even and odd widths. It also checks padded examples modulo seven.
