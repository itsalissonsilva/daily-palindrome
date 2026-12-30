# The exact order required for three decimal inputs

[Ordered event counts](SIGNATURE_COLLISIONS.md) · [Integer verification](short_signatures.py)

I can reduce the least order needed to decide \(S_3\) at a given decimal width to the reconstruction threshold for binary words. The reduction goes in both directions. The two carry fields and the pending digit restrict the words that can have the same signature, and these restrictions save one position in the upper bound.

Let \(S_h\) consist of the rows having a mirror sum at least ten at each of the first \(h\) input times \(0,\ldots,h-1\). I call a row free when all its sums are below ten. For a word \(w\) let \(\pi_k(w)\) count every ordered subsequence through length \(k\), including the empty word. The decimal word is the [full seven-field record](SIGNATURE_ALGEBRA.md#the-hypotheses) of a single addition. Write

* \(K_3(L)\) for the least \(k\) at which an arbitrary function of \(\pi_k\) decides \(S_3\) on all legal rows of width \(L\),
* \(r(n)\) for the least \(k\) at which \(\pi_k\) distinguishes all binary words of length \(n\).

**Theorem.** For \(L\ge6\),
\[
 \boxed{K_3(L)=r\left(\lfloor L/2\rfloor-2\right).}
\]
The same equality holds if I restrict the decision to \(S_2\), or ask for reconstruction of every nonfree mirror row. Reconstruction refers to the sums, since different digit pairs can give the same sum.

## From binary words to decimal inputs

I work with the noncommutative product \(\Sigma(w)=\prod_i(1+w_i)\). Its coefficients through degree \(k\) are \(\pi_k\). Common prefixes and suffixes can be cancelled since their products have constant term one and hence are invertible after truncation. Identifying letters or deleting all occurrences of a chosen letter also preserves equality, by sending its variable to the new letter or to zero.

Put \(m=\lfloor L/2\rfloor\) and \(n=m-2\). Given two distinct binary words of length \(n\) agreeing through degree \(k\), cancel their maximal common prefix and append equally many zeros to each word. The two resulting words start with different bits. For either word \(b_1\ldots b_n\) take the exterior-to-interior sums
\[
        (5,13,10+b_1,\ldots,10+b_n).
\]
For odd width I include the central digit 5. Every pair sum \(s\) is realized by the digits \(\lceil s/2\rceil,\lfloor s/2\rfloor\), with the first digit nonzero.

The first addition stays at the given width. The sum 13 starts a low carry and all the inner sums continue it through the opposite 13. The two bit events are thus distinct loops \((0,0,1,1,0,10+b_i,1)\) at the same carry state. The first two events and the end are common. Consequently the complete words still agree through degree \(k\), and the first differing degree is unchanged.

Put \(q_i=2+2b_i\). The first output row has paired sums \((11,7,q_1,\ldots,q_n)\) and central digit 1 when present. The next addition grows and gives the paired sums
\[
       (2,9,7+q_1,q_1+q_2,\ldots,q_{n-1}+q_n)
\]
followed for even initial width by the central digit \(q_n\), or for odd initial width by the last pair \(q_n+2\). In particular \(2q_n\le8\). The only possible high sum is \(7+q_1=9+2b_1\), so both inputs lie in \(S_2\) and exactly the one starting with bit 1 belongs to \(S_3\). This proves the three lower bounds.

## What the carry state adds to reconstruction

Take \(k=r(n)\ge1\). At every length at most \(n\), equality of \(\pi_k\) implies equality over any alphabet. Indeed I could separate two distinct letters at a differing position by mapping the alphabet to two symbols, then append zeros to reach length \(n\).

Suppose two legal decimal words agree through degree \(k\). The first event has a unique first flag and the end has a unique last field 2. Their labels are therefore fixed by the degree-one counts. Cancelling both leaves \(m-1=n+1\) ordinary events. If the remaining words are different, their first letters \(A,B\) must differ since otherwise I could cancel another letter. A third letter would occur in both words and deleting all copies of it would give shorter words still starting with \(A,B\), which is also impossible.

Both \(A\) and \(B\) therefore start at the state determined by the common outer event. Each has a successor in at least one word, since each occurs first in a word of length at least two. Every possible successor starts at that same state, so both letters are loops.

Write the state as \((g,a,b,h)\) with growth bit \(g\), low and high carry bits \(a,b\), and pending digit \(h\). An ordinary sum \(s\) with inner high carry \(e\) gives a loop only if
\[
  e=b,\qquad \lfloor(s+a)/10\rfloor=a,\qquad
  \lfloor(s+b)/10\rfloor=b .
\]
On growth there is the extra equation \((s+b)\bmod 10=h\). The high carry equation and this last equation give a unique \(s\), ruling out two loops. On a stay the first outer sum is at most 9, so the low carry after it is zero. Thus \(a=0\) and \(s\le9\). If \(b=1\) the only possible sum is 9. This leaves \(a=b=0\), in which case the entire paired row is below ten and the central sum, if present, is also below ten by the two zero carry bits. Both rows are free.

It follows that the signature distinguishes every nonfree row even from all other legal rows. This gives the upper bound, including for a decision on \(S_2\).

## Sharp widths and asymptotic bounds

Let \(d_k\) be the shortest binary length with two different words agreeing through degree \(k\). At fixed length \(n\ge k\) this is the usual \(k\)-deck problem. In fact for \(|a|\le k\), counting extensions of a chosen occurrence of \(a\) gives
\[
 \sum_{|u|=k} N_u(w)N_a(u)=
 {n-|a|\choose k-|a|} N_a(w).
\]
Hence counts at level \(k\) alone recover all lower levels over the rationals. Appending common bits preserves equality. For \(k\ge1\) the first even and first odd decimal widths at which \(\pi_k\) fails to decide \(S_3\) are exactly
\[
                         2d_k+4,\qquad 2d_k+5 .
\]
At widths below six there is at most one ordinary event between the marked endpoints, so degree one already determines the row.

The binary values through \(k=5\) are given in [Dudík and Schulman, section 4](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=10), and [Chrisnata et al., sections 2.1 and 3](https://yaakobi.net.technion.ac.il/files/2022/08/60_k_Decks_Disc_Math21.pdf#page=3) establish \(d_6=30\). The checker verifies witnesses at the resulting widths. Minimality uses these published results.

| Order \(k\) | 1 | 2 | 3 | 4 | 5 | 6 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Binary length \(d_k\) | 2 | 4 | 7 | 12 | 16 | 30 |
| First even width | 8 | 12 | 18 | 28 | 36 | 64 |
| First odd width | 9 | 13 | 19 | 29 | 37 | 65 |

With natural logarithms, [Dudík and Schulman, Theorem 4 and equation (3)](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=2) give \(\log d_k\le(3/(2\log 3)+o(1))(\log k)^2\). Their discussion of the upper reconstruction bound gives \(r(n)=O(\sqrt n)\). Inverting the first estimate at \(n=\lfloor L/2\rfloor-2\) yields
\[
 \exp\!\left[\left(\sqrt{2\log 3/3}-o(1)\right)\sqrt{\log L}\right]
 \ \le\ K_3(L)\ \le\ O(\sqrt L).
\]
These bounds concern a decision valid for all inputs of a fixed width. The lower bound applies to any postprocessing of the ordered counts. It leaves open whether a signature of the actual orbit of 196 admits a terminating substitute at every order.

## Prescribing the first differing degree

The threshold only requires agreement through \(k\). For the [strict hierarchy](SIGNATURE_COLLISIONS.md#a-strict-hierarchy-on-legal-rows) I also want a difference in degree \(k+1\). I give a separate construction with binary length
\[
  \exp\!\left(\frac{(\log(k+1))^2}{\log 2}
               +O(\log(k+1)\log\log(k+2))\right)
\]
or smaller. The method uses equal moments as in the [template construction of Dudík and Schulman](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=3). I vary one common block to control the quadratic term, since the multiplicity furnished by a counting argument can exceed the desired value.

### Substitution and its first two terms

Let \(U,V\) be equal-length binary words starting respectively with 0 and 1. Write
\[
       P=\Sigma(V),\qquad D=\Sigma(U)-P,\qquad
       E=D_h\ne0,\quad D_j=0\ (j<h),\qquad X=P_1,
\]
where subscripts denote homogeneous parts. In the recursion \(h=1\) starts with the two single letters. Choose \(f(z)=\sum_{i=0}^{M-1}\sigma_i z^i\) with \(\sigma_i\in\{-1,0,1\}\), \(\sigma_0=1\) and \(f(1)=0\). At sign \(+1\) put \(U,V\) in the respective words, at sign \(-1\) put \(V,U\), and at sign zero begin with \(V,V\). I allow changing any zero to \(U,U\).

Expand both products by writing each \(U\) as \(P+D\). Terms with one \(D\) in the difference sum to
\[
  \sum_i\sigma_i P^i D P^{M-1-i}
      = f(\operatorname{Ad}_P)(D)P^{M-1},\qquad
   \operatorname{Ad}_P(Y)=PYP^{-1}.
\]
Here I can truncate above any degree in use. The operator \(\operatorname{Ad}_P-I\) raises degree by at least one with first term \([X,Y]\) on homogeneous \(Y\). If \(f\) vanishes to order at least \(r\) at 1, the displayed expression therefore starts in degree at least \(h+r\). Terms with \(j\ge2\) copies of \(D\) have order at least \(jh+1\) in the difference, since both words have the same number of \(U\) blocks and their degree-\(jh\) contributions are equal multiples of \(E^j\).

For **exact multiplicity** \(1\le r\le h\), the new first difference is in degree \(h+r\) with value
\[
             \frac{f^{(r)}(1)}{r!}\operatorname{ad}_X^r(E),
       \qquad \operatorname{ad}_X(Y)=[X,Y].
\]
To see nonvanishing, take \(X\) and a second independent linear form \(Z\) as the two letters over the rationals. For \(h\ge2\), the commutative image of \(D\) vanishes since \(U,V\) have the same letter counts. Thus \(E\) cannot be a scalar multiple of \(X^h\). This also holds for the initial two single letters by inspection. With \(Z>X\) the largest word \(W\) in \(E\) contains \(Z\). The leading words \(XW,WX\) differ, and the same argument applies at each further commutator.

### The common block

For a guaranteed difference in degree \(2h+1\), take any polynomial of multiplicity **at least** \(h+2\) and replace \(z\) by \(z^2\). Position 1 is now a zero, with the first sign \(+1\) at position 0. The linear term vanishes through degree \(2h+1\), and so do all terms with at least three copies of \(D\). Write \(I,J\) for the two sets of positions of \(U\) and put
\[
      c=\sum_{i<j,\ i,j\in I} i-\sum_{i<j,\ i,j\in J} i .
\]
They have equal size and equal sum of positions. In particular the analogous difference of sums of \(j\) is \(-c\). The quadratic contribution in degree \(2h+1\) is precisely
\[
                       c(XE^2-2EXE+E^2X).
\]
Indeed, in \(P^i D P^{j-i-1} D P^{M-1-j}\) the three placements of \(X\) have multiplicities \(i,j-i-1,M-1-j\). Terms involving \(D_{h+1}\) cancel because the numbers of pairs agree. The leading words \(XWW,WXW,WWX\) are distinct since \(W\) contains \(Z\), so the polynomial multiplying \(c\) is nonzero.

If \(c=0\), change the common block at 1 to \(U,U\). The change in \(c\) is
\[
             \sum_i \sigma_i\min(i,1)=\sum_{i>1}\sigma_i=-1
\]
using the dilated signs. If \(c\ne0\) retain \(V,V\). This gives first difference exactly \(2h+1\) in either case while preserving distinct first bits.

### Length estimate

For \(r=h+2\), a polynomial before dilation of length \(M=O(r^2\log(2r))\) suffices. Send a subset \(I\subseteq\{0,\ldots,M-1\}\) to its \(r\) integer moments \(\sum_{i\in I}\binom{i}{j}\), \(0\le j<r\). The number of vectors is at most
\[
        \prod_{\ell=1}^r \left(1+\binom{M}{\ell}\right)
            \le 2^r M^{r(r+1)/2}.
\]
For sufficiently large constant \(C\) and \(M=\lceil C r^2\log(2r)\rceil\) this is less than \(2^M\), by taking logarithms. The difference of two colliding indicators gives the required polynomial by the binomial expansion at 1. Removing an initial power of \(z\) and choosing its sign fixes the constant term.

To reach a prescribed first degree \(H\ge3\), first construct degree \(h=\lfloor(H-1)/2\rfloor\), then use the common block to reach \(2h+1\). For even \(H\) add one more degree by the two blocks \(UV,VU\) using the exact multiplicity rule with \(f=1-z\). The initial cases \(H=1,2\) have lengths 1 and 2. At each scale the length multiplier is at most \(C' H^2\log(2H)\). The logarithms of the quadratic factors sum to
\[
  \sum_{j=0}^{\lfloor\log_2 H\rfloor} 2\log(H/2^j)
        =\frac{(\log H)^2}{\log 2}+O(\log H).
\]
The remaining logarithms contribute \(O(\log H\log\log(2H))\). Taking \(H=k+1\) proves the claimed estimate. The decimal construction preserves the exact degree at both width parities.

## Short finite examples

For small orders I use the products \(\prod_{i\in T}(1-z^i)\) tabulated by [Borwein and Mossinghoff, Table 1](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf#page=5). Their degree and multiplicity are known explicitly. From the seeds through \(k=6\), the checker minimizes the lengths obtained with this finite list by the recursion \(N_k=\min_r M_r N_{k-r}\) for \(2r\le k+1\), where \(M_r\) counts all coefficients of the order-\(r\) product, including internal zeros. These are upper bounds for a strict collision.

| Order \(k\) | 8 | 10 | 12 | 16 | 20 | 32 | 64 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Binary length | 112 | 256 | 690 | 4,704 | 15,872 | 752,640 | 2,241,764,000 |

Run `python -B -m research.short_signatures`. The checker compares complete ordered counts on the small seeds, on an exact multiplicity example and on both choices of the common block, always using both decimal parities. The large lengths use only the recurrence and verified polynomial coefficients.
