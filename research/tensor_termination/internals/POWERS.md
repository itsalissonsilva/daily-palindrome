# Alternating moments under arbitrary matrix powers

[Classification](REPORT.md) · [Complete order-four calculation](magic/REPORT.md) · [Construction in all orders](EXISTENCE.md)

For a rational matrix $M$ of order $n\ge2$, let $P_m(k)$ be the $m$th alternating power difference of the **ordinary** power $M^k$, where $k\ge1$. Let $d(k)$ be the first positive $m$ at which this is nonzero, or infinity if every moment is zero. A power of a magic square is not required to be normal or even magic. The alternating sums still make sense. This addresses the question about powers in [Takemura's Section 12](https://arxiv.org/html/2601.06131v1).

**Theorem.** Put $h=n!/2$ and $b_m=\binom{n+m-1}{m}$.

1. Each $d(k)$ belongs to $\{n-1,\ldots,h\}\cup\{\infty\}$.
2. The complete sequence of signed permutation-sum histograms is determined by the finite rectangle $1\le m\le 2h$, $1\le k\le2b_{2h}$, in the sense that equality on this rectangle for two matrices of order $n$ implies equality at every pair of positive indices.
3. Every matrix has an eventually periodic sequence $d(k)$. An eventual period and the degree on each eventual residue class can be computed. The proof gives no general effective cutoff for the finite exceptions.
4. Whether every positive power is completely alternating is decidable by a finite zero test. If all sufficiently large powers are completely alternating, then every power from $k=n$ on is. For invertible semimagic matrices no power is completely alternating.

## Proof

For any one matrix $X$, expansion of $\det[\exp(tX_{ij})]$ shows order of vanishing at least $n-1$. Subtract one column from every other column to obtain the required factors of $t$. There are $h$ even permutation sums and $h$ odd ones. Newton's identities recover a monic polynomial with these roots from the first $h$ power sums. Thus equal moments through $h$ force equality of the two multisets. This proves the degree bound.

For a fixed $m$ the function $P_m(k)$ is homogeneous of degree $m$ in the entries of $M^k$. Cayley-Hamilton permits writing $M^k$ as a linear combination of $I,M,\ldots,M^{n-1}$, with a coefficient vector advanced by a fixed $n$-dimensional linear map. Every degree-$m$ monomial in that vector advances linearly in the list of all such monomials. This gives a recurrence of order at most $b_m$. Taking a difference between two matrices gives order at most $2b_m$. Agreement through $2b_h$ therefore implies agreement for all $k$ at each $m\le h$.

For equality of **signed histograms**, use the same recurrence argument through $2h$. Move the second matrix's odd multiset to the first matrix's even side and its even multiset to the opposite side. Both resulting multisets have size $2h$. Newton's identities through degree $2h$ give equality of these multisets. The smaller rectangle through $h$ suffices for equality of degree sequences and all moments through $h$.

For periodicity, once $k\ge n$ the generalized zero-eigenspace has vanished. Each $P_m(k)$ is an exponential polynomial with nonzero characteristic roots belonging to products of $m$ nonzero eigenvalues of $M$. This follows directly from the Jordan form. Quotients of those roots lie in the splitting field of the characteristic polynomial, of degree at most $n!$. A root of unity of order $r$ in this field has $\varphi(r)\le n!$, whence $r\le2(n!)^2$. Indeed the prime power factors of $\varphi(r)^2/r$ are at least one except possibly the single factor $1/2$ from 2 to the first power.

Take $L$ to be the least common multiple of all positive integers through $2(n!)^2$, or simply the least common multiple of the orders of root-of-unity quotients that actually occur. On each progression $k=k_0+jL$, $k_0\ge n$, equal resulting bases merge and no two remaining bases have root-of-unity ratio. A nonzero sequence of this form has only finitely many zeros by the [Skolem-Mahler-Lech theorem](https://encyclopediaofmath.org/wiki/Skolem-Mahler-Lech_theorem). Indeed an infinite arithmetic progression of zeros would retain distinct nonzero bases and contradict linear independence of polynomial times exponential sequences. That independence follows by applying powers of the shift minus each unwanted base to eliminate its polynomial, leaving a nonzero polynomial times the desired base.

Identical vanishing on each progression is decidable using its first $b_m$ terms, since the powered transition matrix is still of dimension $b_m$. The first $m\le h$ whose subsequence is not identically zero gives the eventual degree there, with infinity if none exists. Outside finitely many zeros of those subsequences the answer is exact. This also implies that the finite exceptions, if any, can only raise the degree above its eventual value in that residue class. One can minimize the eventual period by comparing the resulting finite pattern with its cyclic shifts. These bounds are for decidability, and grow very quickly with $n$.

To test complete alternation for **all** positive powers use $P_m(k)=0$ for $1\le m\le h$, $1\le k\le b_m$. For the eventual assertion, the recurrences on the tail $k\ge n$ can be taken with nonzero constant term since all surviving bases are nonzero. A tail of zeros propagates backwards as far as $n$. Finally, in the magic and semimagic case with nonzero common line sum $s$ one has
$$s^k P_{n-1}(k)=n!\det(M)^k.$$
The [cofactor derivation](../magic/notes.md) applies because the powers retain equal row and column sums $s^k$. Hence invertible semimagic matrices have degree exactly $n-1$ at every power.

## Order four

The general theorem leaves possible finite exceptions. In the exhaustive normal-square calculation all 128 completely alternating orientations have degree infinity at odd powers and four at even powers, without exceptions. Other orientations include a nilpotent centered part with degree sequence $4,6,\infty,\infty,\ldots$. See the [exact recurrences and census](magic/REPORT.md) for the remaining cases.
