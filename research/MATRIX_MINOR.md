# Spatial dimension forced by the predecessors of 196

[Exact cuts and verifier](matrix_minor.py) · [Temporal pullback](TEMPORAL_ALGEBRA.md) · [Carry events](SIGNATURE_ALGEBRA.md)

An ordered linear representation of a nonvanishing survival witness through 196 requires **at least 30 dimensions** on the raw pair sums. For an eigenfunction with nonzero eigenvalue I obtain **at least 42 dimensions** by including the predecessors of the early orbit rows. All the crossed words used in the proof are legal, so the same bounds hold when the representation is unconstrained on illegal words. The matrices can be singular and need not commute.

## Hypotheses

Write \(T(n)=n+\operatorname{rev}_{10}(n)\), let \(p(n)\) be the row of opposite digit sums and write \(Fp(n)=p(T(n))\). The row determines the result of addition since it specifies the column sums before carrying. A row is free if every sum is below ten, including the doubled center when the width is odd. Let \(c(p)\) be one on nonfree rows and zero on free rows. Put \(A=p(196)\) and \(B(J)=\{p:c(p)=1,\ Fp\in J\}\).

I read the pair sums from the outside inward and then read a single end symbol. The end is 19 for even width or \(20+a\) for central digit \(a\). A scalar or vector observable on these words has spatial dimension at most \(d\) if it can be written

\[
                X(w,e)=lM_{w_1}\cdots M_{w_k}R_e
\]

with \(d\) internal coordinates over a field. The same representation is used at every width. The argument permits an arbitrary starting row \(l_s\) after the first letter \(s\), since every prefix in the proof is nonempty. Write \(J=\{p:X(p)\ne0\}\) and suppose \(A\in J\).

| Assumption on the support | Pair sums | Complete carry events |
| :- | -: | -: |
| \(J\subseteq B(J)\) | 30 | 9 |
| \(J=B(J)\) | 42 | 17 |

The event bounds refer to products on a different alphabet, with the branch and the carries already supplied at each letter. The last section gives the argument and a further bound when each carry state has its own space.

## Why a predecessor gives another pivot

Forward propagation forces \(F^tA\in J\) for every \(t\) and excludes every input that eventually becomes free. Under equality a path of \(h\) nonfree inputs ending at \(F^tA\) also forces its starting row into \(J\), by applying \(B(J)=J\) backwards \(h\) times. This accounts for the stronger hypothesis in the second line of the table.

For a scalar eigenfunction \(c(p)X(Fp)=\lambda X(p)\) with \(\lambda\ne0\), such a starting row \(p\) has value

\[
                       X(p)=\lambda^{t-h}X(A).
\]

The same support equality holds if the transfer equation takes the form \(c(p)X(Fp)=X(p)M\) with an invertible temporal matrix \(M\). In particular, the dimension bound concerns a common spatial representation of that vector. The temporal dimension can be one.

Choose forced words \(u_i v_i\) in an order for which every \(u_i v_j\) with \(i<j\) eventually becomes free. Here \(v_i\) includes the end. For column \(j\), choose a coordinate \(\pi_j\) nonzero on \(X(u_jv_j)\). The matrix

\[
                  H_{ij}=\pi_j(X(u_i v_j))
\]

is lower triangular with nonzero diagonal. It factors through the \(d\) coordinates after each prefix \(u_i\), since the remaining product and the selected output coordinate depend only on \(j\). This proves \(d\ge\operatorname{rank} H\) over any field.

I chose the order by treating each cut as a vertex. If a crossing of prefix \(i\) with suffix \(j\) lacked a proof of termination, I required \(j\) to precede \(i\). A subset of vertices whose induced graph is acyclic gives a candidate minor by topological ordering. Only the resulting ordered cuts enter the verification.

## Arithmetic certificate

The [verifier](matrix_minor.py) gives the four lists in matrix order. A forward entry \((t,k)\) uses the first \(k\) pairs of \(F^tA\) as its prefix. An entry \((n,t,h,k)\) cuts the row of \(n\) after \(k\) pairs and certifies

\[
   p(T^h n)=F^tA,\qquad
   c(p(T^j n))=1\quad (0\le j<h).
\]

Equality here concerns the folded rows, since integers with the same row have identical images. For example the first two entries of the 42 by 42 minor are \((111546634100,21,2,1)\) and \((70546464406,20,0,2)\). The first integer goes to \(112983279211\) and then \(225955668422\), whose folded pairs are \((4,4,9,17,11,11)\) with even width, as at time 21. Its prefix \((1)\) before the second suffix \((9,8,12,24)\) gives the row of \(154646440\). Four additions give \(1262343361\), which is free.

To check any crossing, realize each pair of sum \(s\) by the digits \(\lceil s/2\rceil,\lfloor s/2\rfloor\), with the larger at the high end. The first sum is positive. Appending the specified center when needed produces a positive integer with exactly the crossed row. The verifier adds the ordinary decimal reversal until the first free row.

| Cut list | Size | Upper crossings | Latest first free time | \(\sum_i(t_i-h_i)\) |
| :- | -: | -: | -: | -: |
| FORWARD | 30 | 435 | 47 | 387 |
| BACKWARD | 42 | 861 | 46 | 452 |
| EVENT_FORWARD | 9 | 36 | 28 | 136 |
| EVENT_BACKWARD | 17 | 136 | 38 | 197 |

For the scalar eigenfunction the determinant for BACKWARD is therefore exactly \(\lambda^{452}X(A)^{42}\). The lower triangle can contain arbitrary other values. No possible choice of nonzero eigenvalue makes this determinant vanish.

## Products on complete carry events

For the [seven-field events](SIGNATURE_ALGEBRA.md), write the state at a cut after \(k>0\) pairs of an input of width \(L\) as

\[
             s=(g,c_k,c_{L-k},h_k).
\]

Here the subscripts on \(c\) denote ordinary carry bits in units-first order. The branch \(g\) records growth and \(h_k\) is the pending high output digit on growth, zero on a stay. Every cut in the two event lists has the same state \(s_*=(0,0,1,0)\). Consequently the carries along one prefix and another suffix fit at both cuts, the branch is unchanged, and the concatenation gives the event word of the crossed row. The prefix is nonempty, so the initial flag is preserved. The local addition equations and uniqueness of the ordinary carries justify this concatenation. The verifier also compares the full event words directly for every upper crossing used here. The triangular argument now applies to the event matrices themselves.

If each cut state \(s\) has its own vector space of dimension \(d_s\), take the submatrix of a raw list on all indices with state \(s\). These crossings concatenate in the event alphabet for the same reason, so \(d_s\) is at least the number of such indices. The raw lists contain 7 and 10 cuts respectively at \(s_*\). Replacing just these contributions by the event bounds gives

\[
    \sum_s d_s\ge 30-7+9=32
    \quad\text{or}\quad
    \sum_s d_s\ge 42-10+17=49,
\]

respectively. The sum counts separate state spaces. A single space reused across events is subject to the individual bounds 9 or 17.

These are necessary conditions on exact nonvanishing tests. A signed threshold permits nonzero negative values on terminating words, which would remove the required zeros. The bounds neither establish survival of 196 nor exclude all finite dimensions.

Run the verifier from the repository root with assertions enabled.

~~~text
python -B -m research.matrix_minor
~~~
