# A restriction on observables from the singular carry algebra

[Transfer inequality](TENSOR_TRANSFER.md) · [Criterion for a decimal seed](../formal/Continuum/Settlement.lean)

I asked which information is lost when the carry matrices replace a digit sum by its action on the incoming bit. Even if I retain the entire ordered list of these actions, both carry directions and the exact central digit, I cannot obtain a certificate of survival in this way. The same obstruction applies when I retain a polynomial of degree at most three in each individual sum, allowing products involving arbitrarily many positions.

## Rows and the propagation condition

Write \(T(x)=x+\operatorname{rev}_{10}(x)\), and let \(p_i=d_i+d_{w-1-i}\) be the opposite digit sums of a positive integer of width \(w\), with the units digit first. A legal row is symmetric, has entries from 0 to 18 and a positive first entry, and has an even central entry at odd width. Every such row can be realized by splitting each sum into two digits and putting the larger at the leading end, halving the single center when present.

Let \(F(p)\) be the row of \(T(x)\). It depends only on \(p\), since the output digits \(y_i\) and carries \(c_i\) are determined by
\[
 c_0=0,\qquad p_i+c_i=y_i+10c_{i+1},\qquad 0\le y_i\le9.
\]
If \(c_w=1\), append a leading 1 and call the addition a growth. Otherwise call it a stay. A row is free if every entry is at most 9.

Consider any sets \(S_t\) of legal rows, indexed by nonnegative time, subject to
\[
               p\in S_t\quad\Longrightarrow\quad
               p\text{ is not free and }F(p)\in S_{t+1}.
               \tag{1}
\]
For example, a nonnegative observable satisfying
\[
 [p\text{ is not free}]\,V_{t+1}(F(p))\ge \lambda V_t(p),\qquad \lambda>0,
\]
gives (1) by taking \(S_t=\{p:V_t(p)>0\}\).

## The grid theorem

Separate the sums into the three classes
\[
          L=\{0,\ldots,8\},\qquad P=\{9\},\qquad H=\{10,\ldots,18\}.
\]
A column in \(L\) sets the outgoing bit to zero, one in \(H\) sets it to one and one in \(P\) transmits the incoming bit. I call a position in \(L\) or \(H\) a reset.

At fixed time and width, group rows by the **entire ordered word of classes**. At odd width fix the exact central entry as well. In each group restrict the ordinary digit pairs to the following grid, choosing one value per reflected pair.

\[
\begin{array}{c|c|c}
\text{Class} & \text{Outermost pair} & \text{Other pairs}\\
\hline
L & 1,2,3,4 & 0,1,2,3\\
P & 9 & 9\\
H & 10,11,12,13 & 10,11,12,13
\end{array}
\]

The central entry stays fixed. Every grid choice is a legal decimal row.

**Theorem.** Assume (1). Suppose there is a width \(w_*\ge4\) such that for every \(t\) and every group of width at least \(w_*\), whenever \(S_t\) meets the group it contains at least one grid member of that group. Then every \(S_t\) is empty.

**Proof.** If a member exists, follow its actual orbit until the width is at least \(w_*\). This is possible because \(T(x)>x\) for positive integers. At that time choose a grid member of the same group belonging to \(S_t\). Apply one addition and choose a grid member of the resulting group in \(S_{t+1}\). Continue. The width never decreases. The choices preserve the classes, the center at odd width and membership at the current time. They need not produce the orbit of one integer. This use of (1) is legitimate because the propagation condition holds for every member.

### The exterior eventually stays low

If the outer class is \(P\), the next outer sum is 18 on a stay and 10 on a growth. Both are in \(H\).

If it is \(H\), the grid value is between 10 and 13. The addition grows and the next outer sum lies between 1 and 4. The new second sum combines the low digit \((p_1+1)\bmod 10\) with the old leading column's digit \(p_0+c_{w-1}-10\). Both digits are at most 4, since \(p_1\) is an ordinary pair at these widths. Thus both new exterior classes are \(L\).

If the first two classes are \(L,L\), each subsequent grid addition is a stay and the two classes remain \(L,L\). Indeed the second pair resets the inward contribution to the leading column, so the outer sum becomes \(2p_0\le8\). The second pair emits two digits of at most 4. Therefore either the outer class is always \(L\), or after encountering \(P\) or \(H\) it becomes permanently \(L\). In either case there is a tail consisting entirely of stays with low exterior.

### The interior clears in that tail

Count time from the beginning of the tail. On a stay, every noncentral reset other than the outer pair emits two digits of at most 4, so its next class is \(L\). Once low it remains low under the grid choices.

A maximal run of 9s sits between two resets. Throughout that run the two incoming bits are the high flags of the two flanks, by reflection and transmission through 9s. Each 9 emits either 9 or 0 on either side. Consequently the whole run evolves according to
\[
 (L,L)\mapsto18,\qquad (H,H)\mapsto0,\qquad
 (L,H),(H,L)\mapsto9.
\]
The central entry at odd width is even and cannot be 9. No new internal run can form. Every run whose two flanks are noncentral has disappeared by time two, since both flanks are low by time one. Its positions are low by time three. This also covers a run crossing the midpoint at even width.

At odd width consider a surviving run touching the center. From time one its exterior flank is low, so the bit entering the center through the run is zero. As long as the run persists the exact central sum evolves as
\[
                         u\longmapsto 2(u\bmod10).
\]
Every even sum reaches \(L\) within three such updates, as can be seen from \(10\mapsto0\), \(14\mapsto8\) and \(18\mapsto16\mapsto12\mapsto4\). Once the center is low, the adjacent run becomes high and then low. Thus all noncentral positions are permanently low by time six. The center then receives zero on every stay, so it becomes low within three further steps.

A free row has been reached among the chosen members, contradicting (1). \(\square\)

## Consequences for tensor observables

**Carry matrices.** For the two-state matrices
\[
 (E_s(z))_{a,c}=[c=\lfloor(s+a)/10\rfloor]\,z^c,\qquad a,c\in\{0,1\},
\]
the entire matrix depends only on the class of \(s\). So do the two directed carry histories. Any membership test determined by these data, the time, width and exact center satisfies the grid hypothesis. This includes arbitrary ordered products, tensor powers and coefficients of the generating function. Singular reset matrices are necessary in the setting of the [invertible zero-letter obstruction](TENSOR_TRANSFER.md), but these reset matrices alone cannot provide the desired certificate.

**Linear span.** Let \(\phi_t(p)\) be vector features, and suppose for every group the span of the grid values contains all feature vectors in the group. If \(B\phi_t\) vanishes on the grid, it vanishes throughout the group. The theorem therefore excludes (1) for nonvanishing of a linear readout, including a positive semidefinite quadratic form \(\phi_t^\top Q\phi_t\) since its zero set is the kernel of \(Q^{1/2}\). The readout may depend on the group. For a tensor product representation, a sufficient condition for this span inclusion is that each local matrix on each class lie in the span of the corresponding grid matrices, with the rest of the contraction fixed. Multilinearity then gives the inclusion.

**Cubic dependence.** In a fixed group allow each component of a vector readout to be a real polynomial of degree at most three *separately* in each of the independent folded pair sums. There is no bound on total degree, interaction distance or the number of components. Lagrange interpolation in each variable expresses the readout as a linear combination of grid values, since every varying coordinate has four available nodes. The result applies to arbitrary dependence on the threshold word, class-dependent coefficients, time, width and exact center.

In particular every emitted digit is affine in its raw pair sum once the threshold word is fixed. A product using both emitted digits of a pair can be quadratic in that pair. The degree bound is checked after identifying reflected variables. An exact indicator of an emitted digit need not be cubic.

## Which information to add

On an interior high letter the first univariate polynomial degree admitting a nonzero term invisible on the grid is four. One such term is
\[
                       (s-10)(s-11)(s-12)(s-13).
\]
It separates the high sums beginning at 14 from the four grid values. This provides a reason to retain information about the emitted digit beyond its carry class and low moments. I would test whether a proposed readout actually leaves the grid span before trying to propagate it. Escaping the span obstruction does not establish propagation.

The proof does not show that an actual orbit terminates. It also does not exclude signed threshold tests when linear interpolation can change the sign, or predicates restricted by independently proved ancestry conditions that invalidate the grid hypothesis.
