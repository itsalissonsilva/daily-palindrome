# Growth of the spatial rank of the endpoint graph

[Endpoint contraction](temporal_rank.py) · [Transfer inequality](TENSOR_TRANSFER.md) · [Alternating exteriors](DECIMAL_CONSTRUCTION.md)

I considered the rank needed to recognize a complete input and its exact output after \(t\) decimal additions. The distinction from the rank of a single observable matters here. A proof of survival could use just one observable even when the ranks of the endpoint graphs grow without bound.

## Encoding and bounds

Let \(p_i\) be the sum of opposite digits, starting at the units and leading digits. A folded row records the first \(\lfloor w/2\rfloor\) sums and an end \(e\), either the even end or a single central digit. For the graph of the row map \(F^t\), read the paired letters \((p_i,q_i)\) up to the end of the input pairs. The terminal column specifies the input end \(e\), all surplus output pairs \(z\), and the output end \(e'\). This accounts for every digit of both rows, including when the number of pairs changes.

The full graph accepts legal inputs with \(q=F^t(p)\). The killed graph additionally requires that the input rows at times \(0,\ldots,t-1\) each have some sum at least 10. Let \(r_t\) be the rank over \(\mathbb Q\) of the matrix with paired prefixes as rows and paired continuations followed by a terminal column as columns. Each entry is the acceptance indicator. Use the same convention throughout for either graph.

For every \(t\ge1\), I obtain

\[
 \left\lfloor t/5\right\rfloor+1\ \le\ r_t
 \le\ 1+21(1+22/\lambda)\lambda^t,
 \qquad
 \lambda=\begin{cases}
 13 & \text{full},\\
 15 & \text{killed}.
 \end{cases}
\]

The [existing finite-duration alternating construction](DECIMAL_CONSTRUCTION.md#2-a-family-with-a-uniform-proof-for-every-duration) improves the lower bound to \(\lceil t/2\rceil+1\) for both graphs. The lower bounds apply over any field. The exponential rate \(\lim_{t\to\infty}r_t^{1/t}\) exists. The subsequent [translation construction](TEMPORAL_GROWTH.md) proves it is at least \(\sqrt{\rho}>1\), where \(\rho^8=\rho^7+1\) and \(\rho>1\).

## Lower bound from one localized input

A growth G adds a new digit. A stay S preserves width. The interior of a long zero interval remains zero except for a possible loss of one site at either end per addition. On S a site with both neighbors zero receives zero carry from both directions. On G an output sum with two adjacent zero inputs is zero since each of those inputs resets the carry into the other in the two scans. Thus sufficiently wide zero intervals isolate parts of a row for \(t\) steps. In particular the exterior determines the common growth schedule if it is separated from all variable positions by such an interval.

Place a single positive sum in a long interval of zeros in the first half and reflect it, as one must for any genuine decimal row. Consider the part arising from this one insertion while it is isolated from both the exterior and the center. Write \(k\) for its rightmost nonzero site, toward the center. There are at least two zeros following it. Let \(c_{k+1}\) denote the outgoing low carry from site \(k\).

* On G the sum at \(k+1\) is \(c_{k+1}+(p_k\bmod 10)\). This is positive since \(p_k>0\) and \(p_k=10\) forces a carry. No farther site in the gap becomes nonzero.
* On S the sum at \(k+1\) is \(c_{k+1}\). If this vanishes, the low digit at \(k\) is \(p_k+c_k>0\), so that site remains nonzero.

The edge therefore advances exactly one site at each growth and zero or one site at each stay. The update within the gap is translation invariant for a prescribed schedule because a zero resets each incoming carry independently of everything farther away. Translating the insertion translates its entire output there. In particular the final displacement \(D\) is common to all insertion positions and satisfies \(g\le D\le t\), where \(g\) counts growths.

Here are explicit margins for this argument. Start the first half with a fixed exterior of length \(a\), take a cut before position \(c=a+4t+4\), and take the initial half-length \(m=c+3t+3\) with an even end. Positions start at zero. Fill the remaining sites by zero except for the chosen insertion at \(j\in[c-t,c-1]\). The initial zero gap between that site and the exterior has length at least \(3t+4\), and the initial gap between it and the center has length at least \(3t+3\). Losing one site at each side per step still leaves the required zeros. The control with no insertion has the same schedule.

Take a guaranteed lower bound \(M\le g\), use the \(M\) positions \(j=c-M,\ldots,c-1\) and include the control. All input suffixes from the cut are identical. The corresponding output suffixes are distinct since the last nonzero positions \(j+D\) lie at or beyond \(c\) and still before the original center. The control suffix is all zero. Each input prefix combined with its own output prefix and terminal continuation is accepted, assuming the exterior protects these \(t\) steps. Crossing with a different continuation gives the identical input and a different output, which is impossible by determinism. The resulting identity minor has size \(M+1\).

### A protected exterior

For a self-contained bound take \(2t+1\) copies of 2 followed by \(2t+1\) copies of 16. A block of a constant sum \(b\ne9\) retains, after deleting one site at each end, the common successor
\[
                  2\big((b\bmod10)+[b\ge10]\big)
\]
on either branch. Both incoming bits at the paired sites are fixed by resets. The two blocks follow the cycle \(2,4,8,16,14,10\) three places apart, so one of them remains high at each required input time. Their lengths suffice through time \(t\). At most four consecutive stays are possible since a stay has outer sum at most 9 and at least doubles it. Thus \(M=\lfloor t/5\rfloor\) works. This proves unbounded rank without any computation.

For the improvement take the exterior \(D_b\) of the linked alternating construction with \(b=\lceil t/80\rceil\). The earlier result gives \(80b\) alternating additions beginning with G for every symmetric middle. Every addition in that interval avoids a palindrome, so every input is nonfree. The zero gaps and variable positions above are allowed middles, giving \(M=\lceil t/2\rceil\). This second bound uses the earlier exterior calculation. In both arguments the initial width is allowed to grow with \(t\).

## Upper bound from the weighted schedule graph

I use a separate contraction for each legal schedule. The one-addition state counts below apply **after** the first pair. Keep the low incoming carry, the high outgoing carry, and, on G, the pending digit produced by the previous high column. The high input is summed over both choices subject to its required output bit. On S four carry pairs suffice. In the killed graph subtract the free-input path, which doubles every pair sum without any carry and has an independent center test. Its one additional state is needed only on S. Write \(b=4\) for the full graph and \(b=5\) for the killed graph.

On G, after a 9, the pending digit is 9 or 0 according to the new high bit, so the two bits describe four possibilities. After a reset \(s\ne9\), the low outgoing bit is \([s\ge10]\) and the new high bit can be 0 or 1. Both choices emit the same current pair sum on G, and their pending digits are \(s\bmod10\) and \(s\bmod10+1\). Retain their sum as one vector. There are \(2\cdot9=18\) such vectors, hence 22 in all. These are the states implemented in the endpoint contraction.

For a schedule with \(g\) growths the dimension after a nonempty prefix is at most \(22^g b^{t-g}\), since composing layers contracts each shared intermediate letter. The terminal columns consume all residual intermediate pairs and check the ends in order. All schedules share a single start, which also handles inputs with no pairs. The dimension is thus bounded by one plus the sum of these weights over feasible schedules.

To bound the sum, follow only the outer sum \(i\). Every trajectory with nonempty input half projects to a path in the following graph, using edge weights 22 for G and \(b\) for S.

\[
\begin{array}{c|c|c}
 i & \text{S destinations} & \text{G destinations}\\
\hline
 1,\ldots,8 & 2i,\ 2i+1 & \varnothing\\
 9 & 18 & 10\\
 10,\ldots,18 & \varnothing & i-9
\end{array}
\]

The graph can overcount schedules, which is harmless for the upper bound. Write \(A\) for its weighted adjacency matrix with sources on the row axis. For \((b,\lambda)=(4,13)\) or \((5,15)\), set
\[
 (v_1,\ldots,v_9)=(10,15,15,30,14,24,20,22,60),
 \qquad v_{i+9}=22v_i/\lambda \quad (1\le i\le9).
\]

Then \(Av\le\lambda v\). In the first four rows use \(b/\lambda\le1/3\). In rows five through eight use \(22b/\lambda^2\le88/169\). The last inequality at row nine reduces to \(60\lambda^2\ge60\cdot22b+10\cdot22^2\), and the remaining nine rows are equalities. Since \(v_i\ge10\) and the first nine entries sum to 210,

\[
          r_t\le1+\mathbf1^\top A^t\mathbf1
          \le1+21(1+22/\lambda)\lambda^t .
\]

This uses no estimate of the probabilities of the different schedules.

## The exponential rate

The Hankel rank is the minimum linear dimension of a representation with one matrix per paired letter and one vector per terminal column. Indeed, each such representation factors the Hankel matrix. Conversely take a basis of the span of its prefix rows. Appending a letter is linear on this span, since testing a continuation after that letter is already a continuation test on the original rows.

For durations \(t,u\), compose two such representations by summing the tensor products of their letter matrices over the common intermediate sum. At the terminal column, sum over the intermediate end and every possible intermediate surplus word \(d\). Its length cannot exceed the final surplus length because width never decreases. The first machine consumes \(d\) as part of its terminal column. The second machine reads the letters of \(d\) paired with the first \(|d|\) surplus output sums, then consumes the remainder and the end markers as its own terminal column. This finite sum defines a terminal vector on the tensor product.

Each accepted pair has one actual intermediate row. In the killed version the two consecutive nonfree intervals cover exactly the required input times. Thus \(r_{t+u}\le r_t r_u\) for both graphs. Subadditivity of \(\log r_t\) gives
\[
        \lim_{t\to\infty}r_t^{1/t}=\inf_{t\ge1}r_t^{1/t}.
\]
The identity minors prove that an exact representation of these endpoint graphs cannot use a common bounded dimension at every time. They put no such requirement on a survival certificate for a particular seed.
