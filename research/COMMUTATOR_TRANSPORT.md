# Which matrix products can separate the two exchanges?

[Order-two substitution path](ORDER_TWO_THRESHOLD.md) · [Integer replay](commutator_transport.py) · [Matrix constraints](ORDERED_MATRICES.md)

The order-two path reaches an input at time 95 by changing representatives three times. For an arbitrary matrix score, a substitute can have a different sign even when the complete order-two counts agree. I obtain a disjunction for every such score through 196, and a necessary and sufficient condition on the matrices for satisfying the finite system of comparisons and actual additions used here.

## The finite system

Write \(w(p)\) for the complete seven-field word of an input, \(M(w)\) for the product of its real event matrices in reading order, and \(\nu(w)\) for its histogram. My predicate accepts when
\[
                H(w)=\phi(M(w))-\theta(\nu(w))>0,
\]
where \(\phi\) is a fixed linear functional and \(\theta\) is arbitrary. A single pair of boundary vectors gives \(\phi(Z)=\ell Zr\). The necessary conditions below still hold if the threshold also depends on time and the formula for acceptance is imposed only on \(S_{10}\). I require acceptance at 196, rejection of free inputs and preservation under every actual addition \(F\).

I use the [three substitutions and two controls](ORDER_TWO_THRESHOLD.md#three-substitutions-and-two-controls). The [checker](commutator_transport.py) follows four trajectories, one from 196 and the others from the three substitutes starting at times 40, 83 and 86, each continued by ordinary additions through time 113. It also follows the controls at times 30 and 95 to their first free inputs ten and eighteen steps later. These give 277 records and 271 actual addition edges. The only repeated histogram classes, even without recording the time, are the following five pairs.

| Time | First input | Second input |
| :--- | :--- | :--- |
| 30 | Actual orbit | Terminating control |
| 40 | Actual orbit | First substitute |
| 83 | Continuation of first substitute | Second substitute |
| 86 | Continuation of second substitute | Third substitute |
| 95 | Continuation of third substitute | Terminating control |

There are 272 distinct histograms. In the finite system I require the initial condition, safety and the 271 implications on these actual edges. The substitutions are comparisons of scores. No implication across a substitution is assumed.

## What the commutator must do

Put \(X=(0,0,0,0,0,1,0)\), \(Y=(0,0,0,0,0,3,0)\) and \(C=[M_X,M_Y]\). For the two control comparisons factor the words at the adjacent exchange, writing \(P_t,Q_t\) for the matrix products before and after it. Define
\[
                  D=P_{30} C Q_{30},\qquad E=P_{95} C Q_{95}.
\]
Both matrices are oriented as \(XY-YX\), so the two incoming products minus their controls are \(D\) and \(-E\).

For the three substitutions let \(J_t\) be the incoming product minus the proposed replacement. In each case the local words are \(AB\,T\,BA\) and \(BA\,T\,AB\). Here \(A,B\) denote matrices of stay loops, with equal low and high carry bits as indicated. \(T\) is the intervening product, possibly the identity.

| Time | Carry bit | Sums of \(A,B\) | Sums in \(T\) |
| :--- | :--- | :--- | :--- |
| 40 | 0 | 9, 6 | Empty |
| 83 | 0 | 4, 8 | Empty |
| 86 | 1 | 12, 10 | 9, 10, 11 |

With \(C_t=[A,B]\), the exact matrix difference is
\[
           J_t=P_t\big(C_t TBA-BA T C_t\big)Q_t.
\]
At the first two substitutions the expression in parentheses is \([C_t,BA]\). At the third the intervening product matters.

**Necessary condition.** Every successful score satisfies
\[
 \boxed{\phi(D)>0,\qquad
       \max\{\phi(J_{40}),\phi(J_{83}),\phi(J_{86}),-\phi(E)\}>0.}
\]
Indeed the orbit input at time 30 must beat the terminating control. If every jump difference is nonpositive, the substitute scores at least as highly as the incoming word whenever that comparison is reached. Induction using only actual additions then forces acceptance at time 95 along the third trajectory, where the other control forces \(\phi(E)<0\). Equivalently, if that context cannot reverse the sign, some reached substitute must be rejected and its jump difference must be strictly positive. All compared rows belong to \(S_{10}\).

## An exact criterion on the matrix table

With a free histogram threshold the finite system is feasible if and only if
\[
 D\ne0,\qquad
 \{J_{40},J_{83},J_{86},-E\}\not\subseteq
                       \{-aD\mid a\ge0\}.
\]
This criterion works even for a single real boundary row and column.

Necessity follows from the disjunction. For sufficiency, first choose \(B_*\) outside the indicated ray. There are a row \(\ell\) and column \(r\) satisfying
\[
                      \ell Dr>0,\qquad\ell B_*r>0 .
\]
To prove this, suppose no such pair exists. For every \(r\) with \(Dr\ne0\), the vector \(B_*r\) must be a nonpositive multiple of \(Dr\), since otherwise a linear functional would be positive on both. If \(D\) has rank at least two, compare two independent images and their sum. Their multipliers are equal, and any further nonzero image is independent of at least one of the two. Adding a kernel vector to a vector with nonzero image then shows \(B_*\) vanishes on the kernel. Thus \(B_*=-aD\) for \(a\ge0\). For rank one, write \(D=uv^\top\). The image of \(B_*\) is contained in the line of \(u\) by continuity, so \(B_*=uw^\top\). The two linear forms \(v^\top,w^\top\) must have opposite weak signs on all vectors. This again gives \(B_*=-aD\), a contradiction.

If \(B_*=-E\), accept all four main trajectories and reject the two control tails. If \(B_*=J_t\), accept the original trajectory and the trajectories started by substitutions strictly before \(t\), rejecting the remaining trajectories and both control tails. These assignments respect all actual edges. Only the time-30 class and the chosen comparison contain both decisions. The two strict inequalities suffice to choose thresholds for them, and every other class needs just a threshold on one side of all its scores. This proves the criterion for the finite system. Extra conditions such as a single constant threshold can impose further constraints.

## Consequences for the algebra

Let \(\mathcal A\) be the real unital algebra generated by the event matrices and \(I\) its two-sided ideal generated by all commutators. The subspace
\[
                   K=[\mathcal A,I]+I^2
\]
is a two-sided ideal. For example \(a[x,y]=[x,ay]+[a,x]y\) for \(y\in I\), and the right multiplication identity follows in the same way. Each \(J_t\) lies in \(K\), since
\[
       C_t TBA-BA T C_t=[C_t,TBA]+[T,BA]C_t .
\]
Consequently a readout annihilating \(K\) has to reverse the sign of \(C\) between the two contexts. In the quotient by \(K\), the image of \(I\) is central with square zero. Even there the product of the surrounding letters can act differently on the image of \(C\). A one-dimensional image on which all these letters act by nonnegative scalars cannot reverse the sign, and hence cannot support the required score.

More explicitly, suppose \(I\) itself is spanned by \(U\ne0\) and left and right multiplication act by positive characters \(\alpha,\beta\), so \(aU=\alpha(a)U\) and \(Ua=\beta(a)U\) on products of event matrices. Write \(C=cU\), \(C_t=c_tU\). Then
\[
 \begin{aligned}
       D&=\alpha(P_{30})\beta(Q_{30})cU,\\
       J_t&=\alpha(P_t)\beta(Q_t)c_t
                  \big(\beta(TBA)-\alpha(BAT)\big)U .
 \end{aligned}
\]
Here \(E\) is always a positive multiple of \(D\) if \(c\ne0\). Thus the exact finite criterion reduces to
\[
        c\ne0,\qquad c\,c_t\big(\beta(TBA)-\alpha(BAT)\big)>0
                     \quad\text{for at least one substitution}.
\]
This applies in particular to real two-dimensional upper triangular generators with positive diagonals and a nonzero commutator, with \(\alpha,\beta\) the two diagonal entries.

## Two small tables

Use the upper-right entry as readout and set \(A=I_2+E_{12}\), \(B=\operatorname{diag}(1,2)\). Start with \(M_X=A,M_Y=B\), assigning identity to all unlisted letters.

* Also assign \(A,B\) to the respective zero-carry loops 9 and 6. The five score differences in table order are \((1,2,0,0,-1)\). The first substitution can be rejected. The time-95 comparison would have the wrong sign if that branch were forced.
* Instead give the initial event \((1,0,0,0,0,1,0)\) the matrix \(\operatorname{diag}(-1,1)\). It occurs at time 95 and is absent at time 30. The five differences are \((1,0,0,0,1)\). This table accepts the substitutes in the finite assignment and reverses the commutator through the prefix.

The verifier chooses a threshold separately for each histogram and verifies the implications for both tables. Scalar products commute, so dimension two is minimal for this finite problem with histogram thresholds.

## A constant threshold on the finite system

I also obtained a four-dimensional score with a single threshold. Let \(M_e\) be the second table and \(a_e\) the 69 nonzero integer weights in the [checker](commutator_transport.py), with every omitted weight zero. Set
\[
 B_e=M_e\oplus\begin{pmatrix}1&a_e\\0&1\end{pmatrix},\qquad
 H(w)=(4,0,1,0)\ B(w)\ (0,1,2,1)^\top
       =4M(w)_{12}+2+\sum_{e\in w}a_e .
\]
I fitted the linear part by minimizing the sum of absolute coefficients subject to unit signed margins, then scaled and rounded the coefficients to integers. Direct integer evaluation gives a minimum signed margin of one on all 277 records, accepting the four main trajectories and rejecting the two control tails. This supplies a finite witness using a fixed matrix product and no histogram lookup.

The score fails two independent checks outside that system. It gives 8 on the [time-19 control](EVENT_HISTOGRAM.md) \(35232223253\), which first becomes free after twelve additions. It gives 17 on \(1000206827388999999095750\), which first becomes free after 292 additions. The verifier checks both delays. Thus even requiring survival through ten inputs before testing this score leaves false positives. The comparison criterion is a necessary test for a global witness, and the constant-threshold example shows why further actual contexts are needed.

Run `python -B -m research.commutator_transport` from the project root.
