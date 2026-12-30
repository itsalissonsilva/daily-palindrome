# Reversal and decimal normalization

16 December 2026 · [Working plan](LYCHREL_PLAN.md) · [Earlier literature review](LYCHREL_LITERATURE.md)

**The question for 196 remains open.** The useful common object is the choice of a canonical decimal representative. Reversal acts linearly on a digit polynomial of fixed width. Decimal addition is linear on its value at 10. The choice of digits connecting the two operations is nonlinear. Below, a single identity over the entire infinite orbit ties together the project's arithmetic, Fourier and backward calculations. These are mathematical deductions, without a claim of priority or a new Lean verification.

## 1. The two operations

Write \(n_t=T^t(196)\), \(T(n)=n+\operatorname{rev}(n)\), and \(w_t\) for the decimal width. Continue the dynamics indefinitely even in the hypothetical event of a hit. The same setup applies to any positive seed. Put

\[
 D_t(z)=\sum_{i=0}^{w_t-1} d_{t,i}z^i,\qquad
 J_wD(z)=z^{w-1}D(1/z),\qquad P_t=(1+J_{w_t})D_t .
\]

The digits start at the units position. At a fixed width \(J_w^2=1\), so \((1+J_w)/2\) is projection onto the reflection-symmetric subspace. This explains why different digit splittings with the same \(P_t\) have identical futures after one step. The projection discards the antisymmetric part completely.

Write \(N(A)\) for the ordinary decimal digit polynomial of \(A(10)\) when this is a positive integer. Then

\[
 D_{t+1}=N(P_t),\qquad
 P_{t+1}=(1+J_{w_{t+1}})N(P_t).
\]

Symmetrization produces a palindrome in the coefficient space every time. The question is when it survives the choice of canonical digits. Normalization changes the coefficients by multiples of \(z-10\), which reversal converts into multiples of \(1-10z\) up to a power of \(z\). This is the structural source of asymmetry.

The [decimal criterion](../formal/Continuum/Criterion.lean) handles the quantifier precisely. A row with coefficients at most 9, called F, produces a palindrome. A palindrome produced with overflow is itself F. Thus excluding positive-time palindrome hits from 196 is equivalent to excluding F at every time starting at zero. We do not need a separate asymptotic argument for overflow.

## 2. Arithmetic geometry explains the number 99

Work in \(R=\mathbb Z[z,z^{-1}]\), with the involution \(z\mapsto z^{-1}\). The two ideals \(I=(z-10)\) and \(J=(10z-1)\) are exchanged. There are two distinct constructions.

**Collapse both relations.** The largest ring quotient in which the decimal carry relation vanishes and inversion descends is

\[
 R/(I+J)\cong\mathbb Z/99\mathbb Z .
\]

Indeed \(10(z-10)-(10z-1)=-99\). Conversely setting \(z=10\) modulo 99 respects both equations, and 10 is a unit there. Any inversion-stable ideal containing \(I\) contains \(J\). This is a universal statement for this category of ring quotients. It does not constrain all nonlinear invariants, all finite machines or all modular calculations with extra variables.

**Keep both evaluations.** The map \(A\mapsto(A(10),A(1/10))\) has image

\[
 R/(I\cap J)\ \cong\
 \{(u,v)\in \mathbb Z[1/10]^2 : u\equiv v\pmod {99}\}.
\]

The kernel is immediate. For surjectivity choose separate lifts of the two desired coordinates. Their difference belongs to \(I+J\), so one can adjust them by their respective ideals to a common lift. This is the affine [union and intersection exact sequence](https://stacks.math.columbia.edu/tag/0C4J). Geometrically the two sections meet over the primes 3 and 11, with the factor \(3^2\) retained. In base \(b\) the same calculation gives \(b^2-1\).

Ordinary decimal words occupy a special subset of this space. Their first coordinate determines the second by digit expansion. For the seed the coordinates of \(D_0\) are \(196\) and \(6.91\). The full reflected integer is \(10^2\cdot6.91=691\). Erasing the difference between the two evaluations loses the very operation that can break a palindrome. Keeping both gives a natural ambient space, while membership in the canonical decimal subset still needs to be understood.

On the underlying number line, no rational function over the rationals gives \(T\) on all positive integers. It would agree with \(n+1\) at every power of ten and hence identically, which fails at 2. A more elaborate algebraic realization is not excluded. An application of [Bell, Ghioca and Tucker](https://arxiv.org/abs/0808.3266) would first need an appropriate algebraic map and target, and a conclusion allowing finitely many isolated hits would still need strengthening.

## 3. The entire orbit as a convergent expansion

Let \(g_t=w_{t+1}-w_t\in\{0,1\}\). Write \(C_t(z)=\sum_{i=0}^{w_t-1}c_{i+1}z^i\) for the actual outgoing decimal carries, including the final one. The digit equations give

\[
 D_{t+1}=P_t-(10-z)C_t.
\]

Define

\[
 E_t(z)=(10-z)C_t(z)+(10-z^{-1})z^{w_{t+1}-1}C_t(1/z).
\]

Use the **new** width in the reflection. The displayed expression is a polynomial, since any possible negative power disappears by the final carry convention. Symmetry of \(P_t\) at the old width gives

\[
 P_{t+1}=(1+z^{g_t})P_t-E_t. \tag{1}
\]

For \(G_t=w_t-w_0\) growths and \(S_t=t-G_t\) stays let \(M_t(z)=2^{S_t}(1+z)^{G_t}\). In particular \(M_0=1\). Dividing (1) by \(M_{t+1}\) gives

\[
 \frac{P_t}{M_t}-\frac{P_{t+1}}{M_{t+1}}=\frac{E_t}{M_{t+1}} . \tag{2}
\]

**Infinite-orbit identity.** For every positive real \(z\),

\[
 \boxed{\quad 7+18z+7z^2 =
 \sum_{t\ge0}\frac{E_t(z)}{2^{S_{t+1}}(1+z)^{G_{t+1}}}\quad} \tag{3}
\]

with the left side replaced by \(P_0\) for another seed. On the whole interval \(1/10\le z\le10\) every summand is nonnegative. A summand vanishes at any one point of this interval exactly when it vanishes identically, exactly when that time is F.

**Proof.** For fixed positive \(z\), put \(r=\max(1,z)\). Using \(0\le p_i\le18\),

\[
 0\le P_t(z)/M_t(z)
 \le18w_t\,r^{w_0-1}2^{-S_t}\left(\frac r{1+z}\right)^{G_t}.
\]

Both exponential bases are strictly below 1, \(S_t+G_t=t\), and \(w_t\le w_0+t\). The remainder tends to zero. Telescoping (2) proves the formula. The same estimate gives absolute convergence by taking differences. On the stated interval both coefficients multiplying the carry evaluations in \(E_t\) are nonnegative, and at least one is strictly positive. A nonzero polynomial of carry bits is positive at every positive argument. This proves the assertion about zeros, including the endpoints.

**What this changes.** The [finite ordered lift](ORDERED_ANCESTRY.md) is the partial-sum identity with the denominator cleared, with the opposite sign convention for the correction. The factors 2 and \(1+z\) express how unnormalized symmetric data spread. The normalized orbit is a decreasing family of functions on the positive interval. Persistence for 196 is strict decrease at every time. Formula (3) fixes the total decrease and does not imply strictness at each time.

### Three views of the same equality

* At \(z=1\), if \(K_t=C_t(1)\) counts carries and \(s(n)\) is the decimal digit sum, then \(s(n_{t+1})=2s(n_t)-9K_t\). In particular \(\sum_{t\ge0} K_t/2^{t+1}=16/9\). This is a redundant expansion. Its total alone cannot determine which coefficients are zero.
* At \(z=10\), \(P_t(10)=n_{t+1}\). Write \(B_t=10^{w_t-1}C_t(1/10)\). Then \(E_t(10)=99\cdot10^{g_t-1}B_t\), recovering the [exact arithmetic cost](../formal/Continuum/ReverseCost.lean). In particular \(887=\sum_{t\ge0}99\cdot10^{g_t-1}B_t/(2^{S_{t+1}}11^{G_{t+1}})\).
* On the unit circle the finite identity (1) remains valid. Parseval measures the squared norm of \(P_t\). The [Fourier inequality](ENERGY_PERSISTENCE.md) \(Q>9S\), where \(S=P_t(1)\) and \(Q=\sum p_i^2\), is sufficient for a nonzero correction. It loses phase and asks for more than nonvanishing. Positivity of the real expansion does not transfer to arbitrary complex frequencies.

### A seed-specific analytic consequence

The [proved speed inequality](../formal/Continuum/OrderedSpeed.lean) gives \(S_t\ge G_t-2\) for 196 once \(t\ge7\). Consequently (3) holds with absolute, locally uniform convergence on the complex domain

\[
 2|1+z|>\max(1,|z|).
\]

Indeed the absolute remainder is bounded on compact subsets by a constant times \(w_t\,2^{-(S_t-G_t)}[r/(2|1+z|)]^{G_t}\), with \(r=\max(1,|z|)\). Since \(S_t-G_t\ge-2\) and \((S_t-G_t)+2G_t=t\), this decays exponentially up to the linear factor. At \(z=0\) use polynomial evaluation. Taking differences gives the same convergence for the series.

Both roots \((-9\pm4\sqrt2)/7\) of the seed polynomial lie inside this domain. The smaller absolute value is less than \(1/2\) and the two are reciprocal. Hence the entire correction series cancels exactly there. The two identities are related by reflection. This is a signed cancellation, with no inference that any individual term is forced. It illustrates how the seed enters beyond its residue and digit sum.

## 4. Which related mathematics adds information?

**Digit costs and convexity.** For nonnegative weights \(a_i\) define \(L_a(n)=\sum_i a_i d_i(n)\). Such a cost is subadditive on positive integers exactly when \(a_{i+1}\le10a_i\) for all \(i\). Necessity follows by adding \(9\cdot10^i\) and \(10^i\). Sufficiency follows from the identity

\[
 L_a(n)+L_a(m)-L_a(n+m)=\sum_i(10a_i-a_{i+1})c_{i+1}.
\]

With strict inequalities every such cost has exactly the same equality cases. All costs in this class are built from residues and ordinary value. In fact \(b_i=a_i/10^i\) decreases to some \(b_\infty\), and summing its successive differences gives

\[
 L_a(n)=b_\infty n+\sum_{k\ge1}(b_{k-1}-b_k)(n\bmod 10^k).
\]

This classifies what changing a linear digit weight can achieve. The principal difficulty is strictness on repeated symmetrization. Optimizing another weight at one step does not establish it.

In particular there is an exact minimum principle for reversal at **fixed width**. Let \(A\) be any nonnegative integral representation of \(n\) in \(w\) positions with \(n<10^w\), allowing coefficients above 9. Write \(A-N(A)=(10-z)C\) using the nonnegative carry counts from normalization. Then

\[
 (J_wA)(10)-(J_wN(A))(10)=99\cdot10^{w-2}C(1/10).
\]

This is strictly positive for a noncanonical representation. Thus canonical digits uniquely minimize the next reflected contribution at a common width. Comparing at different widths would silently change the reflection operator. Moreover a smaller integer need not have a smaller reversal, so the fixed-width argument does not order entire futures.

**Digital geometry and dynamics.** The pair \(x=n/10^w,\ y=\operatorname{rev}(n)/10^w=D_n(1/10)/10\) belongs to the classical [Hammersley construction](https://arxiv.org/abs/1507.01684). Under the spatial map \(B(x,y)=(\{10x\},\{10y\})\), F means that every iterate lies in \(x+y<1\). Indeed the iterates test the sums of the two residues modulo every power of ten, divided by that power. The terminating decimal convention fixes the boundary. This is a survivor set for a simple expanding map. The physical time step instead uses \(n'=10^w(x+y)\) and takes a fresh radical inverse. Confusing these two dynamics would turn a statement about a set of points into an unsupported assertion about one trajectory.

**Cyclotomic arithmetic.** In the Gaussian binomial \({n+m\brack n}_q\) the exponent of \(\Phi_{10^k}(q)\) is
\(\lfloor(n+m)/10^k\rfloor-\lfloor n/10^k\rfloor-\lfloor m/10^k\rfloor\).
This follows by factoring each \(1-q^j\) in the factorial quotient, as in [Knuth and Wilf](https://www2.math.upenn.edu/~wilf/website/dm36.pdf). It is exactly the carry into position \(k\). With \(m=\operatorname{rev}(n)\) the decimal factors record the same information as \(C_t\). Applying ordinary prime-base Kummer theory directly at the composite base 10 would be unjustified. A divisibility theorem about the entire sequence of Gaussian binomials would add information. The dictionary alone supplies none.

**Probability and entropy.** The [independent work](agent_results/2026-12-15_2207_settle-196/HANDOFF.md) sharply restricts the population of possible endpoints. [Random carry chains](https://arxiv.org/abs/0806.3583) concern random operands. Neither gives an all-time statement about one prescribed integer. Even a theorem allowing only finitely many exceptions needs a way to exclude a single exception.

## 5. Research decision

Keep the object fixed. Study the map \(P\mapsto (1+J)N(P)\) and its global expansion (3). The research question is whether **canonical decimal normalization imposes a rigidity on the entire expansion that is absent from its separate scalar evaluations**. An isolated missing summand is the precise event to exclude. The canonical constraint is that \(P_t-(10-z)C_t\) has decimal coefficients and the correct leading term at every time. Dropping it changes the problem.

The next theoretical task is to determine which global properties of that expansion genuinely use this constraint. One concrete question is whether the canonical choice can be characterized by a variational principle across time. At a single time it minimizes every strict digit cost among nonnegative integral representations of the same integer, since a carry strictly decreases cost and terminates. A proof across time must account for the fact that changing a representative changes its reversal and therefore future values. The single-time minimum cannot be iterated as if future constraints were fixed. No such global variational theorem is claimed.

This replaces the previous proposal to search transition graphs or classify complementary intervals. No wider search, larger finite prefix, new threshold or inventory of exceptional shapes is a milestone here. A proof for another seed would establish decimal existence. The specific assertion for 196 still needs the seed \(7+18z+7z^2\) and all positive times.
