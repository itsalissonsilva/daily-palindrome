# Universal termination and the timing of decimal carries

17 December 2026 · [Daily plan](LYCHREL_PLAN.md) · [Arithmetic controls](termination.py) · [Tests](../tests/test_termination.py)

**Open.** I tried to deduce a palindrome from the assumption that the initial decimal expansion is finite. I obtained two restrictions on possible proofs. Every positive seed has many carries on most short time intervals, even if it visits palindromes. Also, no sum of single-column costs with a finite correction can serve as a strict descent function. The arguments below are mathematical working proofs with executable controls. They have not been formalized in Lean.

## 1. The quantifier and the exact target

Iterate \(n_{t+1}=T(n_t)=n_t+\operatorname{rev}(n_t)\) from a positive integer. Continue after every hit. Write \(w_t\) for the width, \(d_i\) for digits starting at the units column, \(p_i=d_i+d_{w_t-1-i}\) for the **full** row of mirror sums and \(P_t(X)=\sum_i p_i X^i\). Let \(A_t\) count its positive coefficients and \(K_t\) count outgoing decimal carries, including overflow. A row is free when \(K_t=0\), equivalently \(\max_i p_i\le9\).

By the [decimal criterion](../formal/Continuum/Criterion.lean), a free row gives a palindrome at the next step. An overflow palindrome has a free row itself. In particular 29 goes to 121 with two carries. The following statements are equivalent.

1. Every positive decimal seed reaches a palindrome at a positive time.
2. Every positive seed visits palindromes infinitely often.
3. Every positive seed has infinitely many free rows.

For the first implication restart at any later integer. The two directions involving free rows follow from the criterion. In fact a **single** orbit with only finitely many free rows would refute universal termination, since one could take a seed after the final free row. This does not require ruling out an early hit from that orbit's original seed.

For a fixed time \(t\), split the outgoing carries of the next six additions by their input time \(t+j\), \(0\le j<6\). Escape requires all six time classes to be occupied in every such window. Section 4 bounds how many carries there are in total. Section 5 shows how an entire time class can disappear.

## 2. Palindromes with arbitrarily long delays before another hit

For any \(m\ge1\), put \(L=2m-1\). Superscripts on digits in this paragraph mean repetition. Ordinary addition gives
\[
 T(1^L4^L0^L)=1^L8^L1^L .
\]
This first positive hit is followed by at least \(m\) additions with no palindrome.

The palindrome has a block of sums 2 and a block of sums 16, each of length at least \(L\). Inside a constant block of sums \(a\ne9\) each outgoing carry is \([a\ge10]\). Away from its two ends the next mirror sums are therefore
\[
 f(a)=2(a\bmod10+[a\ge10]).
\]
For a stay, the two incoming bits are fixed by the two neighbors. For growth, the next pair uses two adjacent old positions whose carries toward one another are fixed. In either case a block on \([l,h]\) leaves the stated value on \([l+1,h-1]\). The two starting sums run around the same cycle three places apart,
\[
 2\to4\to8\to16\to14\to10\to2.
\]
At each of the first \(m\) inputs after the hit, both interiors still contain a position. One value belongs to \(\{10,14,16\}\). This excludes both the free route and the exceptional input alphabet \(\{0,11\}\). For \(m=1\) this reads \(140\to181\to362\).

The construction uses a different seed for each \(m\). It rules out a uniform bound on the time to the next palindrome, even starting at a palindrome obtained as a genuine first hit. It does not exclude a bound depending on width.

## 3. A limitation on descent using digit sums or energy

**Claim.** Suppose that on positive integers
\[
 V(n)=B(n)+\sum_i v(p_i(n))
\]
has real weights, is bounded below, and satisfies \(V(Tn)\le V(n)\) whenever \(Tn\) is not a palindrome. If \(B\) is bounded, then every \(v(a)=0\). If \(B\) has finite range, strict descent on every such step is impossible. The argument also works if the comparison is required only when both integers are nonpalindromes.

**Realizing local comparisons.** Each weight must be nonnegative, since arbitrarily long constant interiors are legal with a fixed positive outer sum. Repeat an interior word \(k\) times in one half, reflect the half, and put fixed guards between the repeats as a group and the physical boundaries. In [the controls](termination.py) the half is
\[
 (e,16,2,2)\ W^k\ (2,2),\qquad e=2\text{ for a stay},\quad e=12\text{ for growth}.
\]
Any such even-width symmetric row is realized by assigning the larger possible digit to the leading half. The input is nonpalindromic and the 16 excludes both routes to a palindrome. The guards have fixed size. In the periodic interior all the comparisons below have fixed incoming carries within a bounded distance because every repeated word contains a sum other than 9. The reflected half makes the same contribution. Divide the inequality by \(2k\) and let \(k\) tend to infinity. The resulting cost per output period cannot exceed the cost per input period.

**Equalities.** A homogeneous stay gives \(v(f(a))\le v(a)\) for \(a\ne9\). The six-cycle in section 2 therefore has one common cost \(h\). The following table lists the output sums of one period up to order. A row of the table is used only for the indicated type of addition.

| Input | Step | Output | Consequence |
| :- | :- | :- | :- |
| 0,2,0 | Growth | 2,2,0 | \(h\le v(0)\) |
| 2,10,2 | Stay | 5,0,5 | \(v(0)\le h\) since \(v(5)\ge v(10)=h\) |
| 2,6,2 | Growth | 4,8,8 | \(v(6)\ge h\) |
| 2,18,2 | Stay | 5,16,5 | \(v(18)\ge h\) |
| 2,9,2 | Stay | 4,18,4 | \(v(9)\ge h\) |

Every other homogeneous value reaches the six-cycle, the cycle \(6\leftrightarrow12\), or one of the separately treated values. Thus \(v(a)\ge h\) everywhere. To get the reverse inequalities, use the already equal letters \(0,2,4,8,10,14,16\). For an alternating pair of these letters \(a,b\), growth gives the constant sum \(u(a)+u(b)\), where \(u(a)=a\bmod10+[a\ge10]\). The available values of \(u\) are \(0,1,2,4,5,7,8\), whose pairwise sums cover 0 through 16. Hence every sum through 16 costs \(h\). The stay on \(2,9,2\) now forces \(v(18)=h\), and the stay on \(16,8,2\) gives \(12,17,5\), forcing \(v(17)=h\).

Finally \(V(n)=h\,w(n)+B(n)\). There are at most four consecutive stays, because at a stay the positive outer sum at least doubles and its input is at most 9. Section 2 gives arbitrarily long stretches of nonhits, even after omitting the first transition from a palindrome. Width increases without a uniform bound over these stretches, forcing \(h=0\). A finite-range correction cannot decrease strictly for an arbitrarily long time.

This covers any fixed linear combination of width, digit sum and the [Fourier energy](ENERGY_PERSISTENCE.md) \(\sum p_i^2\), and any fixed pointwise transform summed over the row. It does not cover nonlinear functions of totals, interactions between neighboring positions or a rank used only at selected returns. In particular it says nothing against the one-step sufficient test \(Q>9S\).

## 4. How often can a finite seed have little activity?

**Claim.** In any interval \(I\) of \(N\ge1\) consecutive input times, for every positive seed,
\[
 \sum_{t\in I}A_t^{-4}\le256 N^{4/5},\qquad
 \#\left\{t\in I:\sum_{j=0}^5 K_{t+j}\le M\right\}
 \le 256(10M)^4N^{4/5}. \tag{1}
\]
For fixed \(M\ge1\) the second count is even \(O_M((1+\log N)^{\lfloor\log_2(10M)\rfloor})\). The constants are uniform in the seed and the start of the interval. The power bound shows that for every \(0<\alpha<1/20\), the fraction of windows with at most \(N^\alpha\) carries tends to zero. I give the proof since the uniformity does not follow from a random-digit model.

### Motion of separated nonzero positions

Let \(H_r(t)\) denote the maximum number of occupied positions (positive sums) at pairwise distance at least \(r\). In particular \(H_1=A_t\).

At time \(t\), group the occupied sites into components by linking successive sites at distance at most \(2L+1\). For the next \(d\le L\) steps each component remains separated from the others. If its original extremes are \(a,b\), at time \(t+d\) its extreme descendants lie respectively in
\[
 [a-d,a]\quad\text{and}\quad [b+g,b+d],
\]
where \(g=w_{t+d}-w_t\ge\lfloor d/5\rfloor\). Interior positions may disappear.

To verify the assertion, a zero sum kills any incoming carry, so a stay can create occupied sites at most one position outside each end. At growth the sum at a new interior site \(i\) uses old positions \(i-1,i\). If both are zero the two digits vanish, since each adjacent zero supplies a zero carry to the other. The physical ends remain occupied. Thus support spreads by at most one on each side at every step. Different components still have extreme sites at distance at least four just before the last permissible step.

For the right endpoint \(b\) with a gap on its right, the reverse incoming bit from that gap is zero. At a stay, the digit from that side is \(p_b\bmod10\). If it vanishes, \(p_b=10\) and a carry into the next zero creates a 1. At growth, the new sum at \(b+1\) includes \(p_b\bmod10\) and the carry from \(b\) into that zero, so it is positive. At the physical right edge the new edge is positive directly. Reflection at the new width gives the left assertion. These arguments apply again to the extremes even if a component splits.

### Two times force a gain in separation count

For integer \(5r\le d\le L\), \(r\ge1\), I obtain
\[
 H_r(t)+H_r(t+d)\ \ge\ 3 H_{11L}(t). \tag{2}
\]
Around each member \(x\) of a maximizing \(11L\)-separated set, take the sites within distance \(5L\). These neighborhoods are at distance at least \(L\) from one another. If a neighborhood contains three \(r\)-separated sites, charge all three at time \(t\).

Otherwise the component of \(x\) lies within distance \(2L+2r\) of \(x\). Indeed, moving to the right in the component, the first point at distance at least \(r\) is at distance at most \(r-1+2L+1=2L+r\). If a second such jump of at least \(r\) from that point is possible, its first endpoint is at distance at most \(4L+2r\le5L\), giving a forbidden triple. The same reasoning holds on the left. Consequently both descendant extremes remain inside the neighborhood and are separated by at least \(g\ge r\). Charge \(x\) now and the two extremes later. The neighborhoods ensure the charges are compatible at each time. This proves (2).

### Summing over time

First let \(L=1024^j\) and suppose \(H_{11L}(t)\ge k>0\) throughout a block of \(L\) times. I claim
\[
 \sum A_t^{-4}\le L^{4/5} k^{-4}.
\]
For \(L=1\) this follows from \(A_t\ge H_{11}(t)\). Otherwise divide into 1,024 children of length \(s=L/1024\), and put \(r=11s\). By (2), two times with \(H_r<3k/2\) must differ by less than \(55s\). Hence at most 56 children contain any such time. In those children \(H_r\ge k\) still holds, and everywhere in each remaining child \(H_r\ge3k/2\). Induct on the children. The required numerical inequality is
\[
 \frac{56+968(2/3)^4}{1024}=\frac{2503}{10368}<\frac14=1024^{-1/5}.
\]
Use \(k=1\) and extend any interval to the next power of 1,024. This gives the factor \(1024^{4/5}=256\) in (1).

### From occupied sites to actual carries

A sharper local statement than a total digit-sum bound is
\[
 A_t\le10K_t+8K_{t+1}+6K_{t+2}+4K_{t+3}+2K_{t+4}+K_{t+5}. \tag{3}
\]
In the [ordered polynomial identity](ORDERED_ANCESTRY.md), ignore the corrections for five steps. With \(g\) growths, the resulting polynomial is \(2^{5-g}(1+X)^gP_t(X)\). Each occupied site \(i\) supplies at least 10 to the distinct target \(i+\lfloor g/2\rfloor\), since the six possible central multipliers are \(32,16,16,12,12,10\).

A target receiving no negative correction therefore emits a carry on addition \(t+5\). Each outgoing carry at offset \(j<5\) contributes a negative term at at most two reflected sites in the new width. Subsequent multiplication spreads each term over at most \(5-j\) positions. The other terms from incoming bits are nonnegative. Counting target sites proves (3), including an odd center and a possible overflow.

Equation (3) and the first bound of (1) give the second. Jensen's inequality also gives \(\sum_{t\in I} A_t\ge N^{21/20}/4\). Since the weights in (3) sum to 31, the \(N+5\) additions covering those windows have at least \(N^{21/20}/124\) carries in total.

### Improvement for a fixed budget

Fix an integer \(m\ge1\) and count only times with \(A_t\le m\). On an interval of \(L\) times, assume each counted time has \(H_{8mL}\ge k\). At the first counted time \(t\), each component has span at most \((m-1)(2L+1)\). The \(k\) selected sites belong to different components. At any time \(t+d\) with \(L/2\le d<L\) the two extremes from each component are at least \(\lfloor d/5\rfloor\) apart. Extremes from different selected components are separated by at least \(8mL-2(m-1)(2L+1)-2L\ge L\).

Let \(L=2^j\) and choose \(B=2^b\ge80m\). For \(j\ge b\), count the first \(L/2\) times starting at \(t\) using the same \(k\) and half the length. Split the remainder into at most \(B\) pieces of length at most \(L/B\). Throughout them the separation \(8mL/B\) is at most \(\lfloor d/5\rfloor\), since it is integral and at most \(L/10\). Hence the remaining pieces qualify with \(2k\). Shortened end pieces cause no problem if the supremum \(F(j,k)\) allows intervals of length at most \(2^j\), with the separation always computed at length \(2^j\). Then
\[
 F(j,k)\le F(j-1,k)+B F(j-b,2k).
\]
The count vanishes for \(k>m\). Summing the recurrence first for \(m/2<k\le m\) gives a constant, and each further halving of \(k\) adds at most one degree in \(j\). Take \(k=1\), round the length up to a power of two and apply (3) with \(m=\lfloor10M\rfloor\) to obtain the fixed-budget claim.

## 5. Why abundant carries still allow a first hit

At a free time \(t\), (3) forces one of the next five additions to have at least \(A_t/21\) carries. Nothing in the bound demands a carry at \(t\). For every \(m\ge1\), start with \(m\) sixes followed by \(m\) sevens. All \(w=2m\) initial sums are 13. Growth gives \(1\), then \(w-1\) fours, then 3. Its mirror sums are 4 at the ends and 8 elsewhere. The next addition gives a palindrome with sum row 8 at the ends and 16 inside. Thus
\[
 (K_0,K_1,K_2)=(w,0,w-1),\qquad A_1=w+1.
\]
Even a completely occupied row between two rows carrying in nearly every position can be the first free row. The [delayed example](ORDERED_ANCESTRY.md) has \((K_{291},K_{292},K_{293})=(69,0,72)\) with its first palindrome at step 293. A restriction on late, genuine ancestry would have to explain such a transition.

The packing argument uses finiteness to give actual extremes and finite counts at every time. It proves restrictions on all trajectories, including any proposed infinite escape. To deduce termination one still needs a mechanism that forces **all columns to stop carrying on the same addition**. A bound on low-activity windows cannot do that. Conversely a proof of only finitely many free times on any one trajectory would already settle decimal existence. The [two-pair exclusions](MULTI_PAIR_RETURN.md) apply to a special alternating schedule and supply no implication for a general trajectory.

## Checks and scope

Run the following from the repository root.

~~~powershell
python -B -m research.termination
python -B -m unittest tests.test_termination -v
~~~

The controls compare every decimal column with integer reversal, test the two-time packing estimates at several separations, and check individual target coverage in (3). They include 1,024 additions from 196, the 293-step hit, 89, the exceptional hit from 29, widely separated digits and a 240-digit example of the three carry counts above. The tests check the local cost comparisons by differencing two copy counts, and confirm the palindrome restart through a requested delay of 128. The asymptotic statements rely on the proofs. These finite checks do not establish them.

I used the project's [literature review](LYCHREL_LITERATURE.md) for context. The [MathWorld entry](https://mathworld.wolfram.com/LychrelNumber.html) describes the positive-time convention and results in other bases. No external claim of a decimal solution enters the argument.
