# Equal ordered subsequence counts and the orbit of 196

[Insertion theorem](SIGNATURE_ALGEBRA.md) · [Exact finite reconstruction](signature_collisions.py) · [Time-19 exchange](EVENT_HISTOGRAM.md)

I write \(w(p)\) for the complete seven-field event word of one decimal addition on a legal row \(p\). For a word \(a\), \(N_a(w)\) counts occurrences of \(a\) as an ordered subsequence of \(w\), allowing gaps. I include the empty word with count one. Put
\[
 \pi_k(w)=(N_a(w))_{|a|\le k},\qquad
 \Sigma(w)=\prod_{i=1}^{|w|}(1+w_i).
\]
Truncating the noncommutative product at degree \(k\) gives exactly the coordinates of \(\pi_k\). A free input has all mirror sums below ten. I use \(\tau(p)\) for the first free input time, allowing infinity, and \(F\) for one reverse-and-add step on rows.

## Three versions of the conjecture

The question for 196 is whether for every \(k\ge1\) there are a time \(t\) and an eventually free row \(p\) with
\[
 \pi_k(w(F^t p(196)))=\pi_k(w(p)).
\]
If 196 itself terminates, taking its own rows gives trivial examples. The obstruction of interest uses *different* words. For fixed \(k\) one such collision excludes an arbitrary survival test based only on \(\pi_k\) at that time, since the orbit input must be accepted and the eventually free input rejected. Extra restrictions on the test domain require both rows to lie in it.

| Requirement | Result |
| :--- | :--- |
| Exact counts, an actual orbit input, \(k=1\) | The [time-19 pair](EVENT_HISTOGRAM.md) has a substitute with \(\tau=12\). |
| Counts modulo any fixed integer, an actual orbit input, any finite \(k\) | The time-14 insertion below gives \(\tau=14\). |
| Exact counts, freely chosen legal inputs, any finite \(k\) | The construction below gives \(\tau=2\) versus \(\tau>2\). |
| Exact counts, an actual orbit input, all finite \(k\) | Open. In particular I have no terminating substitute at order two. |

### A modular theorem on the actual orbit

Fix \(k\ge1\) and \(m\ge2\). Let \(w_0\) be the event word at time 14, where the integer is \(227574622\). The [carry calculation](SIGNATURE_ALGEBRA.md) gives words
\[
 w_n=U L^n W,\qquad w_0=UW,\qquad \tau(w_n)=14\quad(n\ge9),
\]
where \(L\) is the self-loop of sum 5 immediately after the first ordinary pair. In the last expression \(\tau\) is evaluated on the underlying row.

Take any \(n\ge9\) divisible by \(m\,\operatorname{lcm}(1,\ldots,k)\). Then for every \(1\le j\le k\),
\[
     {n\choose j}=\frac{n}{j}{n-1\choose j-1}\equiv0\pmod m.
\]
Thus through degree \(k\) we have \((1+L)^n=1\) modulo \(m\) and
\[
                      \boxed{\pi_k(w_n)\equiv\pi_k(w_0)\pmod m.}
\]
One can impose any finite list of moduli simultaneously by taking their least common multiple. The test can be an arbitrary function of these residues. This also rules out finite-field signature tests, including arbitrary nonlinear acceptance predicates, on a mask positive through \(S_{14}\).

For integer counts the length \(|w|\) is already the sum of the degree-one coordinates. The insertion changes that length. Its [interpolation identity](SIGNATURE_ALGEBRA.md) instead puts the original signature in the linear span of finitely many terminating signatures. This suffices to exclude exact polynomial vanishing witnesses. An arbitrary signed threshold permits negative values on the terminating rows, and the interpolation coefficients have both signs.

### A strict hierarchy on legal rows

For each \(k\ge1\) I construct two equal-width decimal inputs with exactly equal \(\pi_k\) and unequal \(\pi_{k+1}\) for which one input first becomes free after two additions and the other is still nonfree then.

Start with \(U_0=(0), V_0=(2)\) and put
\[
                U_{j+1}=U_j V_j,\qquad V_{j+1}=V_j U_j .
\]
Prepend the three sums \((5,11,3)\) and use an even end in both words. These are legal folded rows, with each ordinary sum realized by two decimal digits. In the first addition the only high sum is 11 at each of the two reflected positions. After the 3 the folded carry state is the stay state with both bits zero. The two choices 0 and 2 give loops at that state, so their seven-field labels \(A,B\) are independent of position. The common prefix and end have the same labels in both words.

In the free algebra on \(A,B\) write \(D_j=\Sigma(U_j)-\Sigma(V_j)\), using the event letters for the two symbols. Then
\[
                   D_{j+1}=[D_j,\Sigma(V_j)-1].
\]
Every term of \(D_j\) has degree at least \(j+1\) by induction. Its homogeneous part of that degree is nonzero. Indeed \(D_1=AB-BA\), and for \(j\ge1\) the degree-one part of \(\Sigma(V_j)\) is \(2^{j-1}(A+B)\). At each step the coefficient of \(BA^{j+1}\) is \(2^{j-1}\) times the preceding coefficient of \(BA^j\), since there is no pure power of \(A\) in \(D_j\). The common prefix and end have constant term one, so the first differing degree survives. The two complete words agree through exactly order \(k\).

To see the arithmetic difference let \(z_1,\ldots,z_s\) be the chosen binary word of sums. The first addition is a stay with folded output
\[
                    (11,2,7,2z_1,\ldots,2z_s),\qquad E.
\]
The next addition grows. Its paired sums are
\[
         (2,4,9,\ 7+2z_1,\ 2z_1+2z_2,\ldots,2z_{s-1}+2z_s)
\]
and its central digit is \(2z_s\). The doubled center is at most 8. The only possible high sum is \(7+2z_1\), which is 7 for \(U_k\) and 11 for \(V_k\). Both earlier rows have a high sum. This proves the stated difference in first free time. It does not assert that the second member survives forever.

One consequence is that **no finite signature order determines the third survival indicator on all legal inputs**, even with the width fixed as additional information. It also cannot determine the next signature of the same order, since otherwise two iterations and the degree-one test for a free row would decide that indicator. Knowing the degree-one counts of the present events does suffice to test whether the *next* row is free, since the emitted sums, including the terminal tail, are determined by the individual events.

## What is possible on the first orbit rows

For order two, the letter counts \(n_e\) and the ordered pair matrix \(P_{ef}\) give an exact reconstruction procedure. If \(e\) is the next letter, put \(n'_f=n_f-[f=e]\). Remove exactly \(n'_f\) copies of \((e,f)\) from the corresponding row of \(P\). Negative residuals are impossible. Also require the four carry fields of \(e\) to match the current state, and allow an end only in the final position. The initial event is unique by its first flag.

These conditions give a complete recursion. Every actual realization has an allowed first choice and the stated residual counts. Conversely at a leaf all residual pair counts vanish by their total and nonnegativity. Every letter has passed the cut test, and the end closes both carry directions. The verifier additionally reconstructs an integer for each different leaf and compares ordinary digit addition with the proposed events.

For the first 160 inputs, at times \(0,\ldots,159\), the [exact calculation](signature_collisions.py) finds the following **complete list of times with another degree-two event word**.

| Time | 40 | 104 | 134 | 135 | 150 | 158 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Other words | 1 | 1 | 1 | 1 | 5 | 1 |

At time 40 the word contains a block of four loops with sums \(9,6,6,9\). Replacing it with \(6,9,9,6\) preserves every degree-two count. The row of \(23624355321344342632\) realizes the alternative. All ten alternatives in the table differ at degree three and all are nonfree on their first fifty inputs. The latter finite check says nothing about eventual termination. For every \(k\ge3\) there is no different row matching the signature at these 160 times, regardless of how long one waits for a free input.

## A criterion which allows several substitutions

For a fixed \(k\), put an edge from \(\pi_k(w(p))\) to \(\pi_k(w(Fp))\) for every legal row \(p\). Mark vertices having a free representative. A universal one-sided invariant depending only on \(\pi_k\), with unrestricted acceptance on those signatures, exists through 196 **if and only if** the initial vertex cannot reach a marked vertex. Indeed every such acceptance set must contain the reachable vertices, and if they are unmarked they themselves give the required set.

A terminating substitute as in the question gives a path which follows the true orbit up to one replacement and then follows the substitute. A refutation at order \(k\) could also use several replacements. The latter implication does not require a single terminating substitute for an actual iterate. The order-two reconstruction above gives a finite list of representatives at each visited vertex because the counts fix the word length. The whole graph need not be finite. The [automaton synthesis problem](REGULAR_SYNTHESIS.md) has a finite version of precisely this reachability criterion for each candidate transition table.

Run `python -B -m research.signature_collisions` from the project root. The first four exact count comparisons check the constructive examples, whose general proof is algebraic. The orbit reconstruction is a finite combinatorial certificate.
