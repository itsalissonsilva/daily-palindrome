# A moving boundary for the nine-site GSSS wave

[Boundary check and integer replay](tensor_wave.py) · [Exhaustive search](tensor_wave.rs) · [Physical exterior](GSSS_REACH.md#5-a-physical-prefix-which-transmits-9s)

I reduced one decimal existence construction to the rate at which a finite symmetric middle changes length. If a single middle of length \(n_0\) satisfies

\[
                    \sup_{t\ge0}(n_t-t)<\infty
\]

under the update below, it gives a finite decimal seed that never produces a palindrome. The middle may grow without bound. I proved that a bounded middle would eventually have period divisible by 18 rounds and checked that every middle of length at most ten exceeds that bound within eight rounds. I have no example satisfying the displayed inequality. The construction concerns decimal existence and makes no assertion about the seed 196.

## The exterior and the carries

A round has one width increase G and three additions S preserving width. Record the full row of opposite digit sums in units-first order, counting a central digit twice. Write \(P_j\) for the 34 sums in row \(j\) of `paths.asymmetric.rows` in [the existing certificate](gsss_reach.json), with \(j\) modulo three. Immediately after that prefix put \(m\) successive entries of the periodic word

\[
              W=(5,18,4,8,1,15,4,0,5)
\]

beginning at index \(3j\) modulo nine, followed by a symmetric middle \(C\) and the reflected copy of the entire prefix and padding. All entries of \(C\) lie in \(0,\ldots,18\), with an even central entry when its length is odd. Set \(a=3j+m\bmod 9\). I remove matching pairs from \(C\) as long as it has at least two entries and the first equals \(W_a\), advancing \(a\) by one and adding one to \(m\) each time. This convention leaves a single central site in place.

For an input sum \(p\) and bit \(f\), the digit \(e\) and new bit \(g\) obey \(p+f=e+10g\). Applying this tensor to the ring in both directions gives low and high digits \(L_i,R_i\), respectively. The next sum is \(L_i+R_{i-1}\) on G, because the leading digit shifts the reflection by one, and \(L_i+R_i\) on S. The four input rows on the ring are

~~~
G    5 18  4  8  1 15  4  0  5
S   10 14 13 12  9  7 10  4  5
S    1 10  8  5  9 16  0  9 11
S    4  0 17 11  9 12  2  9  2
~~~

The output is \(W_{i+3}\) at position \(i\). A sum other than nine fixes the outgoing carry, so two scans of each cyclic row suffice to compute its bits. At the cut immediately before ring site \(a\) the forward growth carry is \([W_{a-1}\ge10]\) and the reverse growth carry is \([W_a\ge10]\). The three forward and three reverse stay bits, stored in chronological order with the first bit least significant, are

~~~
a    0 1 2 3 4 5 6 7 8
F    2 1 3 5 5 5 6 1 0
H    1 3 5 5 6 6 1 2 2
~~~

The function `check_boundary` recomputes these rows and bits and checks the three physical joins. At \(a=3j\) the last entry of \(P_j\) equals \(W_{a-1}\). On each addition, scan the current prefix with input zero from the units end and the ring's reverse bit from the inside. The outgoing forward bit agrees with the ring. The high scan exits with one on G and zero on each S. On G, put a leading one before the reversed side of the pairing and drop the last high digit from the prefix. On S, pair at the same positions. The final prefix is \(P_{j+1}\). On G the units digit is zero and the leading digit is one. On each S the two lists of 34 opposite output digits disagree somewhere. These comparisons exclude a palindrome at every addition while the boundary conditions hold.

## Updating the middle

Take \(m\ge9\). Retain just the last nine padding sites on either side of \(C\), so the left retained block begins at \(W_a\). The following procedure uses only \((a,C)\).

1. Normalize the whole retained symmetric word with the forward growth bit above. If the scan exits with bit \(r\), append the digit \((W_{a-1}+r)\bmod10\), which comes from the adjacent high column outside the retained word. Add opposite digits in this extended word to form the new sum row.
2. On each S, normalize the current row with the corresponding bit of \(F_a\), then add opposite digits. The outgoing bit must equal the corresponding bit of \(H_a\).
3. Strip \(k\) matching pairs against the wave beginning at \(W_{a+3}\), stopping at the first mismatch or when fewer than two entries remain. Call the resulting middle \(C'\) and write \(d=k-9\). The new data are

\[
   m'=m+d,\qquad a'=a+3+d\pmod 9,\qquad n'=n+1-2d,
   \qquad n=|C|.
\]

**Why nine sites suffice.** All nine retained wave sites are correct after G. The forward scan agrees with the ring and every growth input there resets the reverse bit. The shifted high digit uses the reverse carry leaving the current site, so even the ninth site is determined. Before each S the matching wave prefix has no consecutive nines, as the ring rows show. If \(l\) sites match, the first two determine the reverse bit leaving the whole block. At each of the first \(l-2\) sites the next two determine the incoming reverse bit. Thus the three stays leave at least seven, five and three matched sites, respectively, and supply all required reverse bits. The central scan on the reflected word exits with exactly those reverse bits by symmetry. In particular \(k\ge3\).

All omitted padding therefore evolves as the undisturbed wave. This follows by scanning outward with the verified reverse bits and inward with the forward bits supplied by the physical prefix. At the join on G the omitted high digit entering the middle is precisely the digit appended in step 1. The next padding has \(m-9+k\) sites on each side, giving the three update formulas. They define a total map on finite legal middles even if no physical value of \(m\) has yet been chosen.

## From a bound to a seed

Write \(D_t=\sum_{i=0}^{t-1}d_i\), with \(D_0=0\). Telescoping gives \(2D_t=n_0+t-n_t\). If \(D_t\) is bounded below, take \(j=0\) and choose a finite \(m_0\equiv a_0\pmod9\) large enough that \(m_0+D_t\ge9\) for all \(t\). Split each opposite sum into its ceiling and floor halves, placing the larger digit toward the leading end, and halve a central sum if present. The first sum is ten, giving a nonzero leading digit. By induction each round produces exactly the prescribed row with \(m_t=m_0+D_t\), so all positive-time outputs avoid palindromes.

For a cycle of \(K\) rounds, \(2a'+n'\equiv2a+n+7\pmod9\) implies \(9\mid K\), and the length parity changes in every round, so \(18\mid K\). A bounded sequence of lengths gives only finitely many states and must eventually cycle. A cycle of 18 rounds would add nine padding sites on each side every 72 additions.

## What the finite test rules out

I enumerated every normalized state of length zero through ten over the nine phase choices, rejecting a matching first pair whenever the length is at least two. The empty and one-site middles account for 9 and 90 states. For \(n\ge2\) the count is \(9\cdot18\cdot19^{\lfloor n/2\rfloor-1}\) times ten for odd \(n\) and times one otherwise. The [Rust calculation](tensor_wave.rs) records the first time the length exceeds ten.

~~~text
Round          1          2        3       4      5    6   7  8
States  31166975    2594928   212328   34800   3835  831  79  5
~~~

All 34,013,781 states exit. An orbit can reenter after an exit, so this only excludes a tail confined to lengths at most ten. Five states take eight rounds. The [Python check](tensor_wave.py) also compares the trimmed update with ordinary decimal arithmetic on 2,700 full rounds using all three physical phases, padding lengths 9 through 26 and middle lengths zero through 49. These computations are outside Lean.

Run from the repository root, using a temporary executable.

~~~powershell
python research/tensor_wave.py
rustc -O research/tensor_wave.rs -o "$env:TEMP\tensor_wave.exe"
& "$env:TEMP\tensor_wave.exe"
~~~

## An exact finite test for period 18 at arbitrary width

For initial phase \(a\) take physical phase zero and \(m_0=117+a\). Since \(k\ge3\), at most six padding sites are lost in a round. Thus at least nine remain even after 18 rounds, whatever the initial middle. The test asks for a normalized \(C\) such that the row after 72 additions has the same physical prefix and the same \(C\), with nine additional wave sites per side. This condition is equivalent to a return of \((a,C)\) in 18 rounds. In one direction a return adds nine sites by the length formula. In the other direction the final padding and the middle are recovered uniquely by stripping matching pairs from the row after the fixed prefix. The phases agree because 18 is divisible by three and nine.

For each \(a\) this test is decidable by finite graph reachability without a bound on \(|C|\). Fold every row at the center, reading one sum per pair and terminating with either an empty center or a doubled digit. For each addition store the two boundary carries, initially zero at the low end and the prescribed growth bit at the high end. Guess the high input at each column and check its output against the previous requirement. On S emit both digits' sum. On G pair the low digit with the pending high digit, initialized to one, and store the current high digit for the next column. On an even input require the carry bits to meet, with the pending digit doubled as the new center on G. On an odd input normalize the central sum and check its outgoing bit. Its digit is doubled for S and paired with the pending digit for G.

Run the 72 scans together, sharing each emitted sum with the next input and allowing end markers to repeat while the longer rows finish. The end rules change folded length by at most one per addition. After the prescribed outer sums on the first and last rows, a queue of nine sums compares the two copies of the middle at their fixed offset. The center markers must also agree. Every accepting path gives the required arithmetic by the carry equations, and any return supplies an accepting path. The product graph can be very large. I have not exhausted it.

For a family with varying middles a sufficient alternative is a nonnegative function \(B\) on a nonempty forward invariant family with \(d\ge B(a',C')-B(a,C)\) on each transition. The sum then gives \(D_t\ge-B(a_0,C_0)\), exactly the lower bound needed to choose finite padding.
