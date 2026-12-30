# Paths from 196 in the order-two quotient

[Enumeration](order_two.rs) · [Layer counts](order_two_layers.csv) · [Independent enumeration](quotient_crosscheck.py) · [Replay of fourteen substitutions](quotient_certificate.py)

I find no path from 196 to a free row in **169 additions or fewer**, allowing a change to any legal row with exactly the same complete order-two signature before every addition. The count starts at time zero. This is a lower bound on the length of a possible obstruction. It gives no upper bound and leaves open the existence of an inductive predicate.

## Which obstruction would settle the search

Let \(F\) act on the row of opposite decimal sums and let \(E(p)\) be the [complete event string](SIGNATURE_ALGEBRA.md#the-hypotheses) for that addition. Put \(s(p)=\pi_2(E(p))\), including the single events. I join \(a\) to \(b\) if some legal row \(p\) has \(s(p)=a\) and \(s(Fp)=b\). Mark a vertex if a representative is free, meaning that all its sums are below ten. The histogram determines this property, since the last event records the center if present.

A path from \(s(p(196))\) to a marked vertex contradicts every inductive predicate which is a function of \(s\) and implies nonfreeness. The proof allows an independent substitution at **each** time. Conversely, if such a path does not exist, membership in the set of reachable vertices is itself an inductive predicate. This converse is set theoretic and gives no algorithm for deciding membership. A path to a marked vertex would rule out the predicate class while leaving the actual orbit undecided.

I use the full set of legal rows. A restriction that also tests \(S_h\) for \(h>2\), prior history, or information outside \(s\) requires its own argument. The width, the current free test and the next free test already follow from \(s\).

## Exact transition algorithm

Write a row as its ordinary sums from outside to inside and one terminal symbol, 19 at even width or \(20+d\) for central digit \(d\). The start is \((7,29)\). A positive first sum and the indicated ranges suffice for realization, by splitting each pair sum into its ceiling and floor halves. The low carry \(c_i\), high carry \(c_{w-i}\), growth bit \(g\) and pending digit \(h_i\) specify the state at pair \(i\). Together with the sum and inner high carry, these determine the next state and the output sum. The first event has a unique flag. The terminal event has a unique last field 2. Thus their labels agree in every representative and I can cancel both before enumeration, removing their contributions to all ordered counts.

For the remaining events write \(n_e\) for their multiplicities and \(P_{ef}\) for the number of ordered pairs. At a cut I try each available letter \(e\) with matching source. The remaining histogram would be \(n'=n-\mathbf1_e\), so placing this letter consumes exactly \(n'_f\) entries of \(P_{ef}\) for every \(f\), including \(e\). I reject a negative residual and recurse on the others. The sum of the residual entries at length \(j\) is always \(\binom j2\), so a completed traversal has zero residual. Conversely, a legal realization of the specified counts always passes this test along its own prefix. With the same multiset of directed edges and the same starting state the endpoint is fixed by flow balance, which the program also checks. Concatenating with the fixed end gives the ordinary addition path because the carries are unique.

I retain distinct folded outputs before the next substitution. During exhaustive expansion a second input in the same fiber is skipped only if its entire folded word occurs among already enumerated representatives of a previous input in that layer. The output map compares full words. Hash values alone never decide equality.

| Time | Distinct incoming rows | Signatures | All representatives | Distinct next rows |
| :--- | ---: | ---: | ---: | ---: |
| 40 | 1 | 1 | 2 | 2 |
| 65 | 2 | 2 | 3 | 3 |
| 100 | 21 | 21 | 21 | 21 |
| 120 | 105 | 105 | 110 | 110 |
| 140 | 788 | 787 | 1,530 | 1,530 |
| 150 | 6,387 | 6,258 | 6,550 | 6,550 |
| 160 | 27,233 | 27,205 | 46,416 | 46,415 |
| 166 | 276,740 | 274,946 | 295,047 | 294,940 |

The first branch is at time 40. The last column of the CSV counts cumulative predecessor records for substitutions used to store a new output. It is an implementation statistic.

## The last two certified layers

At time 167 I expanded all 294,940 inputs with unrestricted recursion. This pass includes repeated signatures, giving 2,064,257 output evaluations, with up to 10,575 representatives of one input. For every resulting row \(v\) at 168 the program counted the high sums in \(v,Fv,\ldots,F^5v\) before deciding which rows to store. A high sum is counted once per pair or doubled center. The smallest count was two.

The output of each event is fixed, including the end which can emit an extra pair on growth. Equal event histograms give equal histograms of the folded output symbols. Consequently substitutions at 168 preserve the high count at 169, and substitutions at 169 preserve the current count. This proves the stated bound. Equal signatures need not give equal **next event** histograms, so the same argument cannot certify 170.

## Directed continuation and a checkable path

After that expansion I kept at most 2,500 outputs at each step, ordered by the smallest triple of high count, number of unequal neighboring ordinary sums and lookahead time over the six inspected rows, with word order breaking ties. For subsequent inputs I always included the original image and used at most 12,000 recursive visits per input for alternative representatives. The run to time 222, including the exhaustive pass at 167, made 2,419,209 output evaluations. It found no free input. This selection gives no further exhaustive bound.

One path uses fourteen substitutions by time 167. Direct decimal replay verifies both ordered counts and single counts at each change. At time 171 it has width 77 and just two high sums, both 10, at positions 0 and 28 from the exterior. In fact the [replay](quotient_certificate.py) checks that at each time from 168 through 171 this path admits exactly one representative in folded sums. The next addition raises the high count to 23. This path gives a forced positive example for every proposed order-two invariant through 196. It makes no claim about the actual integer at time 171.

## Reproduction

Run the following from the project root, with Rust and Python available. The array size in the enumerator supports up to 62 ordinary input pairs and is checked when constructing each fiber. The two optional arguments after the memory limit specify the final directed layer and its capacity.

~~~text
rustc -O --edition 2021 research/order_two.rs -o order_two.exe
.\order_two.exe 167 1250000 222 2500
python -B -m research.quotient_crosscheck
python -B -m research.quotient_certificate
~~~

The independent Python enumeration checks early layers. The short replay verifies one path and requires no Rust executable. Reproducing the complete exclusion through 169 requires the exhaustive pass.
