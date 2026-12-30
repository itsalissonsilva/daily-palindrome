# Why a function of all event counts still fails

[Event definitions and linear dual](MASKED_TRANSFER.md) · [Lean proof](../formal/Continuum/EventHistogram.lean) · [Independent decimal check](masked_certificate.py)

The signed dual compares scores on two inputs even if both scores are negative. I can remove that hypothesis by using a symmetry of the carry path. It gives an obstruction for **any function of the full event histogram**, with arbitrary dependence on time, when it is the positivity test of a universal survival certificate. This includes masks of depths zero through twelve.

## Two closed steps of the same scan

Let \(T(n)=n+\operatorname{rev}_{10}n\). At time 19 the orbit reaches \(x=T^{19}(196)=16403234045\). Compare \(y=35232223253\). Their folded sums, writing the doubled center separately, are
\[
\begin{array}{c|ccccc|c}
 &0&1&2&3&4&\text{center}\\ \hline
 x&6&10&4&4&6&4\\
 y&6&10&4&6&4&4 .
\end{array}
\]
Both stay at width eleven. Before position 3 the folded state \((g,a,b,h)\) is \((0,0,0,0)\). Each of 4 and 6 is a loop there. Interchanging their order keeps both the entry and exit data, so it preserves every label elsewhere as well. In full, the event word of \(x\) is
\[
\begin{array}{c}
 (1,0,0,0,0,6,1)\\
 (0,0,0,1,0,10,0)\\
 (0,0,1,0,0,4,0)\\
 (0,0,0,0,0,4,0)\\
 (0,0,0,0,0,6,0)\\
 (0,0,0,0,0,22,2).
\end{array}
\]
For \(y\) interchange just the fourth and fifth entries. In particular \(\phi(x)=\phi(y)\) in the complete dictionary.

The second row is known to terminate. These are its iterates through the first free input.

| \(j\) | \(T^j y\) | Number of carries |
| ---: | ---: | ---: |
| 0 | 35232223253 | 2 |
| 1 | 70464446506 | 5 |
| 2 | 131028892913 | 6 |
| 3 | 450327713044 | 2 |
| 4 | 890645436098 | 6 |
| 5 | 1781279982196 | 8 |
| 6 | 8694179704067 | 8 |
| 7 | 16298259419035 | 5 |
| 8 | 69389754708296 | 12 |
| 9 | 138670500506692 | 6 |
| 10 | 435275505583523 | 8 |
| 11 | 760661011156057 | 8 |
| 12 | 1511312121322124 | 0 |

## A condition on the positive set alone

Write \(S_j\) for the inputs whose first \(j\) rows, starting at time zero, are nonfree. Suppose \(P_t\) is a sequence of predicates on positive integers such that
\[
     P_t(n)\ \Longrightarrow\ n\in S_1\quad\text{and}\quad P_{t+1}(Tn).
\]
Assume only on \(S_{12}\) that the truth of \(P_t\) depends on the multiset of the seven-field events. Then **\(P_0(196)\) is impossible**.

Indeed a proof starting at 196 gives \(P_{19}(x)\) and, by further propagation, \(x\in S_{12}\). The table gives \(y\in S_{12}\). Invariance under permutation therefore forces \(P_{19}(y)\). After twelve more applications the predicate holds at a free input. This contradicts the protection condition. Only the comparison at time 19 needs permutation invariance.

For example, if a score is multiplied by any factor which is strictly positive on \(S_j\) and zero elsewhere, \(0\le j\le12\), its positive set on \(S_{12}\) ignores that factor. This applies to the positive part of a signed score multiplied by the three-step product of carry factors. It excludes arbitrary nonlinear functions of event counts there, even when only the positive values are required to propagate with an arbitrary positive ratio. Nor can polynomial interactions of the counts distinguish two identical count vectors. The result applies to a proof started at any orbit time up to and including 19, with the obvious change of the time index.

A mask using the first thirteen inputs can separate this pair. Also the ordered count of the fourth event followed by the fifth is one on \(x\) and zero on \(y\). Either distinction removes this specific contradiction. Neither by itself provides a survival invariant. The earlier [three-record argument](SINGULAR_196.md#2-the-interaction-required-at-the-fourth-addition) concerns exact vanishing of additive pair features. It does not exclude thresholds on ordered pairs.

## Consequence for the tensor representation

A series of the form \(uM_{e_1}\cdots M_{e_k}v\) cannot separate the displayed words if the two loop matrices commute. More precisely, write \(A,B\) for the two loop matrices, \(l\) for the row after the three common events, and \(r\) for the column with the common end included. Then the difference of the two contractions is
\[
                           l(AB-BA)r .
\]
For a sign certificate with a positive mask on \(S_{12}\), the value at \(x\) must be positive and the one at \(y\) nonpositive. Thus **\(l[A,B]r>0\)** in the order 4 then 6, using the unmasked scalar contraction. This gives a concrete necessary matrix inequality before trying to solve the global transfer problem. For a vector tested by nonvanishing, the corresponding difference must be a nonzero vector. The same test applies to raw pair matrices when reading the two folded sums with a common start and terminal rule.

The [Lean theorem](../formal/Continuum/EventHistogram.lean) computes the time-19 anchor, permutation, safety interval and free endpoint in the kernel, then proves the predicate statement. No assumption that \(x\) itself survives is used. Run `python -B -m research.masked_certificate` to check both this example and the separate dual identity with decimal arithmetic.
