# An exponential lower bound for the decimal endpoint graphs

[Local arithmetic checker](temporal_growth.py) · [Rank conventions and upper bounds](TEMPORAL_BOUNDS.md) · [One-step observables](TENSOR_TRANSFER.md)

I found two words of mirror sums that can be concatenated in arbitrary order and move one pair toward the center every two additions. The boundaries of a finite decimal input disturb this translation, but for any given duration I can put the words far enough from the boundaries to read the entire message on the other side of one cut. This proves exponential growth for the exact endpoint relation, even if I retain only histories in which every input has at least one carry.

## Statement

For a positive integer of width \(w\), let \(p_i\) be the sum of its digits at positions \(i\) and \(w-1-i\), with the units digit at position zero. Fold the row to its first \(\lfloor w/2\rfloor\) sums and an end marker giving the even end or the central digit. At time \(t\) the endpoint graph reads the input and output sums together until the input pairs end. A terminal column specifies the input end, any surplus output pairs and the output end.

As in the [rank definition](TEMPORAL_BOUNDS.md#encoding-and-bounds), put the paired prefixes on one axis and continuations with terminal columns on the other. Each entry is one for a valid trajectory and zero otherwise. Write \(r_t\) for the rank of this matrix. I use either the full graph or the killed graph, where all \(t\) input rows must have at least one sum at least ten.

**Theorem.** Let \(f_0=1\), \(f_j=0\) for \(j<0\), and \(f_j=f_{j-1}+f_{j-8}\) for \(j>0\). For every \(t\ge1\) both endpoint matrices have an identity minor of size \(f_{\lfloor t/2\rfloor}\). In particular over any field
\[
          r_t\ge f_{\lfloor t/2\rfloor}.
\]

Let \(\rho>1\) solve \(\rho^8=\rho^7+1\). The recurrence gives \(f_j\ge\rho^{j-7}\) by induction from \(j=0,\ldots,7\). The two exponential rates over \(\mathbb Q\) exist by [submultiplicativity](TEMPORAL_BOUNDS.md#the-exponential-rate), and satisfy

\[
 \begin{aligned}
 \sqrt{\rho}\ \le\ \lim_{t\to\infty} (r_t^{\rm full})^{1/t}&\le13,\\
 \sqrt{\rho}\ \le\ \lim_{t\to\infty} (r_t^{\rm killed})^{1/t}&\le15,
 \qquad \sqrt{\rho}\simeq1.10998.
 \end{aligned}
\]

The two lower bounds use exactly the same inputs and cut. They also hold for the graph accepting only the alternating schedule beginning with a growth. A separate argument below shows that a difference between the rates would imply a positive frequency of free inputs on arbitrarily long trajectory segments.

## How a local translation gives many independent rows

A growth G increases the width by one and a stay S preserves it. At a fixed site with sum \(p\) and incoming bit \(a\), the digit \(d\) and outgoing bit \(b\) satisfy
\[
                        p+a=d+10b.
\]
In the first half, scan from left to right to get low digits and from right to left to get high digits, both indexed by distance from the exterior. On S add each low digit to its own high digit. On G add it to the preceding high digit, using 1 at the outermost site. In particular a strip of pairs on G receives a pending high digit at the left and passes its last high digit to the right.

I looked for two finite strips returning the same carries at both cuts whose output equals the input shifted one position to the right. The following identities suffice. Put
\[
 \begin{aligned}
 U&=(14,11,3,8,5,16,0,9),\\
 V&=(9),\\
 Q&=(4,7,5,11,13,12,7,10).
 \end{aligned}
\]
On G use low carry 0 from the left, high carry 1 from the right and pending digit 0. The outputs on \(U,V\) are \(Q,V\), respectively. In both cases the low carry exits as 0, the high carry as 1 and the last high digit is 0. On S use low carry 1 from the left and high carry 0 from the right. The outputs on \(Q,V\) are \((9,14,11,3,8,5,16,0)\) and \(V\), respectively, with low exit 1 and high exit 0.

Thus the carries at every join agree. Write \(J\) for substitution of \(Q\) for \(U\) and \(V\) for \(V\). On any concatenation \(W\) of the two input words the first step gives \(J(W)\). The second gives a 9 followed by \(W\) with its final 9 removed, since both words end in 9. With these boundary values the entire sequence moves one site to the right. Both \(W\) and \(J(W)\) determine the list of words uniquely, since their two allowed initial letters differ.

### Protecting the translation in a finite row

A site unequal to 9 resets its outgoing carry, so agreement at such a site establishes agreement in the direction of the scan independently of the incoming bit. A single \(U\) contains resets, as does a single \(Q\).

Suppose the actual row contains \(U^k X U^k\) entirely within its first half, where \(X\) is any concatenation and \(k\ge3\). The exponents here count copies. The actual schedule for the next two additions is GS. On G discard one \(U\) at either end of the interval. All remaining low and high digits match the prescribed scans by the resets in the discarded words. The preceding high digit at the left cut also agrees, since its sum is 9 and its incoming high bit is fixed by the retained part or the right guard. Hence the output contains \(Q^{k-1}J(X)Q^{k-1}\) in the corresponding positions. On S discard one further \(Q\) at each side. The same reset argument shows that the remaining positions have the prescribed output.

If \(X\) began at position \(s\), the known output after S occupies the half-open interval
\[
                    [s-8(k-2),\,s+|X|+8(k-2)).
\]
It agrees there with the right shift by one. Thus it contains \(U^{k-3} X U^{k-3}\), with \(X\) beginning at \(s+1\). Losing the third copy leaves room for the shift. No assumption about the unknown digits just outside the original interval is needed.

### Forcing the alternating schedule

I use the third [previously recorded exterior](DECIMAL_CONSTRUCTION.md#2-a-family-with-a-uniform-proof-for-every-duration). Here is a shorter finite verification of the property needed in this proof. Use the alphabet \(0,\ldots,9,A,\ldots,I\) for sums 0 through 18. Start with

~~~text
A = HDE5E436ACH
B = 388205HB51BGG8H366624EHC3206640239H39D20A5FADA3H
~~~

The first 11 sums are \(A\) and the next 48 are \(B\). The procedure below computes the next two words \(A',B'\). It uses only columns of those words, with no orbit search.

1. Find the reverse carry exiting \(B\) on its left by scanning from its right with input zero. The word contains a reset, so the result \(b\) does not depend on that input.
2. Scan \(A\) with low input 0 and high input \(b\), forming \(A'\). The high exit is 1 on even phases and 0 on odd phases, counting from zero. Use pending digit 1 on G. Pass the low exit and, on G, the last high digit to \(B\).
3. Scan \(B\) with those data and high input \(b\), forming \(B'\). Check that the low exit, high exit and any pending digit equal the corresponding inputs. This allows another identical copy.

The [checker](temporal_growth.py) verifies these identities on all eight phases. The outer sum alternates between 17 and 8, forcing G and S, each stem contains a high sum and the two words return exactly to \(A,B\) after eight phases.

In a finite input beginning \(AB^j\), the last copy of \(B\) fixes its high exit independently of the remaining middle. The other copies therefore follow the prescribed rule exactly and the next row starts with \(A'(B')^{j-1}\). By induction \(AB^{t+1}\) suffices for \(t\) steps with no free input, for every finite reflected middle. This use of the exterior sacrifices one repeat per step for a simple bound.

## The identity minor

Let \(n=\lfloor t/2\rfloor\) and \(K=3n+2\). For each length-\(n\) concatenation \(X\) of \(U,V\), use the first half
\[
                     AB^{t+1}\ U^K\ X\ U^K.
\]
Reflect this half to give the full even row. This is a legal decimal input since each sum splits into two decimal digits and the outer sum is positive. Every input has the same width. The preceding argument establishes the same growth schedule and protection for all these inputs.

Cut immediately after \(X\), before the right guard. If the cut is at \(c\), the original \(X\) starts at \(c-n\). After \(n\) GS pairs the guarded translation puts \(X\) at \(c\), with at least two guard words on either side. If there is one further G, it puts \(J(X)\) at \(c\) instead. These \(n\) output sums still lie within the paired part of the encoding since \(8K>n\).

Every input suffix at this cut is identical, including the end. The output suffixes are distinct because their first \(n\) sums recover \(X\). Combining the paired prefix of one trajectory with the continuation of a different one therefore preserves the input but changes the claimed output. The deterministic endpoint test rejects it. The diagonal combinations are all accepted by both graphs. The number of length-\(n\) words is \(f_n\) by separating words according to their first tile. This proves the theorem.

## A comparison of the full and killed exponents

The same construction works in both graphs because its exterior prevents every free input. To compare the rates on arbitrary inputs, let \(h(t)\) be the largest number of free inputs among the first \(t\) steps of any positive decimal seed. Splitting any trajectory into two pieces gives \(h(t+u)\le h(t)+h(u)\), so \(\delta=\lim h(t)/t\) exists.

**If \(\delta=0\), the two exponential rates are equal.** Conversely a strict difference between the rates would imply a constant \(\delta>0\) and, for every \(t\), some seed with at least \(\delta t\) free inputs in its first \(t\) steps. This conclusion is uniform in duration but allows the seed to vary. I do not have a proof that \(\delta=0\).

To see this, use the one-step operators \(U\) for the full graph and \(K\) for the killed graph, and let \(D\) be the full step restricted to free inputs. Then \(U=K+D\). The graph of \(D\) has rank at most two. Its first state checks positivity, and from the first pair onward each letter is doubled provided it is at most 9. The terminal rule doubles a central digit only if it is at most 4 and checks the even end separately.

Choose \(X,Y\) to denote \(U,K\) in either order. Expand \(X^t=(Y\pm D)^t\) with the sign appropriate to the order. Each term specifies a subset of steps at which the input is required to be free, so terms with more than \(h(t)\) occurrences of \(D\) are identically zero. This argument uses the individual positive-step relations before taking their signed sum. A term with \(j\) specified steps is a product of at most \(j+1\) nonempty blocks of powers of \(Y\) and \(j\) copies of \(D\). The [terminal contraction](TEMPORAL_BOUNDS.md#the-exponential-rate) applies also to different operators at different steps.

For any \(a>\lambda_Y=\lim (r_t^Y)^{1/t}\), there is a finite \(C\ge1\) with \(r_m^Y\le C a^m\) for every \(m\ge1\). Rank subadditivity and the product bound give
\[
 r_t^X\le C a^t\sum_{j=0}^{h(t)}{t\choose j}(2C/a)^j.
\]
In particular, with \(H(x)=-x\log x-(1-x)\log(1-x)\) and its continuous endpoint values, the elementary binomial bound gives
\[
 \lambda_X\le a\exp\!\left(\max_{0\le x\le\delta}
          \{H(x)+x\log(2C/a)\}\right).
\]
Indeed the sum has at most \(t+1\) terms and \({t\choose j}\le\exp(tH(j/t))\) by taking the corresponding term of the binomial expansion of one. For \(\delta=0\), take \(a\) down to \(\lambda_Y\) and exchange the roles of the operators. The condition involves a supremum over all seeds before taking a limit. Zero density for each individual seed would not justify this step on its own.

## A second base

The argument transfers to a base \(b\) if there is an exterior forcing the same alternating schedule for arbitrary finite duration and a long word \(U\) of length \(l\) ending in \(b-1\) with the same two carry identities as above. Require that \(U\) and its growth image \(Q\) both start with a reset. The short word \(V=(b-1)\) always has the required identities. The recurrence becomes \(f_j=f_{j-1}+f_{j-l}\), giving the lower bound \(\sqrt{\rho_l}\) with \(\rho_l^l=\rho_l^{l-1}+1\).

For **base 16** the following values, written as decimal sums, satisfy the local equations.

\[
\begin{aligned}
 A&=(29,13,8,1),& B&=(15,19,10,28,23,1),\\
 U&=(23,3,14,8,11,25,17,6,28,0,15),&
 Q&=(7,11,17,22,19,21,12,8,19,13,16).
\end{aligned}
\]

The stem and repeat return in four additions, with initial sum alternating between 29 and 14. The stem always contains a sum at least 16. The [same checker](temporal_growth.py) verifies the joins and both tile identities. Replacing eight by eleven in the guard lengths gives the identity minor and hence an exponential lower bound for both base-16 endpoint ranks. The existence of suitable words in a general base remains a separate question.

## Scope

The decimal lower bound already occurs on inputs of width \(2(11+48(t+1)+16K+n)\), which grows linearly with the duration. Over the reals, on the displayed minor of size \(m=f_n\), any matrix of rank \(d<m\) has squared Frobenius error at least \(m-d\) in approximating the identity. Its kernel contains \(m-d\) orthonormal vectors, and the error acts as the identity on them. Thus even an approximation with a fixed relative Frobenius error below one **on this minor** requires exponential dimension. This does not bound the error averaged over all inputs.

The construction varies the initial integer with the duration. It gives no infinite orbit for one seed and no lower bound for the rank of a single survival observable. Its implication for 196 is that an exact contraction for every endpoint necessarily carries information that a proof of survival might be able to discard.

Run the local checks from the project root with Python assertions enabled.

~~~powershell
python -B -m research.temporal_growth
~~~
