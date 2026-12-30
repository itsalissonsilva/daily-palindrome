# Reconstruction and three-input survival in arbitrary base

[Seven-field events in base \(b\)](RADIX_NONCLOSURE.md) · [Binary reconstruction and short pairs](SHORT_SIGNATURES.md) · [Exact checks](radix_thresholds.py)

I obtain the same threshold as in decimal for every base \(b\ge4\), including both parities of the width. The construction at even bases uses the carry into the second pair to distinguish the two possible first bits. It works already at base four. In bases two and three I separate consecutive ones by inserting a zero after each one, so a binary word of length \(n\) requires at most \(\lfloor 3n/2\rfloor\) variable pairs after choosing which letter represents one.

Write \(m=\lfloor L/2\rfloor\) for the number of ordinary pairs at width \(L\). An input is free if all mirror sums are less than \(b\), and \(S_h\) requires nonfree inputs at times \(0,\ldots,h-1\). I use the complete event word of the first addition, with marked first and terminal events, and its vector \(\pi_k\) of exact ordered subsequence counts through length \(k\). Define

* \(K_b(L)\) as the least order deciding \(S_3\) among all legal rows at width \(L\),
* \(R_b(L)\) as the least order reconstructing the mirror row on the nonfree inputs,
* \(r(n)\) as the least order distinguishing every binary word of length \(n\).

The decision may be an arbitrary function of the counts. The results for \(K_b\) also hold when I restrict the domain to \(S_2\).

## Thresholds

For \(L\ge6\) I get
\[
 \boxed{\quad K_b(L)=R_b(L)=r(m-2)\quad (b\ge4).\quad}
\]
Moreover \(R_3(L)=r(m-2)\) and \(R_2(2m+1)=r(m-2)\). At even binary widths,
\[
 R_2(2m)=
 \begin{cases}
 1 & m=3,\\
 2 & m=4,\\
 r(m-3) & m\ge5.
 \end{cases}
\]

For the two remaining survival decisions put
\[
 C=\begin{cases}
     2 & b=3\text{ or }(b=2,\ L\text{ odd}),\\
     5 & b=2,\ L\text{ even},
    \end{cases}
 \qquad n_C=\left\lfloor\frac{2(m-C)+1}{3}\right\rfloor.
\]
Whenever \(n_C\ge2\),
\[
        \boxed{r(n_C)\ \le\ K_b(L)\ \le\ R_b(L)\ \le\ r(m-2).}
\]
In particular these two decisions require at least the binary reconstruction order at length \(L/3+O(1)\) and at most that at \(L/2+O(1)\). The formulas leave a gap for \(K_2,K_3\), where the subscript here denotes the radix. I do not assume that the ratio of the reconstruction orders at these two lengths has a limit.

### A common upper bound

If \(k=r(n)\), the counts distinguish words of any alphabet at every length at most \(n\). A differing position could be preserved by a projection to two letters, followed by padding to length \(n\). Both operations preserve equality through order \(k\). So do cancellation of a common prefix or suffix and deletion of all occurrences of a given letter, as follows from \(\Sigma(w)=\prod_i(1+w_i)\) in the [truncated tensor algebra](SHORT_SIGNATURES.md#from-binary-words-to-decimal-inputs).

Apply this with \(n=m-2\). The degree-one counts fix the marked endpoints. After cancelling them there are \(n+1\) ordinary events. Distinct remaining words must differ at the first letter, since cancelling one more common letter would leave length \(n\). If the two first letters are \(A,B\), no third letter can occur since deleting it would preserve that difference and leave at most \(n\) positions. Both letters start at the same state determined by the common outer event, and each occurs first with a successor in one word. Hence they must both be loops.

Write the state as \((g,a,d,h)\), giving growth, low carry, high carry and pending digit. In a loop of sum \(s\), the two carry equations are \(\lfloor(s+a)/b\rfloor=a\) and \(\lfloor(s+d)/b\rfloor=d\). During growth the pending digit further fixes \(s+d=bd+h\), so two distinct loops are impossible. On a stay the outer sum is below \(b\), giving \(a=0\). The choice \(d=1\) permits only \(s=b-1\), so \(d=0\). All sums are then below \(b\), including any doubled center by the two zero carry bits. Both rows are free.

This proves \(R_b(L)\le r(m-2)\). The degree-one test for a free row gives \(K_b(L)\le R_b(L)\), since order zero cannot reconstruct the distinct nonfree rows at these widths.

## Lifting binary words

I first cancel the maximal common prefix of two unequal binary words, appending an equal number of zeros to each to recover the original length. The resulting first bits differ. Cancelling or adding a common context preserves the first differing degree in \(\Sigma\), since the factors have constant term one. At order \(k\ge1\), agreeing pairs have the same letter counts, so I can also interchange the two letters to ensure that at most half the positions are ones. I put the word starting with 0 first.

A substitution sending a bit \(i\) to a fixed event string \(W_i\) acts on the tensor algebra by
\[
                         i\longmapsto\Sigma(W_i)-1 .
\]
It preserves agreement through every given order. If the two event histograms of \(W_0,W_1\) are linearly independent, it also preserves the first differing degree. In fact the map in that degree is the tensor power of an injective linear map, which has a left inverse. In all the constructions below the two images are individual distinct loops, or one loop and a two-event string containing a different loop. Thus the condition holds. For any prescribed larger width I add common padding as specified below. All pair sums are realized by splitting \(s\) into \(\lceil s/2\rceil,\lfloor s/2\rfloor\) with the larger digit on the leading side.

### Even \(b\ge4\)

Let \(u=b/2\). Take the outer two sums and the bit sums to be
\[
    (u,3u-1),\qquad
      s(0)=3u-1,\qquad s(1)=b-1.
\]
Use the central digit \(u\) at odd width. The first step stays at the given width, since \(u+1<b\). The second sum starts a carry, which persists through all the inner positions and the reflected second sum. Both bit events are fixed loops with low and high bits one. For bit string \(z_1\ldots z_t\), the first output row has paired sums
\[
                (b+1,b-1,q_1,\ldots,q_t),\qquad q_i=b(1-z_i),
\]
and central digit 1 if present.

On the second addition the low outer digit is 1 and the next is zero. The low carry entering \(q_1\) is one. The carry in the opposite direction from \(q_1\) is \(e=1-z_1\), hence the reflected second digit is \((b-1+e)\bmod b\) and the reflected outer digit is \(1+e\). After growth the paired sums therefore start with
\[
                          (2,1+e,1+(b-1)z_1).
\]
The third entry is 1 or \(b\). All emitted digits from the \(q_i\) are at most one. At even initial width the doubled center is at most two. At odd initial width the central sum 2 emits at most 3 and sends no carry onward, so the last pair adds that digit to zero. This checks the endpoint even when \(b=4\). Thus \(S_3\) is precisely the first bit.

### Odd \(b\ge3\)

Let \(u=(b-1)/2\). Use
\[
       (u,b+u-1),\qquad s(z_i)=b-1+z_i,
\]
with central digit \(u\) at odd width. At \(b=3\) I first substitute \(0\mapsto0,\ 1\mapsto10\) in the binary string and call the result \(z\). At larger odd bases \(z\) is the original string. The first step again stays with both carry bits one on the variable part, giving the first output
\[
                       (b,b-2,2z_1,\ldots,2z_t)
\]
with central digit zero when present. On growth the second pair stops the low carry. The next sums begin
\[
                        (1,b-1,b-2+2z_1).
\]
The other joins have values \(2z_i+2z_{i+1}\). The end gives a doubled central value \(4z_t\) or an extra pair \(2z_t\). For \(b\ge5\) these are all below \(b\). At \(b=3\) the inserted zeros prevent adjacency and ensure \(z_t=0\). Here too the only high sum is controlled by the first bit.

In either parity of \(b\ge3\) I can append zero bits to \(z\) before choosing the center. Both input rows are in \(S_2\). The schedules begin SGS, since the outer sum after growth is at most \(b-2\). Neither second output is a palindrome. At odd bases the units digit is zero, while at even bases the second low digit is zero and its opposite is \(1+e\). The first and third steps are stays and therefore give palindromes precisely on free inputs by the [carry argument](RADIX_NONCLOSURE.md#palindrome-times).

For \(b\ge4\), any length \(m-2\) binary ambiguity now gives a decision ambiguity. This includes order zero by simply using different first bits. Together with the upper bound it proves equality. For nonfree reconstruction alone in base three, I can omit the inserted zeros altogether. The first addition has the same loops and nonfree input regardless of adjacency, giving \(R_3(L)=r(m-2)\).

### Binary

Use \(0\mapsto0,\ 1\mapsto10\) as above, with any extra zeros appended to the resulting string \(z_1\ldots z_t\). In particular \(z_t=0\). I take the pair sums to be
\[
 \begin{array}{ll}
     (1,z_1,\ldots,z_t,0) & \text{odd width, central digit 1},\\
     (1,z_1,\ldots,z_t,0,2,0,0)&\text{even width}.
 \end{array}
\]
The first addition stays. The high sum in the fixed tail sends a carry into its neighboring zero, so both carry bits on \(z\) are zero. The first output has sums
\[
  \begin{array}{ll}
    (2,2z_1,\ldots,2z_t,1)&\text{odd width, central digit 0},\\
    (2,2z_1,\ldots,2z_t,1,0,1,0)&\text{even width}.
  \end{array}
\]
At the second step each \(2z_i\) passes out the bit \(z_i\) in either direction and emits the incoming bit. Put \(z_0=1\). The new outer sum is 1 and the following \(t\) sums are
\[
                           z_{i-1}+z_i,\quad 1\le i\le t .
\]
The carry entering the tail vanishes because \(z_t=0\). The odd case ends with two more ones, and the even case ends with four ones and a central zero. Since \(z\) has no consecutive ones the only possible high sum is \(1+z_1\), as required.

In this shortest version of the binary construction the third step grows on the nonfree branch. To keep both schedules SGS, insert the three common sums \(0,0,1\) immediately after the outer 1. The sums at time two then begin \(1,1,0,1,1+z_1\), and the zero stops the high carry. The first output is a nonfree stay output and the second has units digit zero with leading digit one. The third output is a palindrome exactly on the free branch. This extra condition costs six digits.

For nonfree reconstruction at odd binary widths the first input alone suffices. I use arbitrary unexpanded bits in the odd construction. The high central sum and the final zero pair still give the two fixed loops on the bits, so \(R_2(2m+1)=r(m-2)\).

### Nonfree reconstruction at even binary widths

For the lower bound use \((1,0,2)\) followed by the unexpanded bit sums \(1+z_i\). The first step stays, the 2 starts the carry in the interior, and both bit letters give loops with carry bits one. This realizes every binary ambiguity at length \(m-3\).

For \(m\ge5\) set \(k=r(m-3)\ge2\). After removing the marked endpoints there are \(m-1\) ordinary events. If two words have a common first event here, remove it. The earlier two-loop argument applies to the remaining \(m-2\) events. In a binary stay the outer sum is 1, forcing the incoming high carry there to be zero. The second sum must therefore be below two, and the low carry after it is zero. Two loops after these two pairs again force a free row. Growth allows at most one loop.

If the remaining words instead begin differently, say with \(A,B\), deleting all other letters must remove at most one position, or the projected words would be reconstructed. Both \(A,B\) start at the same state. If \(A\) were a nonloop, each occurrence would have to be last or followed by the sole exceptional letter. Thus \(A\) occurs at most twice, and if twice, both words end in \(A\). Cancel that common last letter in this case. With a single \(A\), the count of \(BA\) is zero in the word starting with \(A\) and positive in the word starting with \(B\), contradicting \(k\ge2\). The same argument applies to \(B\).

The two loops therefore force a stay with zero carry bits. Even the possible exceptional event must start there, so its sum is below two by the high carry equation. There is no central digit. The entire input is free, proving the upper bound.

At \(m=4\), the two halves \((2,1,2,2)\) and \((2,2,1,2)\) have the same event histogram. After the first event the three remaining letters have simply been cyclically permuted, with the same terminal state. The universal bound gives \(r(2)=2\). At \(m=3\) the universal bound is \(r(1)=1\).

## Width costs for strict collisions

Take a binary pair agreeing through exactly degree \(k\ge1\), of length \(n\), with different first bits and with \(j\le\lfloor n/2\rfloor\) ones in each word after orientation. The preceding substitutions give the following sufficient widths. Here \(\epsilon=L\bmod2\). Every larger width of the same parity follows by padding.

| Radix and requirement | Variable pairs | Width |
| :--- | ---: | ---: |
| \(b\ge4\) | \(n\) | \(2n+4+\epsilon\) |
| \(b=3\) | \(n+j\) | \(2(n+j)+4+\epsilon\) |
| \(b=2\), odd | \(n+j\) | \(2(n+j)+5\) |
| \(b=2\), even | \(n+j\) | \(2(n+j)+10\) |

For the optional binary SGS condition add six to the two binary widths. For instance the [length-16 order-five seed](short_signatures.py) has six ones. It gives a strict collision at widths 36 and 37 for \(b\ge4\), 48 and 49 for \(b=3\), and 54 and 49 for even and odd binary widths respectively. These are sufficient sizes. In each case the next event histograms differ, since those histograms determine whether the input at time two is free.

For a lower bound on \(K_b(L)\) any unequal pair agreeing through \(k\) suffices, including pairs first differing beyond degree \(k+1\). The inequality \(n+j\le\lfloor3n/2\rfloor\) gives exactly the stated inverse \(n_C\). Choosing \(k=r(n_C)-1\ge1\) gives the required pair. For \(b\ge4\), if \(d_k\) is the shortest binary ambiguity, the first even and odd widths are exactly \(2d_k+4\) and \(2d_k+5\), by the equality already proved and degree-one reconstruction below width six.

The [Dudík and Schulman bound](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=3) and the upper bound of Krasikov and Roditty quoted [in the same paper](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=2) now give, with natural logarithms, in every base
\[
 \exp\left[\left(\sqrt{2\log 3/3}-o(1)\right)\sqrt{\log L}\right]
 \le K_b(L)\le O(\sqrt L).
\]
For a prescribed first difference at \(k+1\), the [common block construction](SHORT_SIGNATURES.md#the-common-block) gives in every radix a sufficient width of at most
\[
 \exp\left(\frac{(\log(k+1))^2}{\log 2}
              +O(\log(k+1)\log\log(k+2))\right).
\]
The extra constant factor for the two small bases is absorbed in the error term. These bounds compare the information needed on all legal inputs. They give no terminating substitute for a specified orbit.

Run `python -B -m research.radix_thresholds` from the project root. The checker compares the full signatures, integer additions, growth schedules and next histograms on both width parities, including a pair obtained by the common block construction. It checks palindrome times in the SGS cases.
