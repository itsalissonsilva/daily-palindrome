# Finite calculations accompanying the transfer argument

[Main argument](TENSOR_TRANSFER.md) · [One-step ranks](TENSOR_ENERGY.md) · [Moving boundary](TENSOR_WAVE.md)

The operator argument and the square-zero obstruction are independent of these computations. I used the earlier constructions to distinguish the rank of a scalar observable from the information needed to compose several additions. The results below are computer-assisted and have no Lean certificate.

## Seven width increases on the 196 problem

A checkpoint precedes a growth G. Let \(C\) take it to the next checkpoint. A return consists of G and zero to four stays S, by [WidthReturn](../formal/Continuum/WidthReturn.lean). A bad checkpoint has a free input among those stays. The [earlier calculation](TWO_ENDED_196.md#a-separation-after-seven-width-increases) excluded one seven-sum target.

**Stronger exclusion.** Suppose the width is at least 14 and the first two sums are 15 and either 2 or 11. If \(C^7\) begins with \(17,9,9,11,9,15\), the following table gives necessary restrictions. Positions start at zero.

| Seventh target sum | Possible initial third sums in the relaxation | Initial seven-sum strings in the relaxation |
| :--- | :--- | ---: |
| 0 | 2, 8, 11, 17 | 1,256 |
| 1 | 2, 8, 11, 17 | 1,256 |
| 18 | 0, 1, 4, 5, 8, 9, 10, 13, 14, 17 | 2,137 |
| All other sums | None | 0 |

For 18 the next growth gives outer sum 8 and seventh sum 15, followed by exactly one stay since the following outer sum is at least 16. That stay is protected. Consequently **any bad checkpoint with the six-sum prefix requires an initial third sum in \(\{2,8,11,17\}\)**. At time 4,002 on 196 the first three sums are \(15,11,12\). The table excludes the six-sum prefix altogether at its seventh return. It does not exclude other bad targets.

The third sum carries information. Starting at \(869501052240104857\) gives \(15,11,17\) and reaches the checkpoint \(9006470327017107120855998\) with seventh sum zero after 17 additions. A free input follows and the first palindrome occurs after 19 additions.

**Method.** The [checker](tensor_ancestry.py) stores at each leaf a bit set of the possible seventh target sums. At a column with input sum \(p\), low bit \(a\), desired high output \(b\) and inner high input \(e\), compute
\[
 (f,l)=\operatorname{divmod}(p+a,10),\quad
 (b',r)=\operatorname{divmod}(p+e,10).
\]
Require \(b'=b\). Read \(l+r\) on S and \(l+h\) on G with pending digit \(h\), replacing the pending digit by \(r\) on G. Pass \(f,e\) inwards. The initial bits are \(0,0\) on S and \(0,1\) on G with pending digit 1. At the seventh pair allow any continuation. At width 14 even an old center at this boundary gives one of the allowed choices. A real history therefore survives these tests. Some surviving strings need not have a compatible interior.

Start with all nineteen targets and apply the union of inverse relations for \(GS^k\), \(0\le k\le4\), seven times. Intern identical suffix trees and take Boolean union before doing any linear algebra. For the old target ending in 9 there are 67,682 possible source strings before imposing the first two sums. The numbers of distinct nonempty suffix languages and the ranks of their indicator matrices at successive cuts are

| Pairs read | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Nonempty suffix languages | 1 | 8 | 44 | 100 | 222 | 461 | 503 | 1 |
| Rank over \(\mathbb F_2\) and \(\mathbb Q\) | 1 | 8 | 44 | 100 | 222 | 206 | 19 | 1 |

The checker computes binary ranks by concatenating each node's nineteen child vectors expressed in a basis at the next cut. An odd minor remains nonzero over the rationals. Except at cut five this already attains the row or column bound. At cut five integer elimination gives the rational rank directly. A contraction factors through its space at each cut. Conversely, restricting a suffix function to a fixed next letter maps its span into the next span. Bases of those spans give an exact tensor train with minimum peak dimension 222 in this order. This pertains to the specified relaxed predicate.

## How much information does a short return need?

For the [alternating construction](RETURN_0001.md), take the recorded sixteen-pair itinerary starting at \((6,15)\) and require two actual pairs at the front of each middle. Time zero is a return to \((6,15)\). The [pullback program](tensor_return.py) recognizes all finite middles at time \(-k\) that pass the prescribed guards and show the prescribed two sums at every pair through time zero.

It propagates the low bit and stores, for each possible returning high bit, the target state and any pending digit. Reading a sum fixes the required outer high bit for each choice of inner bit. The even and odd end rules select the physically consistent path. Requiring the prescribed prefix also advances the target reader through that prefix. The eleven output bits represent an even end and ten doubled digits.

| Pairs back \(k\) | 0 | 1 | 2 | 3 | 4 | 5 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimized deterministic states | 4 | 8 | 190 | 195 | 122 | 279 |
| Binary Hankel rank | 3 | 6 | 101 | 67 | 77 | 153 |

Starting from the eleven columns of end tests, prepend letters until the binary span stops increasing. All states are reachable, so the resulting dimension is the rank of the matrix of prefix versus continuation tests. The program also checks the result against direct normalization for every choice of zero to two additional pairs after the required prefix and all eleven ends, with longer samples as a separate check. The phase changes between rows of the table. These data give no asymptotic rank estimate.

## A signed displacement obstruction at every future time

In the [nine-site wave](TENSOR_WAVE.md), \(a\) is the wave index at the start of the trimmed middle of length \(n\). Each GSSS round changes the padding on either side by \(d\), and \(n'=n+1-2d\). A lower bound on cumulative \(d\) would provide a seed. I obtained an upper bound of strictly negative slope on a set of states.

Take \(v=(a,p_0,p_1,p_2,p_3)\) when \(n\ge8\), with the four sums read from the start of the trimmed middle. Begin at \(v=(0,7,7,10,12)\). The [drift checker](tensor_drift.py) uses the nine retained wave sites followed by four sums. On each of the four additions it allows either high bit from the omitted interior. It normalizes both sides, pairing the preceding high digit on G, and retains all resulting thirteen-sum strings.

For every state reached, the first discrepancy with the next wave occurs after \(k\le9\) matches. Thus \(d=k-9\le0\), and four sums remain available. The true middle still has at least eight sites. Its own carry choices give a transition of this graph. Closing the graph gives **6,504 prefixes and 55,597 output records**, counted before merging records with equal next prefixes.

For an algebraic interpretation put \(A_{vw}(z)=\sum_{e:v\to w}z^{d(e)}\). The exponents in \(A(z)^t\) record all possible accumulated displacements. The checker constructs integer values \(0\le h\le7\) and verifies separately on every edge
\[
                     4d+3+h(w)\le h(v).
\]
Equivalently, with \(D_{vv}=z^{h(v)}\), all entries of \(z^3D^{-1}A(z^4)D\) have degree at most zero, a property preserved by every product. Summing along any path after entry gives
\[
     D_t=\sum_{j<t}d_j\le(7-3t)/4,\qquad n_t\ge n_0+(5t-7)/2.
\]

No finite supply of padding can satisfy the wave construction forever after entry. This is a result about that construction. The physical integer could still avoid palindromes by a different mechanism.

The [entry checker](tensor_basin.rs) iterated the exact symmetric middle with both ends included, testing membership before each round. All 34,013,781 normalized initial states with \(0\le n\le10\) enter the certified set by round 37. The latest entry times for initial lengths zero through ten are \(11,14,14,23,21,23,26,26,29,37,30\). For example \(a=6\) and middle \(6,5,2,2,14,2,2,5,6\) first enter after 37 rounds. Consequently a successful middle for this wave must **never** visit length ten or below, including transient visits. The calculation does not cover every longer middle.

## Reproduction

From the project root with Python assertions enabled, run

~~~powershell
python -B -m research.tensor_energy
python -B -m research.tensor_ancestry
python -B -m research.tensor_return
python -B -m research.tensor_wave
New-Item -ItemType Directory -Force .tmp | Out-Null
python -B -m research.tensor_drift --export .tmp/tensor_trap.txt
rustc -O research/tensor_basin.rs -o .tmp/tensor_basin.exe
.\.tmp\tensor_basin.exe .tmp/tensor_trap.txt
~~~

The last computation is needed only for the finite entry times. The inequality on the graph and the algebraic obstruction in the main note are independent of that census.
