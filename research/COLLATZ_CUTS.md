# What two-ended cuts can prove about 196

26 December 2026 · [Orbit proof map](ghi/H.md) · [Reproduction](collatz_cuts.py)

I found a way to exclude the entire family obtained by varying the positive number of inserted blocks in the [construction of the 1,055-digit control](196_CLOSURE_REVIEW.md). Every modified integer has a history of four additions, and no integer with the same mirror sums has a history of five. I also constructed another 1,055-digit control with twelve preceding additions. It reaches a palindrome in two further steps. The question for 196 remains open.

## What transfers from the paper

In [On the Relaxed Collatz Conjecture, §§1–3](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/main/paper.tex), the proof chooses the numbers of multiplications and halvings, then covers regions of the endpoint parameters by short legal cuts. One pair of cuts giving a soluble middle problem suffices because the theorem asks for a path. For decimal reverse-and-add, the number of growths between given widths is fixed, and so is the number of stays once the elapsed time is given. The corresponding [affine identity](ORDERED_ANCESTRY.md) is already available. With \(g\) growths, \(s\) stays and signed correction \(D\) from the actual carries, the mirror polynomials satisfy

\[
 Q-D=2^s(1+X)^g P.
\]

For exclusion I can choose how far to move the two ends, but I have to keep every possible predecessor on the right. I used that distinction to test a condition that applies to an entire family of candidate failures.

## An obstruction at depth five

Write \(T(n)=n+\operatorname{rev}_{10}(n)\). A row lists the sums of opposite digits, starting at the outer pair. Count the central digit twice. Let G mean growth by one digit and S unchanged width. A free row has all sums below 10. By the [palindrome criterion and overflow reduction](ghi/F.md#f1b), excluding every free row suffices for avoidance.

**Claim.** Suppose a decimal row of width at least 21 starts with

    17 9 9 11 9 15 9 10

and contains either of the following words anywhere among its first \(\lfloor w/2\rfloor\) sums.

    5 11 1 11 6 2 5 11 1 11 15 2 1 3 12 11 16 2 13 12
    5 11 1 11 6 2 5 11 1 11  6 2 5 11  1

Then the row cannot occur after five or more additions from any positive seed. In particular it cannot occur on 196, which has at most seven digits through step four.

**Finite proof.** The [checker](collatz_cuts.py) reads a pair at a time using the [column equations](first_depth.py). For a parent sum \(p\) and low incoming carry \(a\), write \(p+a=10f+l\). Given the high outgoing carry \(b\), try both high incoming bits \(e\) and require \(p+e=10b+h\) with \(0\le h<10\). The next carry bits are \(f,e\). On S the observed sum is \(l+h\). On G it is \(l+d\), with \(d\) the pending high digit, initially 1, replaced by \(h\) after the pair. Feed each recovered \(p\) to the next older layer at the same position.

1. At the edge start all 32 five-step schedules, with states \((0,0)\) for S and \((0,1,1)\) for G. Require a positive outer sum at **every** layer. Even the oldest row has at least 16 digits, so all eight pairs are available. The successive numbers of surviving stacks are 20, 110, 153, 156, 148, 140, 106 and 48. All 48 have chronological schedule **SGSSS**.
2. At the interior word I keep just the last four layers, GSSS, and allow all \(40\cdot4^3=2560\) boundary states. This includes the actual interface of every possible history. Each word leaves four states before its last symbol and none after it.

If the last observed pair reaches an odd parent center on G, the true bits satisfy \(e=a\) and \(f=b\), which the scan allows. Both computations may retain incompatible center choices. Emptying the larger set suffices for exclusion. The same growth schedule has to work at both locations, regardless of their separation.

## Why the bound is sharp

Use \(D_0=1000206827388999999095750\) and \(P\) the 131-term row at \(T^{290}(D_0)\). In its first half repeat positions 41 through 46 an extra \(e\) times, preserving the center and reflection. Indices start at zero. Call the result \(P_e\), and let \(Y_e\) be the integer obtained by one addition from any realization of \(P_e\).

The inserted block \(15,2,11,2,5,10\) begins and ends with the same pair of carry bits \((1,1)\) on S, so it inserts copies of \(11,6,2,5,11,1\) in the row of \(Y_e\). For every \(e\ge1\) the first forbidden word begins at \(44+6(e-1)\). For \(e\ge2\) the shorter word already begins at 44. Growth from \(Y_1\) gives a free row. Its input cuts 47 and 53 have the same state \((0,1,2)\), so repeating this block keeps the output free. Thus all these controls give a palindrome after two additions.

To construct four actual predecessors of \(Y_e\), I traced three stays back from \(P_e\). Write each carry pair as \(2a+b\), with the three layers newest first. The first 41 sums allow both of the first two states below, and one six-sum block realizes each arrow.

    (1,0,0) → (3,0,2) → (1,0,1) → (3,0,3) → (1,0,0)

Start at the first state for an even total number \(e+1\) of copies and the second for an odd number. Either possible exit, the first or third state, accepts the remaining 18 pairs up to state \((3,1,1)\). The central sum then evolves as \(18,16,12,6\) in chronological order. The checker constructs the oldest complete row with positive outer sum, splits its digits and replays it. Three stays reach \(P_e\), so the fourth reaches the exact integer \(Y_e\). The original \(Y_0=T^{291}(D_0)\) has a genuine SGSSS suffix and escapes the obstruction.

## A control with a longer history

I changed the row at time 279 of the same seed \(D_0\), inserting 462 copies of the sum 12 before position 46 and reflecting the insertion on the other side. Split each pair with the larger half toward the leading digit, then take twelve additions to reach \(Y^*\). This gives at least twelve predecessors. I have not determined the maximum depth.

| Checkpoint | Width | Residue mod 99 | Outer sum | Stays after growth | Maximum sum after growth | Palindrome two steps later |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| \(T^{2516}(196)\) | 1055 | 55 | 17 | 1 | 18 | No |
| \(Y_{77}\) | 1055 | 55 | 17 | 1 | 9 | Yes |
| \(Y^*\) | 1055 | 55 | 17 | 1 | 9 | Yes |

The first 44 sums of \(Y^*\) agree with the **unmodified control** \(Y_0\). The actual 196 row starts with 17, 13 and already differs at the second sum. All 74 distinct marked length-four growth-code windows of \(Y^*\) occur at growth checkpoints of 196 between times 2,115 and 3,380, using the [same encoding as before](closure_control_196.py). They need not occur together. This rules out excluding the new control by a position-independent list of forbidden four-letter windows while keeping all those checkpoints. A requirement of twelve previous additions together with that window test still admits it.

## When bounded cuts reduce to an ordinary invariant

The following argument concerns the proposed transfer to 196. It places no restriction on the theorem in the linked paper.

Let \(F\) advance a legal complete row by one addition and take the row at \(T^{2115}(196)\) as the [anchor](Anchor196.lean). A folded row records each pair once and ends with an even-width marker or the doubled central digit. Fix a finite collection of regular tests on these words and write \(c(x)\) for their joint result, the color of \(x\). Include the free-row test and the next width increment. Suppose a certificate marks triples \((x,y,t)\) to exclude \(F^t x=y\). Membership depends only on the two colors, both exact widths and \(t\), with arbitrary dependence on these data. In particular it can use the exact growth and stay counts. Assume the following.

* Every triple from the anchor to any free row at any nonnegative time gap is marked.
* For a fixed \(K\ge1\), all marked triples with \(t\le K\) have been checked to exclude equality.
* For every longer marked triple there are \(0\le i,j\le K\) with \(0<i+j\le t\) such that every \(z\) satisfying \(F^j z=y\) gives a marked triple \((F^i x,z,t-i-j)\). The cut may depend on the actual rows.

**Claim.** A regular one-step invariant containing the anchor and excluding all free rows then exists.

**Proof.** Give each row its profile of colors from the present through the next \(K\) steps. A profile class is regular because a single addition is a finite transduction on folded rows, so bounded preimages of regular tests are regular. The set of widths of a class is ultimately periodic. To see this, replace each pair letter by two unary symbols, the odd center by one and the even end marker by none. A finite automaton on the resulting unary language eventually cycles. Use one common threshold and period for the finitely many profiles.

Refine each profile by exact width below the threshold and by width modulo the period above it. Draw an arrow between two refined classes when a genuine one-step transition joins them. On any graph path from the anchor, propagate its exact width by the recorded growth bits. Every vertex admits a representative of its assigned width by periodicity and the arrow definition. Adjacent profiles overlap, so a representative at any position realizes the next \(K\) colors and widths along the path, up to its end.

If such a path ended at a free vertex, its endpoint data would be marked. Consider a shortest subpath with marked endpoint data, of length \(t\). For \(t\le K\), replay from a representative of the initial vertex. The result has the terminal color and exact width, contradicting the short check. Otherwise take any representative \(x\) at the start and one \(u\) at position \(t-K\), both at the assigned widths. Set \(y=F^K u\). The triple is marked. For the chosen cut, \(z=F^{K-j}u\) is a genuine predecessor and \(F^i x,z\) have exactly the data of the trimmed subpath. Its endpoints are marked, contradicting minimality. The union of the reachable classes is therefore regular, closed and safe.

This leaves room for a shorter proof using cuts. To gain expressive strength over [finite classifiers](STRUCTURAL_PROOF.md) I would try a relation comparing the two ordered words directly. For instance, at a proposed failure I would retain the same carry choices in the exterior and center and compare the residual \(Q-D\) coefficient by coefficient with the binomial transform of the earlier row. The unresolved step is to give rules that shorten every surviving comparison or exclude it, including comparisons at arbitrarily large widths. The five-step obstruction handles one family only.

## Reproduction

Run the following from the repository root with assertions enabled.

~~~powershell
python -B -m research.collatz_cuts
~~~

The program checks the boundary transitions for the entire repeated family and replays the integers for 0, 1, 2, 3, 4 and 77 insertions. It also checks that the two [882-digit substitutes](spectral_twins.py) already fail to have a single parent row, after reading five and fifteen pairs respectively. These are Python checks and mathematical arguments. I have not formalized the new claims in Lean.
