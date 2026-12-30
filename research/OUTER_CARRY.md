# The reverse carry at the decimal edge

19 December 2026 · [Checker](outer_carry.cjs) · [Certificate and examples](outer_carry.json) · [Earlier candidates](frame15_n26.json)

**Decimal Lychrel existence remains open.** The missing carry observed in the five long-lived candidates is avoidable as the first failure at arbitrarily large widths. The decision for that transition depends on just five outer mirror sums once the preceding pair is known to have succeeded. A valid four-pair periodic exterior actually supplies the bit with a strict inequality. The remaining issue is whether a single finite reflected center can keep supplying all required bits as it evolves.

I use the indexing and forced exterior of [Three boundary sums](THREE_BOUNDARY.md). A pair consists of growth G and stay S. In units-first order let p be the row of opposite digit sums before G, q the row before S, and y the next growth input. The four triples, in cyclic order starting at D, are

    D = (17,13,14)   A = (17,5,0)   B = (17,6,11)   C = (17,8,17).

The names denote phases of GS in this note. They have no connection to the centers named A, B and C in the separate GSSS construction. Perpetual GS implies this cycle eventually. A finite seed following the cycle forever would suffice for decimal existence by [alternation](DECIMAL_CONSTRUCTION.md).

## 1. A sharp decision at D

Columns start at zero. On growth write f and b for outgoing forward and reverse carries and set u = p+f−10b and v = p+b−10f at each column. The join is q_i = u_(i−1) + v_i away from the edge. For p other than 9, u and v both equal p reduced by 9 if high. At p = 9, v is in {9,10} after a low reset and in {−1,0} after a high reset. The two codes swap −1 and 10 and otherwise agree.

On the stay let F and H denote the outgoing forward and reverse carries. At D we have q starting with (8,12,9), so with r = H₃ the next triple is exactly

    (17, 4+r, 9(1−r)).

The stay at column 3 sends the reverse bit into column 2. The first q other than 9 from column 3 to the right decides r. A string of 9s might appear to make this a test of the entire number.

**Theorem.** Suppose the preceding pair took C to D, and the D input has width at least 7. Put x = p₃ and z = p₄ at D. Then r = 1 precisely in the following cases.

| x | Condition on z |
| - | - |
| 5 through 8 or 14 through 18 | Any |
| 4 | z ≥ 5 |
| 13 | z ≥ 15 |

All remaining reachable cases give 0. The rule applies to failure as well as success. It assumes no infinite orbit, return clock, periodic center or lower bound on the number of future good pairs.

**Proof.** At D, q₃ = 5+v₃. If x is 9 its left neighbor is high, so q₃ ≤ 5. For other x the threshold is immediate except at 4 and 13. Both give q₃ = 9 and u₃ = 4.

To resolve the ties, use Q, U, V for the preceding pair at C. There Q₃ = 8+V₃, F₂ = 1, and H₃ = 1 because the output is D. Thus F₃ = 1 as well, and x = 2Q₃−19+H₄.

* If x = 13, then Q₃ = 16, U₃ = 8 and H₄ = 0. Hence 7 ≤ Q₄ = 8+V₄ ≤ 9. The possible z are 15 through 18 or 9. At D the former give q₄ ≥ 10, while the 9 follows a high sum and gives q₄ ≤ 4.
* If x = 4, then Q₃ = 11, U₃ = 3 and H₄ = 1. Now 9 ≤ Q₄ = 3+V₄ ≤ 13 and z ranges from 0 to 8. At D, q₄ = 4+z. Only z = 5 is unresolved. In that case Q₄ = 12, U₄ = 9 and H₅ = 0. Therefore Q₅ is 8 or 9, giving p₅ in {17,18,9}. Each makes q₅ ≥ 13 because the preceding D sum is a low 5. The bit is 1.

The n = 26 survivors had x = 3, 3 and 1 at their first deviation. All three had already lost the carry at column 3, before a more distant digit could change it. Changing only z or a deeper entry at this instant cannot repair them. An earlier change has to alter x.

**Sharpness.** Begin at C with either (17,8,17,12,8,2) or (17,8,17,3,9,0,0). The next rows begin respectively with (17,13,14,4,4) and (17,13,14,4,5,9). The first four sums coincide and the answers differ. Any sufficiently long symmetric completion works, so the fifth sum is necessary in general.

## 2. All four phases

In each row the required reverse bit H₃ is also the known forward bit F₂. A wrong bit changes the next triple as follows. The history column counts successful pairs immediately preceding the test. Width 15 at the tested row suffices throughout this table.

| Phase | q₀ through q₂ | Required H₃ | Wrong triple | History | Sums needed, including the triple | Further pairs until outer 17 is lost, at most |
| - | - | -: | - | -: | -: | -: |
| D | 8,12,9 | 1 | 17,4,9 | 1 | 5 | 5 |
| A | 8,13,5 | 0 | 17,6,12 | 1 | 4 | 7 |
| B | 8,14,8 | 0 | 17,8,18 | 3 | 9 | 5 |
| C | 8,16,16 | 1 | 17,13,13 | 4 | 9 | 6 |

At A, q₃ = v₃. The preceding D pair has q₃ at most 14, so p₃ at A is at most 10. A 9 at this site requires the preceding q₃ to be 14 with H₄ = 0. The preceding u₃ is then 9, so q₄ in that pair lies in {8,9}. Hence the current p₄ lies in {9,17,18}. If the 9 at column 3 transmits a high reverse growth bit, the current q₃ is 10. Otherwise p₄ must itself be a 9 transmitting a low bit and the current q₄ is 18. Either way H₃ = 1. All other reachable values of p₃ give 0.

### Verifying the longer ties

For B and C the checker propagates a finite strip of the known past, extending one more column inward only while the present q stays equal to 9. A cut of each earlier pair records (u,f,F,h,M), where h is the reverse stay input from the next column and M is the allowed set of reverse growth inputs. At the cut after column 2 the four states are

    (5,1,1,1,*)   (0,0,0,0,*)   (2,1,0,0,*)   (8,1,1,1,*).

Here * permits both bits. The next raw sum p and a reverse input b' give b = [p+b'≥10], which must belong to M. Compute q = u−f+b+((p+f) mod 10). Choose reverse stay input h' and impose [q+h'≥10] = h. The output is ((q+F) mod 10) + ((q+h') mod 10). This output must be the next pair's input in that same column. Updating the cut repeats these equations one column deeper.

At the current time a tie requires an ordinary code equal to 9 minus the previous code. These codes alternate between 7 and 2 at B, or 1 and 8 at C. At a raw 9 the preceding raw sum is a reset, so the sign of q−9 is already determined by which side of 9 that reset lies on. No deeper input can reverse it.

The computation retains all compatible earlier paths. It merges equal cut tuples only at the same current word. Each first decisive column marks an answer on a prefix tree. At a tie, possible answers are the union over the next branches. A subtree with just one answer requires no further columns. The surviving counts at successive ties, including extinction, are

    B   5  2  4   4  17  12  4  0
    C   7 26 57  44  47  13  0

In both trees six letters after the initial triple suffice to decide the answer. The JSON field `rules` records each tied prefix and the raw values that decide low or high at its next column. Branches absent from the tree are unnecessary under the history hypothesis.

### Why nine sums can be necessary

The checker gives physical initial prefixes for both possibilities in each phase. These examples share the first eight sums at the time of the test.

| Phase | Current columns 3 through 8 | H₃ |
| - | - | -: |
| B | 7,2,16,2,7,11 | 0 |
| B | 7,2,16,2,7,5 | 1 |
| C | 10,8,10,17,1,8 | 1 |
| C | 10,8,10,17,1,0 | 0 |

To verify independence from the rest of the seed, discard the trailing 9s of a guaranteed prefix. If its last reset is at j, the matched output includes columns through j on growth and through j−1 on stay. The reverse bit leaving j is fixed, so the high digits through j−1 and the low digits through j agree. The growth alignment explains the one-column difference. The examples use this argument through the prescribed past, then check one even and one odd completion by integer addition. Sharpness refers to the indicated past length, without a claim about indefinitely extendible histories.

### Cost of a missed bit

From a wrong triple, admit both incoming reverse bits on each of G and S independently and retain outputs with outer sum 17. Every physical continuation before loss of 17 is included. The four sets die after the numbers of pairs shown in the table. In particular the D bound is attained by suffix 1635, which misses at addition 56 and has outer 16 at addition 66. This is a loss of the alternating construction. It makes no prediction of a palindrome at that time.

## 3. Can the carry keep coming?

There are two separate tests here. The column equations admit a perpetual supply on a half-line, and the D loss is avoidable as the first failure of a finite seed. The stronger claim of an endless physical orbit is still undecided.

**Four-pair return.** Suppose the first five columns and their cuts repeat every four pairs. Run one column of the cut equations in section 2 with its fourth output equal to its first input. At column 3 the only possible words, in D,A,B,C order, are

    (5,2,4,13)   (6,4,9,4)   (8,7,14,14)   (14,1,2,8)   (15,3,7,18).

On appending one further returning column the counts of possible continuations are 6, 0, 0, 4 and 0. Consequently both viable cases have u₃ = 5 at D. The decisive q₃ is exactly 10, independent of any more distant stay carry. The established [periodic exteriors](DECIMAL_CONSTRUCTION.md#2-a-family-with-a-uniform-proof-for-every-duration) realize both histories on half-lines. This statement assumes the short clock. The forced triple alone does not imply that clock for deeper positions.

**Arbitrarily many successful D tests.** The same earlier construction with k repeats gives 80k additions of controlled GS behavior. Its guaranteed prefix contains the outer triple for all those steps. Hence no absolute time bound can force the D loss over all widths.

**An unbounded family with a different first failure.** I took the k = 1 control from [mixed_seam.py](mixed_seam.py) and retained its first 215 mirror sums. Call this word P, stored in `otherExit.prefix`. Take any symmetric middle X of sums from 0 to 18 with an even central sum when needed. Start with

    P X reverse(P).

Every width at least 430 is allowed. The split into ceiling and floor halves gives ordinary decimal digits with a nonzero leading digit. Apply the guaranteed-prefix rule from section 2 at every addition. The computation uses only P and proves that the triples agree for pair inputs 0 through 187. There are 47 successful D to A transitions. At pair 188, after 376 additions, the first incorrect triple is (17,13,13) in place of (17,13,14). The failure was C to D. The proof fixes the time, while the width and the entire middle are arbitrary. It does not assert that the first C loss can be delayed arbitrarily in this family.

## 4. Why the local test cannot certify itself

**Theorem.** No nonempty collection of phase-labelled prefixes of nine sums with the specified triples is closed under a GS pair for every sufficiently long physical completion of each prefix. This includes rules that retain only a subset of these positions. It leaves open restrictions on the interior, longer prefixes and conditions on past states.

**Proof.** Any such collection would be closed when we append either three 0s or three 18s before an arbitrary long symmetric completion. For both choices the guaranteed-prefix calculation determines the next nine sums. Take a terminal strongly connected component of the resulting finite graph. It is closed under both choices, and every vertex in it lies on a two-sided path of triples.

Starting with the four cuts at column 2, build the possible paths through column 8. Each time edge is labelled by its cut. When appending a column, split its source by the current raw sum and its destination by the output sum. This enforces the common sum at consecutive times. Remove vertices without an incoming or outgoing edge. A two-sided path survives every such operation. The path may use fresh boundary choices on each pair, as required for this closure question.

Project onto the nine sums, counting each prefix once in each phase. Remove a prefix if either of the two completions fails the required transition or produces a prefix already removed. The four counts start at (34381,34227,33509,33779), with total 135896. After nine rounds they are (46,0,0,3), after ten (0,0,0,3), and after eleven all zero. A closed component would survive every round, which is impossible.

The two completions used at successive rounds can be incompatible with one another on an actual orbit. The deletion proof rules out an invariant that ignores those correlations. Using it to exclude every finite seed would be invalid.

## 5. Reproduction and remaining question

From the repository root run

    node research/outer_carry.cjs

The exported function `predict(p)` takes the first nine sums in units-first order, with the history and width assumptions of section 2. It returns the phase, the number of sums read, the actual and required bits and whether the transition passes. The checker compares 264 predictions with ordinary decimal addition, using the three n = 26 trajectories and a 430-digit completion of P. These tests include each first failure.

The [program](outer_carry.cjs) rebuilds the tables and compares them with [the saved results](outer_carry.json). It also checks the earlier n = 26 seed data. The finite graph and decimal computations are computer-assisted. The five-sum rule has a direct proof in section 1.

For a seed entering the four phases, the table turns indefinite survival into avoidance of a fixed set of forbidden prefixes after four successful pairs and sufficient width. Each next test needs at most nine sums. To advance the search I would retain the constraints between successive inputs from column 9 onward. For each proposed returning interior the missing proof is a nonempty family of such inputs realized by the same evolving symmetric middle. The negative closure test explains why freely reselecting the middle at each pair cannot prove that claim. Neither the n = 26 examples nor the counterfamily supplies such a middle.
