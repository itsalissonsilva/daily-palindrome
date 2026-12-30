# Backward reconstruction across two growth and stay pairs

17 December 2026 · [Results](multi_results.json) · [Search](multi_return.rs) · [Input preparation](prepare_multi.py) · [Audit](multi_audit.py)

I searched for a prefix of mirror sums \(A\) with \(n=20,\ldots,27\) satisfying
\[
 X_0=A,\qquad X_{48}=A I_0^2,\qquad
 I_0=(9,11,14,12,14,11,9,7,4,6,4,7).
\]
Here \(X_j\) is the prefix after \(j\) growth and stay pairs, so \(X_{48}=T^{24}(A)\) takes 96 decimal additions. I used the phase-zero five-position center and began with clock \(b=1\). I then allowed \(X_{48b}=A I_0^{2b}\) for any positive integer \(b\). By the [insertion argument](EXCEPTIONAL_DYNAMICS.md#6-insertion-a-finite-return-criterion-and-real-decimal-seeds), a physical return would give a decimal Lychrel number.

**I found no witness.** I finished the unrestricted search at lengths 20, 21 and 22 for every positive clock. The searches at lengths 23 through 27 have open cases even at the shortest clock. All exclusions here rely on the [filter necessity argument](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/proofs/FILTER_NECESSITY_PROOF.md), the existing left and right lookup tables and the [suffix layers](UNRESTRICTED_RETURN.md). I checked the input hashes and reused these tables. The results are computational and concern this one return condition. They leave other starting phases, other centers and the orbit of 196 undecided.

## What the second pair constrains

At a cut after column \(j\), let \(z=(u,F,R)\) describe the last pair, where \(u\) is the growth code at \(j\), \(F\) is the outgoing forward stay bit and \(R\) is the reverse stay bit entering from the right. Let \(w\) describe the preceding pair at that same cut. I keep the relation of possible \((z,w)\) because both pairs must use the same intermediate row \(X_{47}\).

For an output sum \(y\), the single-pair inverse \(D(z,y)\) consists of the states
\[
 (q-\tau(u),\ell,\lfloor(q+R)/10\rfloor)
\]
for which \(0\le q\le18\), \(\ell\in\{0,1\}\), \(-1\le q-\tau(u)\le10\),
\[
 \lfloor(q+\ell)/10\rfloor=F,\qquad
 (q+\ell)\bmod 10+(q+R)\bmod 10=y .
\]
The involution \(\tau\) exchanges \(-1\) and \(10\) and fixes ordinary codes. An ordinary \(u\) permits the raw sums \(L(u)=\{u,u+9\}\). For either exceptional code, \(L(u)=\{9\}\). Thus the next relation to the left is the union, over current pairs of states, of
\[
 D(z,y)\ \times\ \bigcup_{a\in L(u_z)}D(w,a).
\]
Some lifts can disagree with neighboring growth carries. Keeping them enlarges the search and every actual two-pair trajectory remains in the relation.

At the very end \(X_{46}\) is shorter by one sum. The last pair has \(z=(8,1,0)\), so the last sum of \(X_{47}\) is 8 or 17. The preceding pair exposes \(q=x-10\) for the last raw sum \(x\) of \(X_{46}\) and gives \(2q+\ell+1\). These alternatives give \((x,\ell)=(13,1),(18,0)\). Reading the final 7 of the output gives \(z'=(5,1,1)\) and \(w'\) equal to \((4,1,0)\) or \((9,0,0)\). Reading the other 23 inserted sums leaves precisely the following possibilities in the relaxed relation at the original cut.
\[
 z=(8,1,0),\qquad
 w\in\{(-1,1,0),(4,0,0),(5,1,1),(8,0,1),(10,0,1)\}.
\]

## Joining to the physical edge

I evolved each of the 2,410,282 left-table words by one pair, allowing both incoming reverse bits at column 11. The reverse growth bit can affect the retained columns only when the last raw sum equals 9. I kept the 4,540,562 labelled edges whose destinations also belong to the table. Every true return traces a closed walk of length 48 there, since the first eleven sums are unchanged at the return.

For each two-edge path I indexed its destination by the two labels at the cut after column 10. This gives 4,587,689 distinct triples of destination and labels. I scan the prescribed output from the right to that cut and require a matching pair of labels. For overlapping ends I check the shared sums once. For a gap I extend the right side by each value from 0 through 18. Duplicate ways of reaching one complete prefix are counted once.

A second test works forward on the known tail. At each growth I omit the first join, which could depend on missing sums. The exposed value on the first growth restores one position. The two growths therefore lose one position per frame in total. I allow all possible incoming forward carries, check the center requirements, then require the final ten known entries to be in the next suffix layer. Failure for all carry choices rules out every completion. In the accelerated run I group left words by columns 10 and 9 and apply this test to whole groups. Full replay uses the physical carries, checks the necessary suffix at every frame and compares all raw sums if it reaches frame 24.

## Complete searches

The first run used the layers for a return at exactly 24 frames.

| Length | Distinct prefixes replayed | Last frame passed with its suffix test | Count passing that frame |
| -: | -: | -: | -: |
| 20 | 8,815,555 | 8 | 1 |
| 21 | 110,653,075 | 10 | 1 |
| 22 | 68,688,766 | 10 | 5 |

These counts measure work after pruning. Group rejection at length 22 explains the smaller replay count. A failed suffix test can precede physical failure, so the depths measure progress toward this return. The audit checks that the sorted suffix intervals cover all 8,193 indices exactly once at each length.

At length 18, using only the final pair with the physical left graph leaves 301,355 candidates. Two pairs leave 53,574. The two-pair run also reproduces the length 19 exclusion with 672,578 replays. For the first 128 suffixes at length 21, grouping reduces replays from 1,405,142 to 144,408 with identical counts from frame two onward.

## Extending the exclusion to every positive clock

Consider a phase-zero return \(T^{24b}(A)=A I_0^{2b}\) with integer \(b\ge1\). The two-pair relation above already equals the five displayed possibilities after scanning the first tile from the right. Applying one whole tile to those five states gives precisely the same relation. Induction removes the dependence on the number of tiles. The left word still closes, this time after \(48b\) pairs, so the two-edge index is unchanged.

The suffix calculation needs a separate argument. Let \(D_p\) be the ten-sum domain of [the suffix calculation](return_suffix.cjs) at phase \(p\), including its one-pair inverse condition. Let \(P_p(B)\) be the subset of \(D_p\) with at least one relaxed successor in \(B\). This is a necessary condition on the current suffix whenever \(B\) contains all possible next suffixes. At time zero the last pair of the proposed return supplies the inverse condition through the repeated tiles. At positive times the actual preceding pair supplies it. The right-table survival condition follows from insertion, which would extend a genuine return indefinitely.

Let \(C\) replace each raw sum \(x\) by \(18-x\). The eight input domains satisfy \(D_{p+4}=C D_p\) as sets, with phase indices read modulo eight. For a decimal scan, replacing \(q\) by \(18-q\) and the bit \(e\) by \(1-e\) replaces \(q+e\) by \(19-(q+e)\). The digit is complemented to nine and the outgoing bit is reversed. The free incoming digit can likewise be complemented, the exposed sum is complemented to 18, and the closing target changes from \(g\) to \(9-g\). Both polarities and the required carry bits switch. Thus the relaxed transition commutes with phase shift and complement, giving
\[
 P_{p+4}(CB)=C P_p(B).
\]

Write \(L_r\) for the original 24-frame layer at time \(r\). The checked finite identity is **\(L_4=C L_0\)**. Define \(U_p=L_p\) for \(0\le p<4\) and \(U_{p+4}=C U_p\). Since \(L_p=P_p(L_{p+1})\) for the first four phases, the identity at 4 and the conjugacy give
\[
 P_p(U_{p+1})=U_p \qquad (p\bmod 8).
\]
The final ten sums of the tile belong to \(U_0\). Working backward from time \(24b\) shows that **every true return uses suffixes in \(U_{r\bmod 8}\) at every time \(r\)**. This induction only gives a necessary condition. The periodic sets have sizes 8,193, 13,586, 36,766 and 18,733, repeated twice.

I checked the finite identities in [the clock calculation](multi_clocks.cjs). The original layers agree with the periodic ones through frame six. At frame eight the relaxed graph from \(U_0\) can reach two endings outside \(L_8\), and 8,169 initial endings have some relaxed path leaving the original layers by frame eleven. I therefore repeated the full small-width calculation with the periodic sets. The old 24-frame exclusions alone would not justify the longer-clock claim.

For this computation a survivor at frame 24 would require further analysis even if it missed the one-block identity. I require the count reaching frame 24 to be zero. A return of any positive clock would have survived at least these first 24 frames.

With the periodic sets the complete searches at lengths 18 through 22 replayed 53,574, 672,578, 8,815,555, 15,876,180 and 68,688,766 prefixes, respectively. I used grouped rejection also at length 21 on this pass. The last passing frames were 6, 6, 8, 10 and 10. No prefix passed eleven frames with the necessary conditions. This includes an independent search at length 18, also [reported by the other investigation](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/PROGRESS.md).

### Consequence for the other starting phases

Let \(d=(-t)\bmod8\) with \(0\le d<8\). If an initial prefix at phase \(t\) gives a return after \(24b\) frames, evolve it \(d\) frames to get \(B\) at phase zero. By insertion, advancing the returned word by those same \(d\) frames gives \(B I_0^{2b}\). Thus \(B\) is a phase-zero return of length \(n+d\). This excludes all cases with \(18\le n+d\le22\) directly. Combining this result with the previously reported phase-zero exclusions through 17, a necessary lower bound is \(n\ge23-d\). For example, a phase-seven return must have at least 22 sums and a phase-six return must have at least 21. This transfer uses only the phase-zero result and can be weaker than a direct search at an individual phase.

## Longer lengths

A width-independent consequence follows by applying six local extensions before asking where the physical boundary is. Of 8,193 possible ten-sum endings, the numbers admitting at least one locally compatible extension at depths zero through six are 8,147, 7,256, 6,353, 5,849, 5,520, 5,352 and 5,191. This excludes **3,002 endings at every length of at least 17** for every positive clock because the first six layers agree. A 16-sum tail then has a cut to its left, and the actual incoming bits must be among those tested. The remaining endings can still fail at the exterior or during replay.

At lengths 23 through 27 I tried up to 64 distinct complete prefixes per ending and length. I visited the tile-aligned middle value first and then the remaining values in cyclic order. I traversed the compatible left lists with a stride coprime to their total length and removed duplicate words. If a quota is reached, unexplored choices can remain. If the count is below quota, the traversal has exhausted all branches for that ending.

| Length | Sampled prefixes | Best frame in sample | Selected ending index | Replays for that entire ending | Best frame for that ending | Endings still open |
| :- | -: | -: | -: | -: | -: | -: |
| 23 | 396,416 | 7 | 3,571 | 16,881 | 11 | 5,167 |
| 24 | 370,240 | 8 | 4,280 | 606,491 | 10 | 5,189 |
| 25 | 351,872 | 9 | 2,334 | 33,984 | 9 | 5,189 |
| 26 | 341,952 | 10 | 6,427 | 5,643,206 | 12 | 5,189 |
| 27 | 332,096 | 10 | 6,229 | 5,428,520 | 13 | 5,188 |

I selected the ending of the first prefix reaching the best depth at each length and reran that ending without a quota. At length 27 a single prefix passed thirteen frames with their suffix tests. None passed fourteen. For each of the five sampled examples I verified the raw sums with the Python frame map and ordinary integer reverse-and-add through the first failure of the suffix test. Each example still met the physical center rule on that frame.

I also exhausted indices 0 through 63 at length 23 and every prefix with the last ten sums of the tile (index 6,568) at lengths 22 through 26. The latter search let every earlier sum vary. At length 26, nine out of 8,778,780 replays passed frame twelve and none passed thirteen. All these longer searches used the 24-frame layers. The open counts include the six-position exclusion even when it overlaps the left word. I combined the separate passes by suffix index, counting an ending once even where the searches overlap. An open ending tells us that the search is incomplete there, with no estimate of the probability of finding a witness.

## Reproducing the computation

From the repository root, use the same checkpoint directory as in [the earlier search](UNRESTRICTED_RETURN.md). Create `.tmp` if necessary. The first step rebuilds the local suffix layers and can be omitted if the verified file exists. The Rust tests check the inverse against direct thresholds and check a 373-digit control at every one of 183 cuts across the last two pairs. The control gains two tiles but misses 72 of the original sums.

~~~powershell
node --single-threaded research/return_suffix.cjs .tmp/our_lattice.json
python -B -m research.prepare_multi
rustc --edition=2021 -C opt-level=3 -C codegen-units=1 research/multi_return.rs -o .tmp/multi_sweep.exe
rustc --edition=2021 --test research/multi_return.rs -o .tmp/multi_tests.exe
.tmp/multi_tests.exe --test-threads=1
python -B -m unittest tests.test_return_inverse tests.test_global_cut
.tmp/multi_sweep.exe s18 18 19 20 21:0:128 | Tee-Object -FilePath .tmp/multi_a.jsonl
.tmp/multi_sweep.exe 21:128:1024 21:1024:2048 21:2048:3072 21:3072:4096 21:4096:5120 21:5120:6144 21:6144:7168 21:7168:8193 | Tee-Object -FilePath .tmp/multi_b.jsonl
.tmp/multi_sweep.exe f21:0:128 f22:0:128 w22 w23 w24 w25 | Tee-Object -FilePath .tmp/multi_c.jsonl
.tmp/multi_sweep.exe f22:128:512 f22:512:1024 f22:1024:1536 f22:1536:2048 f22:2048:2560 f22:2560:3072 f22:3072:3584 f22:3584:4096 f22:4096:4608 f22:4608:5120 f22:5120:5632 f22:5632:6144 f22:6144:6656 f22:6656:7168 f22:7168:7680 f22:7680:8193 | Tee-Object -FilePath .tmp/multi_d.jsonl
.tmp/multi_sweep.exe census | Set-Content -Encoding ascii .tmp/multi_census.json
.tmp/multi_sweep.exe sweep 64 .tmp/multi_ranges.json | Tee-Object -FilePath .tmp/multi_sweep.jsonl
.tmp/multi_sweep.exe f23:0:64 w26 | Tee-Object -FilePath .tmp/multi_extra.jsonl
.tmp/multi_sweep.exe f23:3571:3572 f24:4280:4281 f25:2334:2335 f26:6427:6428 f27:6229:6230 | Tee-Object -FilePath .tmp/multi_follow.jsonl
node --single-threaded research/multi_clocks.cjs
python -B -m research.prepare_multi long
Push-Location .tmp/long_clock
try {
    ..\multi_sweep.exe 18 19 20 f21 | Tee-Object -FilePath ../multi_long.jsonl
    ..\multi_sweep.exe f22:0:1024 f22:1024:2048 f22:2048:3072 f22:3072:4096 f22:4096:5120 f22:5120:6144 f22:6144:7168 f22:7168:8193 | Tee-Object -FilePath ../multi_long22.jsonl
} finally {
    Pop-Location
}
python -B -m research.multi_audit
python -B -m unittest tests.test_multi_return
~~~

The plain search uses two pairs. Prefix `s` selects the one-pair control, `f` groups left words for lengths of at least 21 and `w` also fixes the last ten sums to the tile ending. The arguments `fN:i:j` cover sorted suffix indices from `i` inclusive to `j` exclusive. A match prints the prefix and halts for verification. A batch only counts after its full result line is written.

The [saved coverage](multi_results.json) includes the replay histograms, the additional exact intervals and the outcome per suffix. Each row of `by_suffix_rle` gives a run length, the greatest local depth through six (or negative one for immediate rejection), then the five sample counts in increasing order of prefix length. Counts from different passes can overlap. Use `python -B -m research.multi_audit pending 23 64` to list remaining intervals of up to 64 endings from that file without running the solver. To incorporate new completed intervals, append their JSON lines to the local extra log and repeat the audit with the raw logs present.
