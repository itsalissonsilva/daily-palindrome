# A backward test for the unrestricted decimal return

17 December 2026 · [Results](return_results.json) · [Inverse](return_inverse.py) · [Suffix graph](return_suffix.cjs) · [Search and exact counts](return_join.cjs)

I searched for a physical phase-zero prefix satisfying \(T^{24}(A)=A I_0^2\), with \(I_0=(9,11,14,12,14,11,9,7,4,6,4,7)\). The unrestricted search allows arbitrary middle entries and imposes no designated exterior, spatial pin, carry pulse or complement symmetry. This condition would suffice for decimal existence by [insertion](EXCEPTIONAL_DYNAMICS.md#6-insertion-a-finite-return-criterion-and-real-decimal-seeds). I have no witness. The result below concerns this return family and has no direct implication for 196.

## Why the terminal triple is forced at the original width

The independent [boundary table](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/checkpoints/exact_boundary_theorems.json) limits the last three sums to \((6+9a,4+9b,7)\) with \(a,b\) binary. I used the final growth and stay to distinguish the four possibilities. This step does not require inserting a tile into the starting prefix.

Write \(u_j\) for the growth code, \(F_j\) for the forward carry out of the stay at column \(j\), and \(R=H_{j+1}\) for the reverse stay bit arriving from the right. The join is \(q_j=u_{j-1}+\tau(u_j)\), where \(\tau\) swaps \(-1,10\) and fixes 0 through 9. Given the output \(y_j\) and state \((u_j,F_j,R)\), the preceding forward bit is \(\ell=(y_j\bmod2)\mathbin{\mathrm{xor}}R\). For each \(H_j\in\{0,1\}\) calculate
\[
 q_j=(y_j-\ell-R)/2+5(F_j+H_j),\qquad u_{j-1}=q_j-\tau(u_j).
\]
Require the two decimal thresholds, \(0\le q_j\le18\) and \(-1\le u_{j-1}\le10\). Continue with \((u_{j-1},\ell,H_j)\). I retain every possibility at a branch. This is necessary for an actual predecessor. A code sequence can still fail to have a compatible lift to raw sums.

The phase-seven closing conditions give the starting state \((8,1,0)\) at the right end of the return. Scanning one complete tile from the right gives exactly this state again. The same holds after two tiles. The last 7 of \(A\) then gives \((5,1,1)\). A preceding 13 would require \(q=16\) and \(u_{\rm prev}=11\), outside the code alphabet. A 4 gives \((6,1,1)\). A preceding 15 now requires \(q=17\) and again \(u_{\rm prev}=11\). This leaves only **\((6,4,7)\)**. The argument also works with \(2b\) tiles for any positive integer \(b\), provided the same boundary hypothesis holds.

## Reducing the candidate set

I read the existing [lookup tables](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/checkpoints/tables_manifest.json) and checked their SHA-256 digests. I rely on [the filter argument](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/proofs/FILTER_NECESSITY_PROOF.md) and have not independently rebuilt the original tables.

1. The last ten entries of the initial prefix have 1,516,356 possibilities in the original table. The final-pair inverse leaves 20,652. At each later frame the preceding pair supplies the correct state at its own right end. The necessary forward survival conditions remain valid near frame 24 because a genuine return would extend indefinitely by insertion.
2. For a ten-entry suffix I allow arbitrary incoming forward bits and an incoming high digit from 0 through 9. The first growth adds a join on the right. The second growth discards its first join, leaving ten entries. The scans impose both closing guards. Each edge thus allows all genuine transitions and possibly spurious ones. Starting from the last ten entries of \(I_0\) at frame 24, I retain only vertices with an edge to a retained vertex in the next layer. There are **8,193** possible initial suffixes left. The last four positions must be \((d,6,4,7)\) with \(d\in\{4,8,13\}\) under these table assumptions.
3. At the physical edge, the final pair starts from sum 17 and has first join 8. This fixes \(u_0=8,F_0=0,H_1=1\). I run the inverse relation in the opposite direction from this cut across columns 1 through 10 for each left-table word. That produces 130 distinct sets of reachable states. The right table gives 90 such sets scanning inward from the other end. Distinct paths for the same word are grouped into a single set so multiplicities count words.
4. For \(n<21\) I match the shared digits and process the overlap once. For \(n\ge21\) there are \(n-21\) middle entries. Each additional digit updates the set on the right, and the left and right sets must intersect when they meet. Integer dynamic programming counts the compatible words. A second computation by remaining length gives the same total before a ranked batch runs.
5. To discard a whole interval, I drop the first join of each growth on the fixed suffix and allow both incoming forward carry values. Each frame shortens the guaranteed suffix by one. If no remaining possibility can meet the next layer, the choice of earlier columns cannot repair the suffix. For individual survivors I perform the full transitions and require equality of every prefix position and both tiles. Any reported hit still needs [independent decimal replay](check_seam_witness.py).

## Scope of the computation

At \(n=18\) the original join contained 542,453,278 pairs. The inverse and suffix tests leave 311,780 words before replay. At \(n=19\) I exhausted 3,553,459 such words in two separate runs. Both left one survivor after seven frames and none after eight when applying the layer filters. This is a computational exclusion for the specified 24-frame return. The last layer is fixed at frame 24, so these runs say nothing about longer return clocks.

At \(n=26\) the two original tables with five arbitrary middle entries give 9,049,759,466,954,258,808 combinations. The new count before further pruning is 95,034,813,126,689. At \(n=33\) it is 2,585,748,527,747,803,170,287. Even the lower count is too large for full individual replay on this machine. The reduction in word count is not a measured speedup.

I tested twelve intervals of one million ranked candidates each across lengths 26 through 33. All twelve were discarded by the suffix test before individual replay. They are contiguous intervals sharing suffixes, so extrapolating a global success rate from them would be misleading.

As a separate check, I fixed the initial sums after column 10 to the end of a repeating tile, aligned with the seam. I exhausted all 512,674 compatible words in this subset across the eight lengths. At \(n=33\) five remained after 15 frames, and none passed frame 16. No time-dependent pin was imposed. These results do not exclude other initial tails.

The [constraint model](return_csp.py) uses the same variables for \(A\) and the first \(n\) entries of the output. Its [exterior graph](return_graph.py) checks that every edge can occur in a 48-step walk back to its source. The projected seven-column graph gives at most 1,299,148 temporal words on column 3. I obtained the forced terminal triple by constraint propagation, then derived the independent last-pair proof above. Direct SAT calls on the phase-zero exterior branch at \(n=12,26\) timed out after 18 seconds of solver time. The ranked search is the method that completed the small controls.

## Reproduction and continuation

Use the repository root. The scripts read the existing immutable tables under the agent's checkpoints directory. Keep generated files separate. The first command builds a reusable suffix graph. The second runs the overlapping controls and prints the exact counts for longer lengths. For the third, a range consists of a length, a zero-based start and a size. The end is exclusive. The last argument can also use `middle`, `last` or `wave` as a starting point. The fourth command reproduces the entire structured subset.

~~~powershell
node --single-threaded research/return_suffix.cjs .tmp/our_lattice.json
node --single-threaded research/return_join.cjs .tmp/our_lattice.json 12 17 18 19
node --single-threaded research/return_join.cjs .tmp/our_lattice.json 26:1000000:1000000 33:middle:1000000
node --single-threaded research/return_join.cjs .tmp/our_lattice.json 26:wave:70781 27:wave:61352 28:wave:25025 29:wave:90406 30:wave:61463 31:wave:71092 32:wave:71092 33:wave:61463
python -B -m research.return_inverse
python -B -m research.return_csp
python -B -m unittest tests.test_return_inverse
~~~

Use the [recorded ranges](return_results.json) to schedule disjoint intervals. A completed batch must satisfy `pruned + alive[0] = end - begin`. The software does not keep an automatic scheduler or checkpoint partial batches. An interrupted interval can be repeated in smaller pieces. The tests compare the inverse with direct decimal digits, check the tile at all eight phases, and compare the suffix transitions with the Python frame map and the 373-digit control.

The largest remaining cost is expanding the middle independently of the frame transitions. I would next count blocks by the set of compatible carries after several successive frames, merging blocks with identical continuations. The current rank combines the final inverse with the initial tables and checks the forward constraints later. Incorporating them before assigning ranks would eliminate whole groups without first visiting each suffix.
