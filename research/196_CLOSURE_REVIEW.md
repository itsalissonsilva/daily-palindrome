# Review of the 196 closure run

17 December 2026 · [Handoff](agent_results/196-closure/2026-12-17_0007_agent/HANDOFF.md) · [Independent replay](closure_control_196.py)

**Open.** I reran both Lean files. They compiled, and the printed axiom lists contain only the standard Lean axioms. The agent proved the reduction to growth codes. The predicate \(J\), its membership proof at step 2,115 and its preservation with safety over every block remain to be supplied. I checked the examples below separately. I did not reconstruct every automaton or independently certify the entropy calculations.

## What is proved

[GrowthCodeReduction.lean](agent_results/196-closure/2026-12-17_0007_agent/lean/GrowthCodeReduction.lean) proves that equal widths and equal full ordered codes of two growth inputs give the same next mirror sums, stay count, safety verdict and next checkpoint code. This includes consecutive growths. The integers immediately after growth may differ. In the conditional theorem the code argument is a function on all natural indices. If using the finite word theorem, make \(J\) depend only on indices through the width, or prove that values outside the word do not affect it.

[CarryPalindromicityAndGrowthCost.lean](agent_results/196-closure/2026-12-17_0007_agent/lean/CarryPalindromicityAndGrowthCost.lean) proves that a growth leading to a carry-free row requires a palindromic carry vector. A single asymmetry certifies the first stay input. A stay leading to a row without any 9 also forces carry symmetry. This second statement has an extra hypothesis. A carry-free row can contain 9s.

For the 196 orbit, step 295 has palindromic growth carries and a safe successor with maximum sum 18. This rules out requiring asymmetry from the beginning. It falls before the chosen anchor. At the 799 growth inputs from steps 2,115 through 4,025 the minimum number of asymmetric positions is 26, attained at step 2,262. A late-time asymmetry theorem is still conceivable, and would protect just the first stay input.

## The missing last stay

The unified equation for \(k=d+1\) stays gives a number \(m\) with \(\operatorname{Covered}(d,m)\) equivalent to safety of the first \(d\) stay inputs. [EndpointTest.lean](../formal/Continuum/EndpointTest.lean) also requires \(z>\operatorname{rev}_{10}(z)\) at the next checkpoint. In particular, at \(k=1\) coverage is vacuous. At \(k=2\) both directions of failure occur.

* At checkpoint 70222306 the first stay input is carry-free and the last has carries. The endpoint inequality holds.
* At the 882-digit [spectral substitute](spectral_twins.py) returned by `comparison()` the first stay input has carries and the last is carry-free. The endpoint is a palindrome. Even an asymmetric growth carry followed by successful coverage does not guarantee the endpoint inequality.

The 8-digit control 69220010 in the handoff has residue 2 modulo 99. The classifier checks divisibility of its successor by 11. Replacing it by 68220020 gives residue 11 modulo 99, the same mirror sums, the same successor 70222306 and the same palindrome 445989544 after three additions. Neither small example is a verified iterate of 196.

## A larger control with a genuine parent

Start with \(D=1000206827388999999095750\). Take the 131 mirror sums of \(T^{290}(D)\), indexed from zero at the outer edge. In the first half insert 77 extra copies of positions 41 through 46 before position 41, keep the original center, and reflect the enlarged half. Split each outer pair into ceiling and floor halves, with the larger digit toward the leading end. Call the resulting integer \(P\) and the checkpoint \(Y=T(P)\).

The repeated six sums are \((15,2,11,2,5,10)\). The forward bits leaving positions 40 and 46 both equal 1, as do the reverse bits leaving 41 and 47. Therefore each copy repeats with the same boundary carries in the stay, yielding \((11,6,2,5,11,1)\) in the next row. The script also checks the entire row against ordinary integer arithmetic.

The two rows have width 1,055, residue 55 modulo 99, outer sum 17 and exactly one stay after growth. At step 2,516 the actual input has asymmetric growth carries. Its next maximum mirror sum is 18, and two additions do not produce a palindrome. The constructed input has symmetric growth carries. Its next maximum is 9, and two additions produce a palindrome.

This is a control with one verified parent. It has no demonstrated history from the seed 196 or ancestry of the length required by the first-failure theorem.

**Restriction on local proofs.** Take the units-first half of the unshifted growth code, preceded by a start marker and followed by an even marker or an odd marker containing the central code. In this encoding every one of the 62 distinct length-four windows of \(Y\) occurs at a genuine growth checkpoint of 196 between steps 2,115 and 3,380. All 6,859 raw triples also occur at growth checkpoints by step 4,025. Thus a fixed list of forbidden windows of length at most four in this marked code cannot both retain all those checkpoints and reject \(Y\). This conclusion concerns position-independent prohibitions. A rule using phases, distances, simultaneous occurrence, global counts or a longer memory remains possible. The observed windows need not occur together on any one true row.

## Recommended proof target

For each checkpoint define the set of stay indices whose input has at least one carry. Seek a structural rule over the ordered code which guarantees that this set contains every index from 0 to \(k-1\), and prove that the rule is inherited at the next checkpoint. Treat \(k=0\) as a closure obligation. For \(k=1\) the comparison above isolates the first obstacle. For longer blocks a proposed rule must survive both examples in the last-stay test. Distinguish the late-time hypothesis from any claim about all seeds.

The agent's 30-state argument uses prefixes from steps 1 through 34. Its stated scope is a one-step safe language containing those earlier iterates. A lower bound for the late checkpoint language would require a separate argument. The failed classifiers do not establish that an invariant must remember the entire history.

## Reproduction

~~~powershell
python -B -m research.closure_control_196
Set-Location formal
lake env lean ../research/agent_results/196-closure/2026-12-17_0007_agent/lean/GrowthCodeReduction.lean
lake env lean ../research/agent_results/196-closure/2026-12-17_0007_agent/lean/CarryPalindromicityAndGrowthCost.lean
~~~
