# Decimal reverse-and-add | Proof dependencies

[Search the map](index.html) · [Whole project](../RESEARCH_BLOCKS.md) · [Daily plan](../LYCHREL_PLAN.md) · [Verification state](../../pm_state.json)

**I would first prove the exact transition on complete folded rows and use it to test two different families.** For G the family may start at any physical integer, which lets me prescribe the exterior in advance. For H it has to contain a particular row already reached by 196. For I the same transition has to account for every legal finite seed, including seeds without an eventually periodic schedule.

| Read | Question | First unresolved step |
| --- | --- | --- |
| [F · Shared mathematics](F.md) | Which complete words and transitions represent decimal integers? | Prove [F1g](F.md#f1g) in both directions, with a physical center at every step. |
| [G · Decimal existence](G.md) | Can one finite positive seed avoid every positive-time hit? | [G1d](G.md#g1d) connects the driven middle to the physical exterior. Then try [route 3](G.md#g1i) before allowing switching. |
| [H · The 196 orbit](H.md) | Can the checkpoint at time 2,115 ever reach a free input? | [H1g](H.md#h1g) specifies a predicate. Test [one](H.md#h1j) and [two](H.md#h1k) stays against exact inverse histories. |
| [I · Universal termination](I.md) | Does every finite positive seed hit? | Prove the [two-cut reduction](I.md#i1c) and investigate [record times](I.md#i3b) independently. A proof for every fixed cut still leaves the moving center. |

## Reading a dependency

Each ID names a claim, computation or proof obligation. Read space-separated inputs together. A slash separates alternative routes. For example, [I0](I.md#i0) can follow from F4d together with I1z, I2z and I3z, or from I4z alone, or from I5z alone. An arrow in the map means the proposed argument uses the input. A test or a paper can motivate a task without being a mathematical prerequisite.

For an open search with two possible outcomes only a result of the required sign can feed a conclusion. For example, finding no exterior in G3f never supplies the exterior needed by G3e. Work within one route must use the same word, phase and predicate across joins. Independent witnesses for separate subclaims may be incompatible.

| State | Meaning |
| --- | --- |
| C | The named results are recorded as certified in the daily curriculum. |
| K | Lean checks the statement in the root build. A conditional theorem retains its premises. |
| L | A standalone Lean file was checked separately from the root build. |
| D | A deduction explained here, without a claim of a separate Lean declaration. |
| W | A working mathematical argument in the linked notes. Check the unbounded part before relying on it. |
| E | A finite replay, enumeration or projected calculation. Its hypotheses and bounds travel with it. |
| R | A reported result awaiting independent review. |
| P1 | First line of research, including the immediate dependencies of the initial tasks. |
| P2 | Follow after the indicated test or pursue independently when it uses different evidence. |
| P3 | A longer argument, a restricted audit or a route to reopen when a stated obstruction changes. |
| Goal | An unresolved conclusion. Inputs give proposed routes to it. |

The research order is separate from the daily publication order. The verification queue continues at LYC-050 after cycle 91. Some results already have a local Lean proof while their curriculum entries are still queued. For instance, [F3h](F.md#f3h) keeps the explicit finite premise of the seven-width theorem visible.

## What to pursue first

| Order | Work and evidence to produce | How it changes the next decision |
| --- | --- | --- |
| 1 | **F1f, F1g and F1h.** Prove legal splitting and exact forward composition. In the first regression suite include the one-digit case, 120, 29, adjacent runs of 9s, both center parities and consecutive growths. Compare acceptance and rejection with integer arithmetic. | A mismatch invalidates any search depending on that transition. Resolve it before increasing the language size. |
| 2 | **G1d through G1j.** Prove the four guards from the actual middle, verify the two controls and test a language for the 16-pair itinerary. Save the first failing full word, phase and carry if a proof attempt fails. | A closed family with a physical member goes to G1z. If a specific itinerary fails, keep the shared middle and try G2d. If failure moves progressively inward, switch to a parameterized interior or G3d. |
| 3 | **H1g, H1h, H1j, H1k and H6d.** Freeze a proposed J and test the exact anchor and both kinds of single failed stay. Start H2j independently, then use F3f and H2i to reconstruct parents of false positives. | If a control passes J, identify a missing distinction in the transition. If it fails for a proved reason, test preservation H1n immediately. A proof still needs all five values of k. |
| 4 | **I1c and I1d.** Use the verified connection to carry bits in F4f to prove the outer argument and the triple cycle. [I3b](I.md#i3b) can start directly from the record identity. | An equivalence between two-cut coverage and GS would connect the alternating constructions to this case. A failure of periodic closure gives no answer for longer or nonperiodic signals. |
| 5 | **G3d, I2c and I3c.** Test the 12-round B interface, the first genuinely new bounded position k=3 and the last folded position at slack zero. | A common physical return changes G. A rigorous obstruction changes only the corresponding class. Use H4 for any candidate hit on the actual orbit. |
| 6 | **I4f and I4g.** Compare two whole checkpoints if local descriptions keep merging incompatible histories. Retain I4h as a negative control. | If the proposed relation admits an infinite clique, improve the joint comparison or abandon that relation. An infinite chain of actual safe blocks would give G. |

The order reflects reuse and the size of a decisive counterexample. I would begin H1g and I3b while working on F1g, since neither needs the completed transition checker. I would defer a larger orbit replay until a lemma needs a particular interval, and return to energy only with a new all-time estimate in H5.

## What would settle the problem

| Certificate | Consequence | What remains |
| --- | --- | --- |
| [G0](G.md#g0) | A decimal Lychrel seed exists. | Decide membership of the orbit of 196 separately. |
| [H0](H.md#h0) | Decimal existence and [minimality](H.md#hmin) of 196. | Classification of other orbits remains independent. |
| [Hhit](H.md#hhit) | 196 reaches a palindrome. | Existence is still open if the proof covers 196 alone. |
| [I0](I.md#i0) | No positive decimal seed avoids forever, including 196. | A numerical first-hit index for 196 may still need computation. |

For a proof independent of the current templates, [BranchSplit.lean](../../formal/Continuum/BranchSplit.lean) gives an exhaustive partition. In the first two cases a fixed initial segment contains a high sum at every sufficiently late time. In the third case every fixed segment clears arbitrarily late. A free input requires all positions through the current center to clear at one time. Proving simultaneous clearance in the third case would resolve [I3z](I.md#i3z). The proof methods proposed here can be extended beyond this catalog.

## Related work and scope

* **Growing words.** Compare [Hughes’s base-six families](https://mathdiscoveries.org/results/lychrel-base-6-families) with [Kusayama’s two-run search](https://github.com/dew-web/lychrel-self-similar) and [Hughes’s template restrictions](https://mathdiscoveries.org/results/lychrel-base10-4run). Translate the base, number of runs, period, width gain and symbolic padding law before applying an exclusion. A base-six recurrence can test the checker.
* **Lattices and moving centers.** The [P196 open questions](https://github.com/taco-jpg/p196-algorithm/blob/main/OPEN_PROBLEMS.md) describe exterior lattices, defect motion and center searches. Compare G4 and I3 with their definitions of period and spatial width. I have not replayed the external censuses. Treat state-size limits and omitted streams as gaps in coverage.
* **Proof methods.** [Regular model checking](https://arxiv.org/abs/2205.03060) motivates F2e. Its length-preserving setting requires a separate argument for our growth transitions. [Size-change termination](https://arxiv.org/abs/1005.0253) and [Ramsey quantifiers](https://arxiv.org/abs/2205.09015) motivate I4. The [local review](../REWRITING_LITERATURE.md) explains the assumptions needed for the proposed encodings.

## Maintenance

Edit the four Markdown tables, then run the following from the repository root. The first command rebuilds the index. The second checks IDs, links, dependency cycles and agreement between the Markdown and the generated index.

~~~powershell
python -B research/ghi/build_index.py
python -B research/ghi/build_index.py --check
~~~

The graph checks structure. They cannot establish the mathematics of an implication, the completeness of an empirical search or a daily certificate. Use the linked Lean declarations and the original arithmetic controls for those questions.
