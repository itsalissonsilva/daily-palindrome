# Literature and scope of the claims

I compared the models by their allowed operations, input quantifiers and measured ranks. The sources below support the methods and comparisons indicated. They do not certify the proofs in this draft. This is a targeted review. An explicit bound derived here may have appeared under another description.

## 1. Return summaries and transformed stacks

[Esparza, Hansel, Rossmanith and Schwoon](https://archive.model.in.tum.de/um/bibdb/esparza/cav00.pdf) use repeating heads for pushdown model checking. [Schwoon's thesis](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/schwoon-phd02.pdf) treats regular valuations. [Reps, Lal and Kidd](https://research.cs.wisc.edu/wpis/papers/fsttcs07.invited.pdf) describe weighted pushdown systems. Regular predecessor languages, saturation and the principle of composing control-to-control path values are established machinery.

[Uezato and Minamide](https://sv.c.titech.ac.jp/minamide/papers/uezato-ATVA2013.pdf) are a direct antecedent to the suffix question. They translate a finite closure of stack transductions to ordinary pushdown systems. [Analyzing pushdown systems with stack manipulation](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/publications/IandC18.pdf) gives further context on extended stack operations and prefix-recognizable systems. The distinction between whole actions and their quotients is already present in this area. My finite tables specialize this approach to deterministic actions with finite rule choices and supply a stopping-time interpretation.

[Gillibert](https://arxiv.org/abs/1304.2295) proves undecidability of the general finiteness problem for automaton semigroups. It would be invalid to infer a general decision algorithm for discovering finite residual closure by waiting for saturation. The two explicit idempotent constructions in this draft deal separately with an infinite family of residuals and hardness of the resulting dynamics. The latter requires a simulation.

[Chatterjee and Velner](https://arxiv.org/abs/1201.2829) study mean-payoff pushdown games. [Esparza and collaborators](https://archive.model.in.tum.de/um/bibdb/kiefer/IPL11.pdf) give a constructive Parikh theorem. Unary durations of completed siblings follow from the latter. I derive the particular union of speed intervals, realization of a zero endpoint during escape and peak test for this stack discipline. I have not established priority relative to the full quantitative pushdown literature.

## 2. Representations of languages and transitions

[Khoussainov, Nies, Rubin and Stephan](https://cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitationsJOURNAL.pdf) give background on automatic presentations by synchronized relations. [Engelfriet and Hoogeboom](https://arxiv.org/abs/cs/9906007) characterize deterministic two-way finite-state string transductions by monadic second-order definitions. The bounded compositions called A5 here are a stated syntax for comparisons. I do not assert that every interpretation of “nonlocal” coincides with their model.

[Sakarovitch's lectures](https://perso.telecom-paristech.fr/jsaka/ENSG/MPRI/Files/Lectures/FLAT-cplt-190123.pdf) and [Berstel and Reutenauer on minimization](https://www.cambridge.org/core/books/abs/noncommutative-rational-series-with-applications/minimization/ACD53CC08C3CB9451564D3488D24FE22) cover linear representations and the syntactic algebra. Minimal field dimension via Hankel rank, transition algebras and the two-sided context quotient are classical. [Perrin's notes](https://www-igm.univ-mlv.fr/~perrin/Enseignement/Master2015-16/Cours6/lecture6.pdf) give the spectral method for regular-language entropy. [Develin, Santos and Sturmfels](https://arxiv.org/abs/math/0312114) distinguish tropical ranks, which matters when using the unique maximizing permutation lower bound in the earlier control proof.

[Goles and collaborators](https://repositorio.uchile.cl/bitstream/handle/2250/125510/Goles_E.pdf?sequence=1) use communication complexity in cellular automata. [Operator entanglement growth in cellular automata](https://arxiv.org/abs/2406.04895) studies matrix product operators over all configurations. A rank lower bound from a transported independent block uses standard minor and communication arguments. The graph series in this investigation is an exact indicator across all finite lengths. Its field rank and the entropy of a normalized singular-value distribution are different quantities. The exact speed-times-language-entropy formula for controlled heads requires the matching buffer construction as well as the minor.

## 3. Termination, undecidability and invariants

[Endrullis, Waldmann and Zantema](https://joerg.endrullis.de/assets/papers/termination-matrix-2008.pdf) develop matrix interpretations of term rewriting. [Work on derivational complexity](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf) relates restrictions on matrices to bounds on time. My double-counter separation uses the elementary exponential bound for a scalar linear reader and does not exclude all orders on vectors. [Regular model checking with bounded invariants](https://arxiv.org/abs/2205.03060) provides a comparison for syntactically restricted invariant search. The marked equality construction treats existence of an unrestricted regular invariant through a specified seed.

[Dudenhefner](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.16) distinguishes several decision problems for two-counter machines. [Marks's computability notes](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf) give the arithmetical hierarchy. I use established machine simulations, then check the exact trigger, word syntax, instruction sizes and arbitrary internal starts. An all-input hardness proof must control such starts. I have no evidence that the seven Mealy states or the controller size are optimal.

## 4. Arithmetic benchmarks

[Bernstein and Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf) study the 2-adic conjugacy underlying finite parity prefixes. [Caucal and Rispal](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf) study powers via division transducers. [Stérin and Woods](https://mural.maynoothuniversity.ie/id/eprint/15714/1/DW_the%20collatz.pdf) study base conversion. [Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697) use mixed-radix string rewriting. [Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) treat an undecidable generalized residue-class problem. That result does not decide classical Collatz or yield the same hardness for the two-branch family in this draft.

The [previous automatic-set investigation](../extensions/automatic/notes.md) uses [Konieczny's asymptotic theorem](https://arxiv.org/abs/2209.09588) and gives detailed comparisons to [paper 64](https://rstation.ai/problems/collatz/papers/64/v2) and [paper 66](https://rstation.ai/problems/collatz/papers/66/v2). I rely on the included argument for automatic forward invariants. The independent computation reported in paper 66 was not replayed. [Franco and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper101.pdf) give the number-theoretic obstruction behind the periodic benchmark. I derive the endpoint rank asymptotics with explicit canonical padding and a separate alignment example. Neither an automaton size for long division nor the rank of a generating function along one orbit supplies these constants directly.

[Trigg](https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf) treats binary reverse-and-add families. [OEIS A058042](https://oeis.org/A058042) records the orbit through 22. The [earlier project proof](../../TEMPORAL_GROWTH.md) gives the decimal and hexadecimal transport. This draft adds explicit finite certificates for the binary tile language, a padded ternary transport and two mirror-sum reader lower bounds at 196. The ordinary-order obstruction is a triangular minor built from trailing zeros. I make no claim that the families, bounds or general proof methods are the first of their kind.

## 5. Assessment

| Claim | Status in this draft |
| --- | --- |
| Saturation, repeating heads, regular stack tests and weighted returns | Established methods |
| Finite stack-transduction closure | Established approach, specialized here to cost, normalization and termination |
| Nilpotency and time readers for the original arithmetic rules | Earlier project theorems with a new counting interpretation here |
| Triggered binary delay, [involutive mask operations](INVOLUTION.md), reversal reductions and speed intervals | Direct derivations with explicit restrictions and supporting checks |
| Controlled temporal formula, deletion algebra dimension, shortcut asymptotics | Quantitative arguments in this draft, priority unresolved |
| Identity-minor transport, dimensions, approximation estimates | Elementary consequences under explicit transport hypotheses |
| Specific folded languages, counterexamples and state exclusions | Local proof certificates or finite lower bounds, as indicated per example |
| General necessity of finite closure for decidability, minimal controllers, unrestricted rank exponents, 196 and classical Collatz | Unresolved in this investigation |

The distinction between an established method and a derivation in this draft records how each conclusion was obtained. No item is designated a new result in the literature without a priority review.
