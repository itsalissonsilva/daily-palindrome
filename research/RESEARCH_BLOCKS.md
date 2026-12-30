# The Daily Palindrome | Research blocks

For the detailed program, see the [proof dependencies and priorities](ghi/README.md) or [search the map](ghi/index.html). The four tables cover [shared results](ghi/F.md), [decimal existence](ghi/G.md), [196](ghi/H.md) and [universal termination](ghi/I.md).

[Project](../README.md) · [Daily log](LYCHREL_PLAN.md) · [Literature on reverse-and-add](LYCHREL_LITERATURE.md) · [Lean reductions](../formal/Continuum/Settlement.lean)

I would organize the decimal investigation around one question. **Which finite rows of digit sums can keep producing carries forever?** For decimal existence I can choose the starting row, while for 196 I have to account for a specific row whose entire history is known. To prove universal termination I would have to show that every finite starting row eventually loses all its carries in a single addition.

Both decimal existence and 196 remain open in this project. [MathWorld](https://mathworld.wolfram.com/LychrelNumber.html) and [OEIS A006960](https://oeis.org/A006960) give the positive-time convention and the status of 196. I use that convention throughout, including for seeds that are already palindromes.

## 1. Which results settle which questions?

Let $T(n)=n+\operatorname{rev}_{10}(n)$ and $x_t=T^t(n)$ with $x_0=n$. A hit means $x_t$ is a palindrome for some $t>0$. A decimal Lychrel seed is a positive integer with no hit.

| Result established | Does a decimal Lychrel seed exist? | Is 196 one? | What follows about the least seed? |
| --- | --- | --- | --- |
| Exhibit one avoiding seed $m$ with no link to 196 | Yes | Open | Between 196 and $m$ inclusive |
| Prove avoidance from 196 | Yes | Yes | Exactly 196 |
| Verify one positive-time hit from 196 | Open | No | At least 197 if one exists |
| Prove every positive seed hits | No | No | None exists |

The lower bound is already available. [LYC-001](../formal/Continuum/ReverseAdd.lean) gives a hit within 24 additions for each seed from 1 through 195, with 89 attaining the bound. If 196 hits, the search for the least seed can resume above it. A proof of existence with a witness $m$ would then leave a finite interval of smaller candidates, each of which would still require a decision.

## 2. How the blocks fit together

```mermaid
flowchart TD
    A["A · Digits and words"] --> B["B · Counting and distribution"]
    A --> C["C · Arithmetic families"]
    A --> D["D · Additive theory"]
    A --> E["E · Bases and algorithms"]
    A --> F["F · Exact reverse-and-add"]
    E -.-> F
    F --> G["G · Construct a decimal seed"]
    F --> H["H · Decide 196"]
    F --> I["I · Universal termination"]
    G --> X["Decimal existence"]
    H -->|avoidance| M["196 is least"]
    M --> X
    H -->|hit| P["196 reaches a palindrome"]
    I --> N["No decimal Lychrel seeds"]
    N --> P
```

The arrows from A identify shared definitions. B through E can develop independently. The dashed link marks a method that needs a decimal proof before I can use it in F. The arrows below F describe alternative proofs, so one branch can finish without completing the others.

### The wider theory

| Block | Existing work or starting point | Next theorem or experiment |
| --- | --- | --- |
| **A. Digits and words** | [Common](../formal/Continuum/Common.lean), DEF-001 and LEMMA-000. Separate a canonical integer expansion from a word with prescribed length and possible zeros at its ends. | Prove the precise reversal law after removing trailing zeros. For words, study factors, palindromic length, richness and [factorization](https://arxiv.org/abs/2110.13078). Test what survives a shift of the center. |
| **B. Counting and distribution** | [Enumeration](../formal/Continuum/Enumeration.lean), ENUM-001 through 076. The library covers selected counts, fixed digits and bounds through width seven. | Prove a single prefix bijection for every base $b≥2$ and width $w≥1$. It gives $(b-1)b^{\lceil w/2\rceil-1}$ positive palindromes. Use the free digits to count by interval, residue and digit restrictions. |
| **C. Arithmetic families** | [Divisibility and primes](../formal/Continuum/ParityDivisibility.lean), LEMMA-001 through 004 and THM-001. [Powers](../formal/Continuum/Powers.lean), CONJ-002, proves a square identity. | Prove divisibility by $b+1$ at every even width by pairing positions modulo $b+1$. Then separate primality, [sieve estimates](https://arxiv.org/abs/math/0405056), [square-free values](https://arxiv.org/abs/2603.02549) and perfect powers. For the square identity, still prove that the digits realize the claimed pattern. |
| **D. Additive theory** | [Additive](../formal/Continuum/Additive.lean), CONJ-003, gives the single-digit decomposition with zero summands. | Study minimum summand counts and construct decompositions. Use the [three-palindrome theorem for bases at least five](https://arxiv.org/abs/1602.06208) and [automata for small bases](https://arxiv.org/abs/1706.10206) as external benchmarks. The two summands in $T$ are tied by reversal. |
| **E. Bases and algorithms** | [Binary relay](BINARY_RELAY.md), [complement transport](COMPLEMENT_TRANSPORT.md) and [rewriting methods](REWRITING_LITERATURE.md). | Separate [the same integer in two bases](https://arxiv.org/abs/1403.0787) from iterating a different map in each base. Reproduce a known [base-six construction](https://mathworld.wolfram.com/LychrelNumber.html) as a control for a checker of growing families. Identify every carry and center condition that depends on the base. |

I would keep B through E available for independent results. For the daily decimal investigation I would resume one of them when it supplies a stated lemma in F through I. For example, a count of all palindromes at width $w$ gives no bound on the number visited by a particular orbit.

## 3. F | The common decimal problem

For a positive integer $x$ of width $w$, read the digits from the units end and form the ordered row $r(x)_i=d_i+d_{w-1-i}$. A legal row is symmetric, has entries in $0,\ldots,18$, a positive outer sum and an even center sum at odd width. These conditions suffice since each pair splits into two decimal digits, with the leading digit chosen positive. Rows always have positive length.

Call a row **free** if all its sums are below ten. The [one-step criterion](../formal/Continuum/Criterion.lean) also permits an overflow hit when all sums belong to $\{0,11\}$. For example, $29+92=121$. The [output in the overflow case](../formal/Continuum/FirstDepth.lean) is itself free, while every free input gives a palindrome on the next addition. Consequently a seed avoids all positive-time hits exactly when its orbit contains no free input, beginning at time zero.

### One proof obligation for variable return times

Choose a family $L$ of complete rows. For **every** positive integer $x$ with $r(x)\in L$, find a finite $d=d(x)≥1$ such that

$$
\forall i<d,\quad r(T^i(x))\text{ is not free},
\qquad r(T^d(x))\in L.
$$

The next block checks the input at $d$. Positive lengths ensure that successive blocks cover every time. Equal ordered rows give the same next integer, so a return can use a different splitting of the digit pairs. If a proof uses phases or a repetition count, take the union over legal labels only after proving the next label exists.

| Lean result in [Settlement](../formal/Continuum/Settlement.lean) | What remains to be supplied |
| --- | --- |
| `family_iff` | For a chosen positive seed, give such a family containing its row. |
| `existence_iff` | Alternatively, find one orbit with no free rows beyond some time. Restart there to get a witness. |
| `bounded_iff` | Fix a bound on the starting seed and prove that seeds within that bound give arbitrarily long runs without a free input. The seed may vary with the duration. |
| `anchor_iff` | For 196 the family can start at the exact step-2,115 row. The earlier steps are covered separately. |
| `termination_iff` | Force a free row at or after any given time on every positive orbit. |
| `least_iff` | Avoidance for 196 alone supplies minimality among positive seeds. |

The equivalences impose no regularity or computability assumption on $L$. In the converse direction of `family_iff`, I can take all surviving rows. This explains why restricting a search to regular languages, fixed periods or bounded windows can miss a solution. A useful proof still needs a family whose membership and return can be established independently.

## 4. G | Construct a decimal Lychrel seed

Write G for one width increase and S for one addition at unchanged width. A GS pair takes two additions. The [alternation theorem](../formal/Continuum/AlternatingGrowth.lean) proves that perpetual GS suffices from width at least two. Each proposed return has to account for the physical leading digit, both directions of carry propagation and the reflected center.

| Route | What the work supports | Next decisive test |
| --- | --- | --- |
| **G1. Alternating GS with signal `0001`** | [Carry histories](CARRY_HISTORY.md) and [first returns](RETURN_0001.md) reduce this case to finite symmetric middles. At phase D, the first middle sum returns to 6 along 66, 646, 656, 696 or 6456. | Start with route 3 from the [existence review](EXISTENCE_REVIEW.md). Check the full middle for one return, including every intervening row. Compare both center parities with the [direct implementation](return_0001.cjs) and the 51-pair and 102-pair controls. |
| **G2. Mixed returns** | The [ten-column calculation](return_joins.cjs) permits 42 consecutive route pairs and 104 triples. On a recurrent path every nine routes include 3 or 13, or both 8 and 12. | If repeating route 3 fails, allow switching while keeping one common middle at each join. Check that 0,3,8 is possible and 0,3,3 is excluded in that projection. A surviving projected cycle can still lack a finite center. |
| **G3. One growth and three stays** | [GSSS](GSSS_REACH.md) has three growing centers. Their carry demands disagree with the known three-round exterior. | Test whether one physical exterior can supply a growing center for 12 rounds, or 48 additions. A match needs all intermediate safety checks and a padding law for every repetition count. |
| **G4. Other schedules and constructions** | [Growing prefixes](DECIMAL_CONSTRUCTION.md), [insertion](EXCEPTIONAL_DYNAMICS.md), [absorption](CARRY_ABSORPTION.md), [reduced prefixes](REDUCED_PREFIX.md) and [canonical cuts](CANONICAL_CUTS.md) describe other ways of extending a word. | Reopen a template when an update regenerates what it consumes. The [29-case report](agent_results/canonical-29/2026-12-18_0016_agent/HANDOFF.md) concerns one 48-**pair** five-position return, with independent audit outstanding. Longer periods and nonperiodic schedules remain possible. |

**First deliverable.** For a proposed language of middles, reconstruct the complete rows and prove that the proposed return relation $R$ computes genuine safe additions. Check that a positive seed realizes a member, every member has a return, and every selected return stays in the family. For a deterministic return these last tests are emptiness of $L\setminus\operatorname{dom}R$ and $R(L)\setminus L$. On failure, save the shortest missing return or escaping image and replay the decimal additions. A family of seeds whose safe duration increases with initial width does not supply one infinite orbit.

### G5. A counting argument with bounded starting width

There is a second way to prove existence without first guessing an invariant. For a fixed positive bound $b$, let $S_b(d)$ be the set of seeds from 1 through $b$ that have no free input at times $0$ through $d-1$. These finite sets decrease with $d$. If every seed has a first free input, taking $d$ one past the latest of those times makes $S_b(d)$ empty. Hence if all these sets are nonempty, some seed survives forever.

This gives a precise target for block B. Prove $|S_b(d)|≥1$ for **one fixed** $b$ and **all** $d$. The [growing-prefix construction](DECIMAL_CONSTRUCTION.md) gives $80k$ safe additions by consuming $k$ repeats, so its initial width grows with the requested duration. To use it here, I would need to regenerate the repeats from bounded initial width. With $b=196$, a nonempty set for every duration would settle 196 itself because LYC-001 eliminates all smaller seeds. Conversely, universal termination is equivalent to having a finite cutoff for each $b$, with the cutoff allowed to depend on $b$.

## 5. H | Decide 196

The [finite prefix](../formal/Continuum/BoxWindow.lean) excludes hits at times 1 through 2,115. Let $A=r(T^{2115}(196))$. It has width 882 and outer sum 12, so the next addition grows. The [checkpoint map](../formal/Continuum/WidthReturn.lean) $C$ sends a pre-growth row to the next such row by one G and $k$ stays, with $0≤k≤4$. Let $B$ consist of checkpoints whose block contains a free stay input.

| Route | Sufficient result | What to check first |
| --- | --- | --- |
| **H1. Forward induction** | Find $I$ with $A\in I$, $I\cap B=\varnothing$ and $C(I)\subseteq I$. | Use the [ordered growth code review](196_CLOSURE_REVIEW.md). For $k=0$ prove closure. For $k=1$ protect the only stay. For $k=2,3,4$ check early stays and the [last endpoint inequality](../formal/Continuum/EndpointTest.lean) separately. |
| **H2. Backward exclusion** | Find $D$ containing $B$ with $C^{-1}(D)\subseteq D$ and $A\notin D$. Taking complements gives H1. | Use [ordered parents](ORDERED_ANCESTRY.md) and [shared histories](SHARED_HISTORY.md). A candidate first free row of width $w$ at time $t$ must satisfy $2w+348≤t≤4w-1412$ and the [residue phase](../formal/Continuum/FirstDepth.lean). Check that every part of a reconstructed row has one common history. |
| **H3. Transfer a construction** | Prove that an exact iterate of 196 has the same ordered row as an avoiding seed or a later row of its orbit. Verify all positive times through the join on 196. | Compare complete rows with `same_row`. Equal residues, selected sums or carry traces do not establish the join. An earlier hit remains a hit even if the subsequent tail is safe. |
| **H4. Find a hit** | Give $t>0$ and certify $T^t(196)$ is palindromic, directly or through an exact reachable free input. | Replay from 196 with [integer controls](prefix_replay.py). At an overflow hit, test the special sums as well. An inverse path ending at an unrelated seed gives no hit for 196. |

For a concrete example of H3, 196 and 295 both have row $(7,18,7)$ and both go to 887. A proof for either seed would decide the other. More generally, a construction starting at a later iterate of 196 can use the [prefix bound](../formal/Continuum/BoxWindow.lean) through step 2,115. A join beyond that point needs the intervening steps checked as well.

**First deliverable.** Write one candidate predicate for H1 and try to break it on the [closure controls](closure_control_196.py). At 70222306 the first stay input is free and the last has carries. The 882-digit substitute reverses those verdicts. The 1,055-digit comparison even has a genuine parent. A rule accepting any unsafe control needs refinement. Passing the controls leaves the all-width preservation proof open.

## 6. I | Prove universal termination

It suffices to force a single free row on each positive orbit, since restarting at any later integer then gives arbitrarily late free rows. The obstruction is simultaneity. Even if each fixed carry position clears many times, another position can be occupied at each of those times.

1. **Bounded position of the first carry.** Suppose the first carry eventually stays within a fixed number of outer columns. Use the [Ramsey and timing analysis](RAMSEY_TERMINATION.md) to test whether the forced cycle for two cuts can extend to a physical center. A general proof must handle every finite bound and changes of the responsible column.
2. **Unbounded excursions inward.** If there is no eventual bound, track the first carry through growth and the intervening stays. Prove that some addition clears the whole current width. Clearing any prescribed finite prefix along a sequence of later times still permits an interior carry.
3. **Descent on complete rows.** A well-founded rank decreasing at guaranteed returns until a free row appears would cover both cases. The [single-column](UNIVERSAL_TERMINATION.md) and [adjacent-cost](ORDERED_DESCENT.md) obstructions concern specific forms of rank with finite corrections. Test a new comparison against the delayed example whose first free row is at 292 and first hit at 293.

A perpetual counterexample in either case goes back to G. If the proof starts on a late tail, use the restart theorem before naming the witness.

## 7. Where the existing results belong

The [curriculum](../pm_state.json) records verification status. The research blocks describe mathematical dependencies. A negative result about a classifier can be fully verified while the question it was designed to answer remains open.

| Curriculum IDs | Block and use |
| --- | --- |
| DEF, LEMMA, THM, CONJ and ENUM | A through D contain all 85 pre-dynamics entries. E also draws on the separate research notes. |
| LYC-001 through 008 | F and H. [Small seeds, columns, special hits, residues and windows](LYC_001_007.md). The deferred 1121 ancestry test is a control. |
| LYC-009 through 021 | H. [Energy reduction](ENERGY_PERSISTENCE.md), [predecessors](LYC_011_014.md), [credit search](LYC_015_018.md) and [conditional renewal](LYC_019_021.md). LYC-010 is deferred. |
| LYC-022 through 045 | H. [Ancestry](LYC_022_025.md), [retention](LYC_026_030.md), [credit bounds](LYC_031_035.md), [interior credit](LYC_036_040.md) and [interval obstruction](LYC_041_045.md). Resume energy work if it supplies a preserved bound. |
| LYC-046 through 050 | F and H. [Carry signatures and classifiers](LYC_048_050.md). Keep the substitutions separate from genuine iterates of 196. |
| LYC-051 through 057 | F and H. [Growth codes and depth](LYC_051_054.md), [flat targets and timing](LYC_055_057.md). Excluding one family leaves the other first failures. |
| LYC-058 through 063 | F, H and I. [Checkpoints, endpoint tests and gaps between widths](WIDTH_INDUCTION.md). A gap theorem permits isolated hits. |
| Research outside the numbered queue | G and I include construction searches and termination arguments. The [handoffs](agent_results/README.md) record their own assumptions and review status. The new Lean reductions belong to F. |

**Working order on 21 December 2026.** I would start with G1 and reuse its complete-row return test in H1. I would use H2 to produce counterexamples to H1, keep H4 available for every exact orbit replay and pursue I as the independent argument against existence. G3 can proceed if the alternating construction stalls.

The recorded state after cycle 91 has 97 certified entries, 49 queued and two deferred. LYC-049 is the latest certified item. The next daily verification is LYC-050, followed by 051 through 063 in dependency order. Keep the [daily plan](LYCHREL_PLAN.md) for dated work and publication. A local Lean build, a finite replay and a daily certificate record different things. The equivalences in `Settlement.lean` have a local build and no daily certificate.
