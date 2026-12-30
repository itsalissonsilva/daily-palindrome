# Controlled residual growth and termination

Fifth investigation · 28 December 2026 · [Previous classification](../residuals/REPORT.md)

**A controller can keep an unbounded pending transformation and still admit an exact termination algorithm.** I found two ways to prove this. In the first, every stored value has a position on a single ordered line or cycle, so paths through arbitrarily long intervals can be summarized by finite automata. In the second, an affine action can grow exponentially on the unread digits while the integer it represents contracts after accounting for the digits consumed. The two methods give different answers to the question of which trajectories can be represented by finite automata.

For classical Collatz I obtained a decision test for a specified regular rule that selects where to compare ranks. The test is necessary and sufficient for an entire class of digit scores, even when selected returns have unbounded duration. It also gives a limitation. **Every sound finite rule in this model misses a positive-density set of starts.** A single unbounded counter suffices for a uniform numerical drop on a density-one set. Proving that this counter returns on *every* positive input would be equivalent to proving the Collatz conjecture.

## 1. Decision table

A pending transformation is the accumulated action still to be applied to a stored field or the unread part of an input. For signed translations I measure the integer sum of the updates, including any wraps. For affine actions I retain both multiplier and offset. Strong termination means that every execution from a given start stops. Weak termination means at least one stops. Universal strong termination additionally quantifies over all specified starts.

| Operations the controller can repeat | What may grow without bound | What can be decided |
| --- | --- | --- |
| [One fixed-width cyclic field](SCANS.md), regular guards, bounded signed jumps, immutable auxiliary tracks | Pending exponent, number of visits, width across inputs | Uniform regular reachability, first returns, weak and strong termination, exact supremum of the pending exponent magnitude |
| [One nonnegative integer](RAY.md), regular guards, bounded signed jumps, canonical width allowed to change | Value, digit length, pending exponent even within a single run | Uniform regular reachability, weak and strong termination, bounded divergence, escape and unbounded recurrence |
| [Powers of a tree automorphism](COORDINATES.md) with a finite table of partial and full returns, including certified finite extensions | Power and orbit size | Effective reduction to one cyclic field, also for levels with many cycles |
| [Calls inside a stack computation](SCANS.md) returning a certified finite family of suffix actions | Internal pending exponent and call time | Regular call effects, including divergence, transfer to the earlier finite-return procedure |
| [Binary affine control](AFFINE.md) passing the nonexpanding cycle test at some finite residue depth | Multiplier, offset, and possibly a positive drift of the physical integer | Literal and all-control all-input termination for regular targets, with an exact treatment of neutral cycles |
| [Regular returns for odd multipliers](RETURNS.md) with parity and fixed residue observations | Duration and affine multiplier | Existence of a common bounded-defect digit ranking up to bounded label corrections, and termination of the completed-return system when the test passes |
| [Two adjustable cyclic fields](BOUNDARY.md) of equal fixed width, signed unit jumps and regular guards | Two independent pending exponents across inputs | Literal termination is decidable. Universal termination across widths is $\Pi^0_1$-complete, even from the two zero fields in one specified control |
| [One odometer with repeated prefix edits](../residuals/ODOMETER.md) and regular tests | Positions of stored marks and width | Two-counter simulation is possible, with undecidable literal termination in the earlier construction |

For the first two rows, the decision procedures also work with existential and universal quantification over a regular input set. The affine all-input result does not assert that generalization. The regular return row treats a completed segment as one transition. An online controller that waits forever for the next cut needs a separate coverage argument.

### How I would classify a new controller

1. **Separate the data that can move independently.** Two fields in one binary integer still give two adjustable positions. Conversely, several immutable tracks do not increase the number of moving positions.
2. **Try to put all moves into a bounded range in one order.** For cyclic actions enumerate the pairs of section actions before and at a full orbit return. A finite closed table suffices. In the level-transitive case finiteness is equivalent to a synchronized exponent coordinate. Failure of this coordinate test alone does not establish undecidability.
3. **If the move rescales the value, include consumption in the slope.** For $2z+d\mapsto az+b$ the affine residual on $z$ has multiplier $a$, while the numerical slope is $a/2$. Test products on feasible cycles, retaining residue information. With even multipliers a failed test at one depth can improve at the next. With all multipliers odd, uniform exponential contraction of the full dynamics is decided already by the control graph.
4. **If only selected returns matter, join them before testing.** Preserve the residue at the interface. An odd step from $1\bmod4$ increases the numerical value but forces an even step next. A test that forgets the interface inserts a fictitious all-odd cycle. The [synthesizer](returns.py) outputs integer weights or an expanding closed walk.
5. **Record what happens between returns.** A scan with a finite return signature can be called repeatedly from a stack. A finite acyclic sequence of solved phases also allows arbitrary synchronized transfers between them. Unrestricted repeated changes of representation can reintroduce independent storage.

These tests give a classification for specified controller families. They do not decide which of all finite programs have decidable termination problems. In the earlier model even existence of a uniform bound on pending length from one seed was undecidable.

## 2. What the growth rate misses

The one-field and two-field cyclic examples have residual groups $\mathbb Z$ and $\mathbb Z^2$. Both commute, contract under sections, have effective finite quotients, and have polynomial word growth. For the latter group the radius-$r$ ball has $2r^2+2r+1$ elements. The undecidability reduction keeps each individual orbit within a fixed finite width and gives a linear bound in the field capacity on the number of visits before a stop or repetition. Nevertheless there is no computable cutoff on the first width with a cycle. Bounding time separately at every width does not settle the quantifier over widths.

The cyclic case itself contains a distinction. For a transitive cyclic recursion with $g|_d=g^{s_d}$ put $S=\sum s_d$. Contraction holds for $|S|<q$, whereas the synchronized exponent coordinate exists exactly for $|S|=1$. The ternary recursion with sections $1,1,g^2$ separates the conditions. I do not know whether all its fixed-width guarded controllers admit a uniform termination algorithm.

There are also sharp time conclusions in the decidable region. Among strongly terminating cyclic scans with regular sets of entries, the worst time at a width is either bounded uniformly or of order $2^L$, after partitioning widths into ultimately periodic classes. Deterministic times have nonnegative integer matrix readers. A single nondeterministic choice can destroy ordinary linear representations of both extremal times while preserving the Boolean decision procedure.

## 3. Classical Collatz

Take the shortcut convention $T(2z)=z$, $T(2z+1)=3z+2$. A word with $h$ odd steps among $k$ decisions has residual multiplier $3^h$ and numerical slope $3^h/2^k$.

**Exact test for a proposed controller.** Compile its allowed segments and their concatenations into a finite graph, keeping the residue of the actual integer. Trim to paths between allowed cuts. For scores obtained by adding a bounded correction to a common unbounded, lower-bounded digit function $f$ with
$$|f(uv)-f(u)-f(v)|\le D,$$
a nonincreasing comparison above a finite threshold exists exactly when **every graph cycle satisfies $3^h<2^k$**. A positive test gives positive integer weights $W$ by state and residue and uniform strict contraction of $W(n)n$ above a computable threshold. Necessity uses the [rigidity proof](RIGIDITY.md). Sufficiency and the feasibility construction are in [Regular Collatz returns](RETURNS.md).

**A finite reader has a cost in coverage.** An accepted word cannot begin with as many odd steps as there are states in the trimmed reader. This excludes a whole residue cylinder. For complete deterministic parity readers with one restart label, the best possible coverage is $3/4$ at four states, $11/12$ at eight, and $67/69$ at fourteen, counting both sinks. The [optimization proof and executable search](COVERAGE.md) give exact values for each intermediate budget and show that missing at most $\varepsilon$ requires and suffices to use order $\log(1/\varepsilon)$ states.

**A rule with one unbounded counter.** Start at zero, add 2 for an odd input and subtract 3 for an even one. Return the first time the total becomes negative. For $n>8$ every return satisfies
$$T^k n\le\max(8,2^{-1/3}n)<n.$$
The reason is that every nonempty suffix of the returning cost word has negative sum. This controls the effect of intermediate small inputs as well as the leading slope. Starting at 27 the counter reaches 30 and first turns negative at step 69, where the value is 2. The density-one conclusion uses finite parity counts. No assumption about random behavior of an individual trajectory is made. The [same chapter](COVERAGE.md) shows that a rational threshold counter can match or improve the coverage and delay of any sound context-free parity rule in this single-label model.

**Two further limits.** The [classical analysis](COLLATZ.md) constructs terminating inputs whose peak-to-start ratios tend to infinity. In every common integer radix this rules out even a synchronized finite-valued envelope containing all their peaks. It also proves that no score in the stated class can guarantee a nonincrease within any fixed number of future steps, even with arbitrary adaptive selection. These results leave the unary termination set and unbounded nonregular choices open.

**An exact local test.** Write $n+1=2^k t$ with $t$ odd for odd $n>1$ and put $r=\lceil k\log_2(3/2)\rceil$. The first odd run and the immediately following even run give descent exactly when $3^kt\equiv 1\bmod 2^r$. The first descent is then at $k+r$. The [affine chapter](AFFINE.md) proves the rounding estimate and separately discusses modified programs with forced halvings. Those programs change the map when the forced input is odd.

## 4. Verification and limits

From this directory the read-only replay is

~~~text
python -B verify.py
~~~

The standard-library [replay](verify.py) compares [saved results](results.json) and runs the three specialized checkers. It tests 45,900 feasible residue traces, 16,800 digit blocks in the rigidity construction, the counter on starts 1 through 50,000, and the coordinate and excursion examples. It compares the optimal density calculation against an independent enumeration of transition tables through six states. The [scan checks](scans/check.py) include automaton equivalences over all widths for two examples. The [width reduction checks](boundary/check.py) cover 349,184 configurations. The [affine checks](affine/check.py) include an exact rational certificate for the middle range of the rounding estimate. Its infinite tail uses a cited logarithmic lower bound.

[Counter.lean](Counter.lean) was checked with Lean 4.35.0 and its standard library. The command is

~~~text
lean Counter.lean
~~~

The inductive relation records the first negative crossing, starting with any nonnegative counter. The proof gives $y\le8$ or $2\cdot 2^c y^3\le x^3$ for start $x$, initial counter $c$ and endpoint $y$. It proves that every positive input reaching 1 is equivalent, as a universal statement, to every positive input admitting a crossing from zero. It proves neither universal statement on its own.

The density estimates, optimization argument, digit rigidity, automata constructions and reductions are written proofs. The finite checks support the implementations and examples. I have not established publication priority. The two questions left most directly by the analysis are whether the contracting ternary action without synchronized coordinates has decidable guarded scans, and which information beyond a finite residue observation can prove that the classical counter always returns.
