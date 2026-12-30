# A. Synthesis of regular inductive invariants for 196

[Transition search and model checker](regular_cegis.py) · [State conflict verifier](state_conflicts.py) · [Earlier automata experiments](agent_results/2026-12-15_1752_one-carry/HANDOFF.md) · [Invariant spaces](TEMPORAL_ALGEBRA.md)

I obtained a lower bound of **37 internal states** for a deterministic reader of folded pair sums whose accepted language contains 196, excludes free inputs and is closed under reverse and add. I checked 100 candidate transition tables with this many states by solving all terminal acceptance choices together. Every table failed. The state bound is a proof, whereas the search at 37 is incomplete.

## The exact problem for a transition table

Represent a positive input as a word \(ue\) where \(u\) contains sums of opposite digits, starting at the outside, and \(e\) is 19 at even width or \(20+d\) for central digit \(d\) at odd width. A nonempty \(u\) has positive first sum. An empty \(u\) requires a positive center. A free row has all pair sums below ten and a central digit below five when present. Write \(F\) for the next folded word. The [decimal criterion](../formal/Continuum/Settlement.lean) turns the proposed inductive invariant into a sufficient proof of avoidance at every positive time.

Fix a finite transition table \(\delta:Q\times\{0,\ldots,18\}\to Q\), with initial state 0. A terminal table chooses a subset of the \(11|Q|\) pairs
\[
                   C(ue)=(\delta^*(0,u),e).
\]
Legality is checked separately. Count the initial state among the internal states, with no extra charge for the external legality check or the terminal decision.

Mark any pair having a free representative. Draw an arrow \(C(w)\to C(Fw)\) for every legal input. There is an acceptable terminal table **if and only if** the pair of 196 cannot reach a marked pair. Every candidate accepting the anchor must accept the entire reachable set by induction, and a reachable mark contradicts safety. Conversely, when all reachable pairs are unmarked, accepting them gives the smallest solution for this transition table. One test therefore handles \(2^{11|Q|}\) possible terminal tables.

### Model checking over unbounded widths

The marked pairs are obtained by starting from the legal low outer symbols and closing under all pair sums below ten, then testing the end. Positive single-digit inputs are handled at the start. To form the arrows I read both input and output with the same table while a folded [arithmetic scan](masked_flow.py) enforces the correct digits. An internal cut stores the scan state and the two reader states. A growth can emit an additional pair just before the new end. That pair advances the output reader before its terminal decision.

There are at most \(1+44|Q|^2\) cut states, since a stay has four carry pairs and growth has forty formal states including the pending digit. Every first visit to a cut stores one representative prefix. Future completions depend only on the three states, so this suffices even with nondeterministic guesses of the returning carry. Joining at the center leaves exactly the ordinary addition. The implementation stores arrows encountered before their sources become reachable, activating them as soon as a new source is forced. A negative answer may stop at the first reachable mark. A positive answer requires exhausting the product.

As a positive control I replaced the forbidden set by the rows having nonzero digit sum modulo nine and started at 99. The residue of the entire symmetric sum is twice the digit sum, so zero is equivalent to divisibility by nine. The checker exhausted 397 product cuts and found 11 reachable terminal pairs, all safe for this control. It also rejects the two-state proposal accepting every nonfree row.

## Counterexamples as constraints on new readers

A failed table gives a sequence of actual representative words \(x_0,\ldots,x_m\). Set \(z_0=w(196)\), \(z_{i+1}=F(x_i)\). The terminal at \(x_i\) must match the terminal at \(z_i\), the tested reader identifies their ordinary prefixes, and \(x_m\) is free. Write \(u(w)\) for the portion before the end. Every successful reader must satisfy the clause
\[
       \bigvee_{i=0}^m
         \delta^*(0,u(z_i))\ne\delta^*(0,u(x_i)).
\]
Otherwise the same forced path would still reach a free input. Equal words give no literal. An empty clause would exhibit an actual free row of 196. The verifier recomputes every image from ordinary decimal addition before sending the clause to the learner.

For example the first rejected table confuses the even rows with folded pairs \((6,13)\) and \((3)\). The first is the row of 1675, forced after two additions. The second is free. The next table must separate these two prefixes. On the other hand a counterexample with several different substitutions only requires at least one separation. Demanding every separation would discard potentially valid invariants.

For any fixed state budget, the learner can enumerate assignments on the prefix tree of the accumulated clauses. At an already defined transition it must use the assigned target. Else it tries all named states and the first unused state, since other new names are interchangeable. Distinct states forced by the clique below can be named in advance. Every clause is tested as soon as its last prefix is colored. Unread transitions are arbitrary, so I fill them with zero and pass the table to the product checker. This finite search, without a budget on work or rounds, is complete at a fixed state size. Every new clause eliminates the entire last table. The implementation also checks a small family of clause problems by exhaustive enumeration.

The faster learner begins with the prefix tree and folds two states together, recursively identifying children with common labels. It rejects a proposed fold when it violates a clause or identifies two fixed states, and adds a state when no tested fold works. A successful local fold can preclude a smaller solution later. This heuristic supplies candidates and has no completeness claim.

## A certified set of incompatible prefixes

The [earlier calculation](agent_results/2026-12-15_1752_one-carry/HANDOFF.md) obtained 33 incompatible prefixes by crossing a forced orbit word with a terminating alternative. I allow the same proposed equality of states to be used twice, including after intervening additions. If the prefixes \(a,b\) reach the same state, then \(ar\) and \(br\) agree on acceptance for **every** suffix \(r\) making both words legal. Starting at an orbit row, alternate that substitution with any number of true additions. Reaching a free row refutes the proposed equality.

For example consider \(a=(2,2)\), \(b=(11,0)\). At time 13 the folded input is \((2,2,6,14,28)\). The final 28 denotes central digit 8. The two substitutions give
\[
\begin{aligned}
 (2,2,6,14,28)&\ \rightsquigarrow\ (11,0,6,14,28)\\
   &\ \xrightarrow{F}\ (2,2,6,11,12,19)\\
   &\ \rightsquigarrow\ (11,0,6,11,12,19)\\
   &\ \xrightarrow{F}\ (2,2,6,8,5,23).
\end{aligned}
\]
The final center is 3. Every sum there is below ten. The substitutions could preserve membership only under the assumed equality of states.

Using the first forty orbit inputs, I found 37 prefixes for which all \(\binom{37}{2}=666\) pairs admit such refutations. Of these, 662 proofs use one substitution and four use two. The list is stored as `CORE` in the [verifier](state_conflicts.py). The script reconstructs a proof for each pair and replays it separately by prefix substitution and integer addition. Bounds used when looking for such paths can omit true conflicts. They cannot invalidate an exhibited path. I make no claim that the clique is maximum.

The result applies to deterministic internal states. It does not assert a Hankel rank of 37 for arbitrary weighted observables. A second restriction comes from the [insertion theorem](SIGNATURE_ALGEBRA.md). The state after the prefix 7 cannot lie on a cycle of the transition for 9, since then some arbitrarily long insertion of 9 would preserve acceptance at the seed. The same argument excludes a 9-cycle after \((4,11)\) and a 5-cycle after \((4)\). In particular no permutation reader can work at any size.

## Search and limits

The state-merging run used the 666 verified inequalities initially. It produced 100 distinct 37-state tables. All were rejected by explicit traces, with 89 new clauses involving more than one possible separation. The checker visited 40,364 product cuts across these calls. The run stopped at the round bound. An additional bounded backtracking run with 37 states added 26 traces before reaching its limit of 500,000 assignment trials on the next table. Allowing 48 states led to the same search limit after 26 traces. These runs establish neither an upper bound on the necessary number of states nor infeasibility at 37.

Run the following from the project root with Python assertions enabled. The first command checks the lower bound without running the learner. The default learner uses state merging. The last command uses backtracking and its per-table budget.

~~~text
python -B -m research.state_conflicts
python -B -m research.regular_cegis
python -B -m research.regular_cegis --states 37 --rounds 100 --budget 500000
~~~

The CEGIS loop produces a proof only if the finite model checker exhausts all cuts without a reachable mark, or if a complete bounded search or a verified conflict argument eliminates a class. The 37-state lower bound is the unconditional result of this track.
