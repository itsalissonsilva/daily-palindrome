# Rewriting methods for decimal reverse and add

17 December 2026 · [Checkpoint analysis](ORDERED_DESCENT.md) · [Carry replay](rewrite_pumping.py) · [Tests](../tests/test_rewrite_pumping.py)

**Both directions remain open.** I would first try to certify universal termination by comparing two entire rows at once. For a proof in the opposite direction I would look for a nonempty regular language on which the safe checkpoint map is total and closed. These are distinct proof obligations. A failure to find either certificate provides no inference about the other.

I ranked the methods by how much of the current decimal model they can use, whether a proposed proof can be checked at every width, and which assumptions still need proof. The ranking concerns what I would try next. I have no estimate of the probability that either conjecture is true. Sections 2 through 4 give deductions for this project, with the general results they use cited separately.

## 1. The relation to verify

Write \(T(n)=n+\mathrm{rev}(n)\) and count a hit only at positive time. The full row is \(p_i=d_i+d_{w-1-i}\) in units-first order. Every symmetric row over \(0,\ldots,18\) with positive edge and an even center sum for odd widths can be split into digits with a nonzero leading digit. All such splittings have the same next integer. The [decimal criterion](../formal/Continuum/Criterion.lean) says that an addition hits precisely if the input sums are all at most 9 or all in \(\{0,11\}\). Both cases must stop a computation, including an overflow like \(29\to121\).

Fold the row from the exterior to the center. Write one letter per pair and a final marker for an even width or the actual doubled center digit. This encoding has length \(\lfloor w/2\rfloor+1\). The [existing transducer](agent_results/2026-12-15_1752_one-carry/experiments/folded_automata.py) reads the two carry streams from opposite ends, checking the guessed stream against the center. Equivalently a synchronous automaton can guess the carries, check the successive recurrences and verify output letters with bounded delay. A growth shifts the mirror matching by just one column. The center markers handle the change of parity. Pad the shorter word on the right when reading a pair.

Let \(D\) consist of legal inputs to a width growth G. Write \(xRy\) when the next checkpoint is \(y\) and every addition from \(x\) up to and including the one producing \(y\) avoids a palindrome. A stay S at least doubles the positive outer sum, so there are at most four consecutive stays. Thus \(R\) is the union of the five guarded compositions \(\mathrm{G}\mathrm{S}^j\), \(0\le j\le4\), ending in \(D\). The intermediate words in each composition can be guessed on extra padded tapes and projected out. Legality, growth, the two hit tests and the final checkpoint condition are regular. Hence \(R\) is a synchronous regular partial function, with \(w(y)=w(x)+1\).

Every seed either hits or reaches a checkpoint after at most four stays. Conversely every word of \(D\) is realizable. **Universal termination is equivalent to the absence of an infinite \(R\)-path.** A finite word starting such a path already gives a decimal witness. An input which is itself a palindrome is allowed in this positive-time convention. If desired, restart after the first safe addition.

## 2. Ranked methods

### 1. Inductive transition invariants with an infinite clique test

Podelski and Rybalchenko cover all strictly positive reachability pairs by a finite union of well-founded relations. Their proof uses Ramsey's theorem to rule out an infinite execution. [Transition Invariants, Theorem 1 and the section on inductive relations](https://swt.informatik.uni-freiburg.de/berit/papers/transition-invariants.pdf). Bergsträßer, Ganardi, Lin and Zetzsche give a decision procedure for an infinite directed clique in a synchronous regular word relation. The NL bound is for the supplied nondeterministic finite automaton. Constructing the automaton and discovering a certificate can cost much more. [Ramsey Quantifiers over Automatic Structures, Theorem 2.2](https://arxiv.org/pdf/2205.09015).

I would combine these results as follows. Propose a regular relation \(H\) on two folded checkpoints of strictly increasing width. Require

1. \(R\subseteq H\).
2. \(H(x,y)\land R(y,z)\Longrightarrow H(x,z)\).
3. There is no infinite sequence of distinct words \(x_0,x_1,\ldots\) with \(H(x_i,x_j)\) for **every** \(i<j\).

The first two checks reduce to emptiness by products, projection and complement. They imply \(R^+\subseteq H\) by induction. Every infinite execution has distinct widths, so it would violate the third check. An infinite chain of consecutive \(H\)-edges alone need not violate it. An infinite clique in an overestimate can also be spurious. It rejects that certificate.

**An equivalent order.** Put \(P(y)=\{y\}\cup\{x:H(x,y)\}\). An actual step \(yRz\) implies \(P(y)\subsetneq P(z)\), since all old members persist and \(z\) is new. Define \(y\succ z\) by \(w(y)<w(z)\) and \(P(y)\subseteq P(z)\). This is a regular transitive relation. A single existentially quantified word witnesses failure of inclusion. An infinite descending sequence would be an \(H\)-clique, since each earlier word belongs to every later profile. Conversely a transitive regular descent order containing \(R\) can itself serve as \(H\) after restriction to increasing widths. Thus testing the three conditions permits the search to omit transitivity without losing the possibility of extracting an order.

There is no proof here that termination implies the existence of a **regular** certificate. For unrestricted relations one could use \(R^+\) itself. Section 3 explains why that particular choice causes trouble. For comparison, the finite fixed-length setting in [Lin and Rümmer, Regular Model Checking Revisited, §3.3](https://arxiv.org/pdf/2005.00990) allows a simpler argument. Strict increase of decimal width already gives a transitive irreflexive relation and would allow an infinite run.

### 2. A regular language closed under safe return

This is my first choice for **disproving** universal termination. Endrullis and Zantema characterize nontermination by a nonempty set without normal forms that admits continued rewriting inside the set. Finite automata give checkable instances even in some systems with no ordinary loop. [Proving Looping and Non-Looping Non-Termination by Finite Automata, Theorem 3](https://arxiv.org/pdf/1505.00478).

Here the next checkpoint is unique if defined. Find a regular \(L\subseteq D\) with
\[
 L\ne\varnothing,\qquad L\subseteq\mathrm{dom}(R),\qquad R(L)\subseteq L.
\]
Then choose a shortest word in \(L\) and split it into digits. Every iterate of the checkpoint map is defined. No seed, return period, central wave or prefix width needs to be selected in advance.

The [existing classification checker](STRUCTURAL_PROOF.md) asks for an anchored invariant. For the unanchored version, fix a finite automaton that assigns a color to each checkpoint. Discard empty colors and every color containing even one word outside the domain of \(R\). Repeatedly discard a color if any member steps into a discarded color. The remaining union is the greatest closed safe union for that classification. Every deletion is forced by totality or closure, proving maximality. If empty, this excludes only unions of those colors. An infinite orbit need not have a regular invariant of this kind.

### 3. Size-change termination and dependency pairs

This is the first method I would try among techniques developed specifically for recursive calls and term rewriting. [Thiemann and Giesl](https://cl-informatik.uibk.ac.at/files/Members/rene/paper/AAECC05SizeChange.pdf) combine size change with dependency pairs. [Ben-Amram](https://arxiv.org/abs/1005.0253) develops the relation between size change, monotonicity constraints and rankings.

A growing word can contain a decreasing distance. For example, track a marked cut and the length of an interval of sums 9 that transmits a carry, or the distance from an exterior cut to the next high sum supplying it. A graph edge records a proved weak or strict comparison between old and new distances. For ordinary finite size-change graphs, each idempotent graph in the nonempty composition closure on a return must have a strict self-edge. Under the sound graph interpretation this forces an infinite descending thread on any infinite run.

The decimal work is to prove that comparisons cover **every** safe return and that the measured intervals have consistent successors. A disappearing interval followed by a newly born interval can restart the measure. The [fixed exterior calculation](ORDERED_DESCENT.md) gives \(d+s=H\) for the transfer spacing of a compatible exterior. It assumes a fixed cut and does not show that arbitrary surviving orbits carry that cut. I would first try a comparison across a merge or a new run born beyond the cut. A graph argument confined to the old exterior would address a much smaller conjecture.

### 4. Local termination, semantic labels and restricted contexts

[Endrullis, de Vrijer and Waldmann](https://joerg.endrullis.de/assets/papers/termination-local-2009.pdf) study termination on a specified language using partial models and labels. [Geser, Hofbauer and Waldmann](https://arxiv.org/pdf/2003.01696) develop sparse tiling using overlap closures and restricted alphabets. These techniques help preserve the legal domain when compiling one arithmetic step into local rules.

A concrete warning comes from [the segment from time 1 to 475](ORDERED_DESCENT.md). The full row of 887 reappears centrally, yet the embedded next row has sums \(12,13,13,12\) where the isolated computation gives \(6,13,13,6\). A literal substring match does not permit a second use of the isolated reduction. In a local implementation I would require a unique scan position, two ends, the center marker, a checked incoming carry on each side and a phase for the growth shift. A sweep must end because its distance to the relevant delimiter decreases. Prove that the completed sweeps give exactly the safe relation and exclude infinite runs made entirely of intermediate operations. The current synchronous relation avoids this additional proof obligation.

### 5. Matrix interpretations and relative termination

[Endrullis, Waldmann and Zantema](https://joerg.endrullis.de/assets/papers/termination-matrix-2008.pdf) treat matrix interpretations and distinguish top termination from unrestricted rewriting. [Yolcu, Aaronson and Heule](https://arxiv.org/pdf/2105.14697) develop arithmetic rewriting for Collatz and use natural and arctic matrix methods to prove weaker statements. Their results do not settle Collatz.

A product of noncommuting matrices can retain order information lost by a sum of local costs. A well-founded comparison of the values at the distinguished root can use legal end markers. Relative termination would allow weak decrease on all rules and strict decrease on selected ones, provided every remaining infinite derivation is separately excluded. For example, every infinite decimal orbit has infinitely many growths. A valid strict decrease at growths and weak decrease at stays would suffice. Section 4 rules out the elementary additive carry implementation. It leaves genuinely order-sensitive products open. I rank this below size change because a proposed matrix comparison still needs a proof for the full guarded relation or a sound compilation.

### 6. Recurrent pairs for a constructive counterexample

[Payet, Recurrent Pairs Revisited](https://lim.univ-reunion.fr/staff/epayet/Research/Resources/lopstr25-1.pdf) gives nontermination criteria using interacting reductions with contexts and substitutions. This suggests looking for two compatible families where the first changes a boundary state and the second restores it, possibly increasing different repetition counts. The cited criterion concerns rewriting with its own closure assumptions. Decimal insertion must satisfy the actual two-sided carry test at each stage.

For the [current guarded insertion test](ORDERED_DESCENT.md), an alternating fixed exterior must handle at least three terminal nines at each transfer. Two intervening stays permit another behavior. A complete two-family certificate would give the entrance word, an invariant domain of repetition counts, exact carries on the two interfaces and a safe return to that domain. Matching two examples does not establish the induction. This route imposes more structure on the counterexample than method 2.

### 7. Polygraphic termination and homotopy

[Guiraud](https://arxiv.org/abs/cs/0702040) develops termination interpretations with quantities flowing through diagrams and a cost for the computation. A possible use is to treat opposite carry streams as separate inputs and outputs, with a well-founded cost for completing a sweep. The cost would have to decrease over successive completed additions as well, or be part of a separate proof of that decrease.

Coherence identifies competing derivations. [Alleaume and Malbos](https://math.univ-lyon1.fr/homes-www/malbos/Art/cohedecreasing.pdf) obtain coherence results under hypotheses that allow nontermination. At the level of complete additions the safe decimal map is already deterministic. The abstract system \(i\to i+1\) on natural numbers has unique directed paths between comparable objects and runs forever. A homotopy between different orders of carry processing could justify a change of implementation. It needs an additional obstruction to an infinite path to settle the conjecture.

## 3. Two constraints on method 1

### Exact synchronous reachability would prove escape

**Proposition.** In the folded encoding above, if \(R^+\) is synchronous regular, some positive decimal seed never reaches a palindrome at positive time.

For a synchronous regular relation with only finitely many outputs per input, output length exceeds input length by at most a uniform constant. An accepting run with a longer excess would repeat a state while reading only padding on the input. Repeating that loop gives infinitely many outputs for the same input. This is the word length bound of [Khoussainov, Nies, Rubin and Stephan, Proposition 3.1](https://www.cs.auckland.ac.nz/~nies/papers_till_09/KhoussainovNiesEA_AutomaticStructuresRichnessLimitationsJOURNAL.pdf).

The [delay construction](UNIVERSAL_TERMINATION.md) gives a palindrome \(1^L8^L1^L\), \(L=2m-1\), with at least \(m\) subsequent safe additions. Exponents denote repetition. Its blocks of sums 2 and 16 follow the cycle \(2,4,8,16,14,10\) three positions apart, losing at most one site per end per addition. At least one surviving high sum excludes both hit routes. At most four consecutive stays are possible. Hence safe checkpoint paths have arbitrarily large width gain and therefore arbitrarily large folded length gain.

If all seeds terminated, determinism would make each output set of \(R^+\) finite. The length bound contradicts the delay construction if \(R^+\) is synchronous regular. This proves the proposition. It gives no proof of regularity. The restriction concerns this encoding and synchronous padding. It does not exclude other encodings or asynchronous transducers. Methods assuming effective regularity of reachability, such as [Esparza and Krasotin, MFCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.45/LIPIcs.MFCS.2025.45.html), would need that hypothesis justified here.

**Why an overestimate can still work.** Every regular \(H\) covering \(R^+\) must have infinitely many outputs at some input. Those outputs need not lead to one another. On toy words \(a^k b^n\), the step \(a^k b^n\to a^{k-1} b^{n+2}\) for \(k>0\) gains one letter and always terminates. Strict decrease in the initial run of \(a\)'s is synchronously recognizable. It allows arbitrary output tails of \(b\)'s and has no infinite directed clique.

### Separate finite summaries of the two words always fail

**Proposition.** Suppose that for all sufficiently large positive width gaps, membership in \(H\) depends only on a finite label of each word and the gap modulo a fixed integer. If \(R^+\subseteq H\), then \(H\) has an infinite directed clique.

Refine labels by width residue, combining the two endpoint label functions if needed. Choose a safe path long enough, starting above every width occupied by a finite label class. Such paths exist by the same delay family. If there are \(q\) labels and the threshold is \(b\ge1\), take more than \(qb\) consecutive checkpoints. Two have the same label and width gap at least \(b\). They belong to \(H\), with gap residue zero. Their common label class is infinite, so it contains an infinite subsequence of strictly increasing widths spaced by at least \(b\). Every forward pair has the same accepted data. This proves the claim.

A finite list of residues, edge types and carry flags computed independently for each endpoint cannot work this way. A two-tape automaton can compare positions at an unbounded distance from the edge, as in the toy example. The proposition does not concern the one-word language in method 2.

## 4. A carry-labelled rank ruled out by two segments of 196

I previously proposed adding the two incoming carries to each column before searching for a decreasing sum of adjacent costs. The following argument rules out that proposal with the specified boundary terms. It uses actual decimal computations for the decrease and a spatial repetition argument for the global lower bound.

Set \(c_0=0\), \(c_{i+1}=\lfloor(p_i+c_i)/10\rfloor\) and
\[
 s_i=(p_i,c_i,c_{w-1-i}).
\]
Allow arbitrary fixed real costs on individual tags and ordered adjacent tag pairs, plus a term depending on the first and last tags. Require a lower bound on all legal comparison rows and strict decrease across every safe comparison. The comparison times can be every addition, every checkpoint, or every checkpoint followed by a stay.

### Full row

At time 1 the integer is 887, with tags \(A,B,C\) given by
\[
 A=(15,0,1),\qquad B=(16,1,1),\qquad C=(15,1,0).
\]
There are 210 safe additions from time 1 to 211, including 90 growths. Let \(z\) be the 93 tags at time 211. At positions \(0,33,34,58,59,92\) they are \(A,A,B,B,C,C\), respectively. Both endpoints of the time segment are checkpoints followed by a stay. Define a word using zero-based slices with the upper bound excluded,
\[
 W_k=(z[0:33])^k\, A\, (z[34:58])^k\, B\, C\, (z[60:93])^k,\qquad k\ge0 .
\]
Then \(W_0=ABC\) and \(W_1=z\).

* The outer blocks reflect each other with the carry coordinates exchanged. The middle piece is \( (B U)^k B\), where \(U=z[35:58]\) reflects to itself with that same exchange. Its central sum is 6 for odd \(k\) and 16 for even \(k\).
* Along adjacent tags \((a,f,r),(b,g,s)\) the recurrences are \(g=\lfloor(a+f)/10\rfloor\) and \(r=\lfloor(b+s)/10\rfloor\). Each repeated block traverses a walk returning to the same tag. Every join preserves the recurrences, and the initial incoming bit stays zero. With the reflection symmetry, the tags are the actual decimal carries.
* Every row therefore has a legal digit realization. Its outer sum 15 gives growth to outer sum 6, then a stay. If a nonpalindromic input is required, the two edge digits can be 9 and 6.

Each walk adds the same tag and edge counts per copy, leaving the endpoint tags fixed. Hence for any proposed cost
\[
 V(W_k)=V(W_0)+k\big(V(W_1)-V(W_0)\big).
\]
Strict descent along the actual segment gives a negative slope, contradicting the global lower bound. This also precludes a well-founded lexicographic descent built entirely from such affine components, since the sequence of vectors would descend indefinitely.

### Oriented half including its center

A second segment handles the convention in which only the exterior through the odd center is counted and the center carries its ordinary tag. At time 4166 the width is 1743. Let \(h\) be its first 872 tags. Positions \(0,114,115,871\) are \(A,A,B,B\). Starting at time 1, every addition through time 4166 has avoided a hit. Repeat the two walks to form
\[
 (h[0:114])^k\, A\, (h[115:871])^k\, B .
\]
Reflect this half with the carry coordinates exchanged, omitting the duplicate final \(B\). The equal incoming bits at \(B\) and the reflected adjacent recurrences verify the join. The center sum is always 16. Both endpoints are marked checkpoints. The same affine calculation applies to the oriented half.

The proof uses no assertion that \(k>1\) occurs on the trajectory. It assumes a lower bound on the entire comparison domain. It leaves open arbitrary extra finite corrections, separate center or position treatments outside these conventions, and a lower bound proved only on a smaller invariant set. Spatial repetition alone gives no infinite decimal computation.

## 5. Decision rule and first failed comparison

I would implement the two-word version of the [one-word classification argument](STRUCTURAL_PROOF.md). Fix a deterministic finite automaton reading the padded pair \((x,y)\) jointly on the domain \(x,y\in D,\ w(x)<w(y)\). Call the final state its color.

1. Mark every color realized by a pair in \(R\).
2. Add an edge \(a\to b\) if **one triple** \(x,y,z\) has color \(a\) on \((x,y)\), satisfies \(yRz\), and has color \(b\) on \((x,z)\). This is a finite automaton emptiness question.
3. Close the marks along these edges. Accept the union of marked colors as \(H\). Every marked color is forced by one of the first two conditions in method 1, and that union satisfies both. It is therefore the least possible union for the chosen classifier.
4. Apply the infinite clique test. If it finds a clique, every larger union for this classifier also fails. If none exists, recheck the relation inclusions and the clique certificate independently before claiming universal termination.

### A test of the first comparison

Skip the outer pair and the center marker. A high sum of at least 10 sets the outgoing carry to 1 and a low sum of at most 8 sets it to 0. A 9 transmits its input bit. Consider a classifier recording the relative order, including ties and absence, of the first high, first low, last low and last high positions across both words. Let it see the outer sums as well. This comparison can measure unbounded distances jointly. It still fails.

The actual safe GS return is
\[
 993219987700078\ \to\ 1863227777612477\ \to\ 9605395554836158 .
\]
The pair letters at the two checkpoints, omitting their markers, are
\[
 (17,16,3,2,1,16,16),\qquad (17,11,1,11,6,17,9,10).
\]
Their four positions in the stated order are \((1,2,4,6)\) and \((1,2,4,7)\). For \(k\ge2\) take a legal checkpoint with pairs \((17,16,3,2,1,16^k)\) and odd center sum 16, with the exponent denoting repetition. Its positions are \((1,2,4,4+k)\). Every earlier and later pair in this infinite family has the color forced by the single real return. Thus the classifier already forces an infinite clique in step 1. No reachability computation is needed. This example assumes that markers, parity and numerical gaps are omitted from the color.

**Next comparison.** On the common pair positions record whether a low sum becomes high, a high sum becomes low or a 9 changes its carry behavior. For the last test, annotate each side with the actual incoming bits and compare the transmitted bits where both sums are 9, recording entry to and exit from 9 separately. At position 3 the genuine return takes 2 to 11, whereas the family agrees everywhere on the common pair positions. That single extra flag separates these examples. It need not remove every clique after closure. Require a failed comparison to provide a specific reason for refinement, following the implication-example approach of [Chen, Hong, Lin and Rümmer](https://arxiv.org/pdf/1709.07139). The increasing lengths here require padding.

This procedure for pairs is proposed work. The arithmetic replays below are implemented. Neither an admissible \(H\) nor a nonempty closed \(L\) has been found here.

~~~powershell
python -B -m research.rewrite_pumping
python -B -m unittest tests.test_rewrite_pumping tests.test_ordered_descent tests.test_termination tests.test_structural_separator
~~~

The controls check the finite orbit data and sample repetitions. The arguments in sections 3 and 4 supply the unbounded quantifiers. These deductions have not been formalized in Lean.
