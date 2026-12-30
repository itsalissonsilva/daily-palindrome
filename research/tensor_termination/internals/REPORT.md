# Classifying internal arithmetic dynamics

Sixth investigation · [Previous report on controlled growth](../controlled/REPORT.md) · [Replay](verify.py)

**I would classify the internal dynamics by the actions that can recur at one state, then by the information lost when a path is summarized.** On a finite graph of rational affine updates this gives an exhaustive growth theorem, including the exact polynomial degree. A separate cycle calculation decides when repeated numerical increments can sustain a run. Neither answer can be inferred from the other.

Takemura's classification leads to a precise way of separating these questions. Its determinant records signed assignments using every row and column. Keeping the other coefficients of a related determinant recovers every closed-walk weight count. For normal squares of order four a single fourth derivative gives the full classification up to state relabeling and reversing every arrow. I also obtained a construction answering Takemura's higher-order existence question.

## 1. Which classification to use

| Question | Data to retain | What is determined |
| --- | --- | --- |
| Can a closed trajectory be repeated? | Feasible entry and exit states, including the necessary tests on the stored data | Whether cutting and rejoining paths preserves admissibility |
| How many distinct affine actions can occur? | Commutation of returns, common centers, independent multiplier directions, and the maps between recurrent components | [Exact growth degree or exponential growth](GROWTH.md) for a finite graph of rational affine updates |
| How large can the coefficients become? | Maximum cycle product and translations on cycles with product one | [Bounded, linear or exponential magnitude](SIZE.md), including resets and fixed input values |
| Can a single numerical register survive forever? | Signed increments, extreme cycle means and the maximum deficit before entering a cycle | [Exact thresholds](TRANSFER.md) for weak and strong termination on a finite one-counter graph with constant increments and stopping at zero |
| Which summaries preserve internal behavior? | Histograms of closed walks, changes under relabeling, and ordered products when updates do not commute | [296 internal classes](TRANSFER.md) at order four and [an exact two-moment decoder](collatz/REPORT.md) for classical Collatz words |
| Which observed digits recover the hidden state? | Reversal sectors of the carry row and the change in width | [An exact recovery criterion and sharp ambiguity counts](reversal/REPORT.md) for reverse-and-add |

The first row is a prerequisite. In a finite automaton each accepted word is a permitted path by definition. In an arithmetic system, a path between abstract states can be a spurious combination of individually feasible edges. The [earlier residue construction](../controlled/RETURNS.md) proves finite realizability for its odd-multiplier model. The same conclusion cannot be assumed for an arbitrary collection of guards. Even when every finite word is realizable, different lengths can require different initial integers.

## 2. An exhaustive result for regular control

Use a finite graph with designated sources and targets, with each edge carrying $x\mapsto ax+b$ over the rationals. Count distinct compositions reached within $k$ edges, or distinct images of one rational point. Arbitrary regular restrictions on edge histories can be incorporated into the graph. The [proof](GROWTH.md) and [classifier](affine.py) handle negative slopes and resets.

1. Split at the last reset and lift signs to a two-copy graph. Trim to useful vertices. Within each strongly connected component, transport every edge to one root using fixed paths.
2. If two actual returns to the same root do not commute, their two orders give equal-length words with the same slope and different offsets. An additional common suffix if needed and a bounded repetition separate every binary choice. Growth is exponential.
3. Otherwise, every recurrent component acts in suitable coordinates by identities, by translations, or by dilations around a common center. A translation contributes degree one, and the degree of a dilation block is the rank of its prime exponent vectors.
4. Across a fixed route through components, transport the centers by the connector maps. Merge consecutive translations and consecutive dilations at identical centers. Sum the remaining contributions and maximize over routes. The proof gives a matching lower bound even when different phases use the same primes.

The possibilities are a finite set, $\Theta(k^d)$ for a positive integer $d$, and $\exp(\Theta(k))$. They exhaust this model. Every degree occurs. In the all-prefix version every positive degree and exponential growth can coexist with each of bounded, linear and exponential ordinary coefficient magnitude.

A small example explains the role of the controller. Allow $x\mapsto2x$ first and $x\mapsto4x$ in a later irreversible phase. There is just one independent exponent. Moving the second center to 1 raises the degree to two. Allowing both distinct centers in either order at the same state gives exponential growth. Edge multipliers alone cannot detect either change.

**Scope.** Arithmetic controllers with unrestricted repeated prefix edits can encode two counters even with a cyclic residual group. With two independently writable fixed-width fields, universal termination across widths is already undecidable. See the [one-odometer simulation](../residuals/ODOMETER.md) and the [two-field boundary](../controlled/BOUNDARY.md). These results rule out an exhaustive decision algorithm for the unrestricted class. They do not interfere with the exact graph classification above.

## 3. What the magic-square comparison resolves

For an oriented normal order-four square $M$, form
$$
K_4(M)=\left.\frac{d^4}{dt^4}\det\!\left(I-[e^{tM_{ij}}]\right)\right|_{t=0}.
$$
The exponential is entrywise and the identity is outside it. Retain the original integers and the sign. This one integer separates all 296 classes under simultaneous row and column relabeling with optional transpose. One more orientation bit separates all 592 classes when the direction matters.

| Observation | Number of classes on the 7,040 oriented matrices |
| --- | ---: |
| Takemura first appearance degree | 3 |
| Degree and absolute first nonzero value | 51 |
| Entire signed histogram of permutation sums | 99 |
| Ordinary rational matrix similarity | 140 |
| Every alternating moment of every positive ordinary power | 206 |
| Closed-walk weight counts at every length, equivalently $K_4$ on this census | 296 |
| Directed state relabeling alone | 592 |

These partitions do not form a single increasing chain. The [ordinary-power study](magic/REPORT.md) gives two matrices that agree in every alternating moment of every power and differ in rational similarity, and a converse pair. A joint observation retaining the same permutation at powers one and two together with its fixed-point count recovers precisely the 296 classes. The [transfer calculation](TRANSFER.md) independently obtains those classes from the fourth derivative. Derivatives through three, even keeping every coefficient in the length variable, yield only 259.

Changing which diagonal identifies sources with destinations gives two $K_4$ values for each of the 880 dihedral representatives. Their unordered pairs give exactly the 220 orbits of the order-32 transformation group. The resulting graph on 296 vertices consists of 112 isolated pairs and 18 complete graphs on four vertices. This follows from the three possible opposite-state matchings, which together with identity partition the sixteen cells.

### A genuine termination distinction

Consider the controlled counter $x\mapsto\max(0,x+2M_{ij}-31)$ on a move $i\to j$, allowing all choices and stopping at zero. I chose this rule to distinguish the repeated use of a high entry from a single visit. Two column-reversed squares with identically vanishing Takemura moments have maximum cycle means 15 and 16. In the first, every positive start stops under every choice. In the second, a self-loop increases the counter by one forever. The [two matrices and proof](TRANSFER.md) show exactly how the difference arises.

Across all orientations there are **5,152 strictly decreasing in maximum cycle mean, 224 neutral and 1,664 expanding** at this cost. These counts are specific to the rule above. Interpreting $M/34$ as transition probabilities instead, exactly 192 orientations reach the uniform distribution from all starts in finite time, always at three steps. Ordinary powers, additive paths and entrywise exponentials perform different operations.

## 4. Higher orders and matrix powers

[Takemura's Section 12](https://arxiv.org/html/2601.06131v1) asks about existence in higher orders, construction of the 16 fourth-order classes and behavior under powers.

* **Existence.** The [all-orders proof](EXISTENCE.md) constructs a completely alternating normal magic square for every $n\ge4$ and rules out the three smaller orders. Five explicit seeds and two border formulas suffice. Each border preserves a dependence among the columns of the entrywise exponential. The [constructor](construct.py) returns a square and column certificate.
* **Construction at order four.** A pair of simple row relations gives every one of the 16 dihedral classes, with the converse certified by exhaustive generation. The [ordinary-power study](magic/REPORT.md) also gives an independent construction in every order divisible by four.
* **Powers.** In all 128 completely alternating orientations of order four the first nonzero degree alternates between infinity at odd powers and four at even powers. For arbitrary rational matrices of any fixed order at least two, the [recurrence theorem](POWERS.md) makes the degree sequence eventually periodic. It computes an eventual period and its values without providing a general bound on the last exceptional power.

## 5. Arithmetic applications

**Classical Collatz.** Use the shortcut convention $T(2z)=z$, $T(2z+1)=3z+2$. A parity word of length $k$ with $h$ ones gives the normalized integer matrix
$$B(w)=\begin{pmatrix}3^h&C_w\\0&2^k\end{pmatrix}.$$
The diagonal leaves the order undetermined. The first two signed permutation moments together recover the entire word, even when $k$ is unknown. The first appearance degree alone is always one. This is an explicit example where the appropriate observation depends on the normalization and the arithmetic constraints.

The [ordered-word analysis](collatz/REPORT.md) proves that for every fixed budget of literal and overlapping-copy instructions, the possible failures of descent at a first coefficient crossing form an effectively computable finite set. Through **43 instructions** there are no failures for $n\ge2$, using [Rozier and Terracol's reported verification and Rhin's bound](https://arxiv.org/pdf/2502.00948). The new prefix check covers 20,571,425 choices, with pruning by exact residue constraints. I did not repeat the external verification through $2.8\cdot10^{19}$. The first coefficient crossing here means the first $3^h<2^k$. This is a different stopping rule from the [earlier rational-threshold counter](../controlled/COVERAGE.md). Neither argument proves every positive orbit reaches 1.

**Reverse-and-add.** At fixed input width, the row of sums of opposite digits determines the entire positive-time integer trajectory. The reversal-even part of a carry row recovers the complete carry row. A number of observations of order $\log b$ suffices to reconstruct the initial fold in base $b$, uniformly in width. The reversal-odd part, even with the next fold provided, gives a unique predecessor fold when the width stays fixed and can admit exponentially many when it grows. Of the first 219 growth events within 512 additions from decimal 196, 218 admit at least two such folds. The [proof and sharp counts](reversal/REPORT.md) concern possible states at that instant. They do not establish reachability from a particular earlier seed or resolve the fate of 196.

## 6. Reproduction and use

Run the following from the directory containing this report, with Python 3.10 or later and assertions enabled. These commands use only the standard library.

~~~text
python -B verify.py
python -B construct.py 17
python -B square.py
python -B square.py 1 7 14 12 9 15 4 6 8 2 13 11 16 10 3 5
~~~

The [replay](verify.py) compares exact saved outputs. The [square classifier](square.py) reads the [7,040-row census](orientations.csv) and returns the moment, orientation bit, group key, extremal cycles and counter thresholds. With no entries it runs the two completely alternating examples. A null least survivor means all positive inputs terminate strongly from that vertex. A null largest hitting start means every positive input has some terminating choice. Costs can be changed with the cost option. The [affine classifier](affine.py) takes edges, initial vertices, final vertices and an optional point. Its output is a nonnegative polynomial degree, the exponential case or a separate empty-language code.

The all-order construction and the general growth and recurrence results are written mathematical proofs. Exact finite classifications rely on the enumerations described in their chapters. The scripts implement those calculations. The general arguments have not been formalized in a proof assistant and I have not established publication priority.

The illustrated note presents the all-orders construction separately. The [layout script](note.py) uses ReportLab. A LaTeX manuscript contains the same construction and can be typeset independently.
