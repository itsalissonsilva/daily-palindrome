# Digit speeds and recurrent paths

[Classification](CLASSIFICATION.md) · [Return proof](../extensions/control/notes.md)

Use the original one-head replacement rules with regular suffix tests, empty target and possibly several choices. Length means canonical digit length of $n-1$. An infinite path of positive integers tends to infinity exactly when this length does. I measure speed by the limit of length divided by actual step count when it exists. Every deterministic infinite path on a finite control and integers either repeats a configuration and eventually cycles or leaves every bounded set. This last dichotomy needs no digit hypothesis.

## 1. Two finite graphs and one grammar

Keep the [unfinished-child graph](../extensions/control/notes.md). Split parallel edges by rule, child index and every intermediate control in the returns of the earlier children. This is finite. Keep only accessible vertices, allowing an initial segment of original digits to return before the first unfinished one. For each edge $e$ let $g_e$ count later siblings when the old higher word is nonempty and let it be zero otherwise. Its duration set $D_e$ consists of one step plus the possible total costs of the earlier returns.

These sets have a finite description. Make one variable for each true entry $A=(p,d,z,r)$ of a finite return relation. For each rule and each compatible chain of exits add the production
$$A\to x A_1\cdots A_k.$$
Use an empty right side for silent padding. Keep only productive variables. Its unary language records exactly the arithmetic durations by induction on derivation trees. Concatenate the variables for earlier siblings and one $x$ for an edge. By [the effective Parikh construction](https://archive.model.in.tum.de/um/bibdb/kiefer/IPL11.pdf) these unary languages are effectively regular. Their minimum, whether the maximum is infinite, and the finite maximum otherwise can be found directly. A reachable productive cycle in a variable dependency graph can be repeated before finishing and adds at least one step per lap. With no such cycle, evaluate minima and maxima on the finite acyclic part. Minima with recursion follow by shortest derivations, since removing a repeated variable on a branch can only shorten a tree.

In the grammar dependency graph retain the same marks for later siblings as in the unfinished graph. **Peak test.** Within a specified finite return, arbitrarily large extra canonical height is attainable exactly when its variable can reach a cycle containing a positive mark. Indeed a root-to-leaf path leaves the later siblings of its ancestors in storage. Once the older suffix is nonempty, each of these letters counts even when zero. The flag can switch from empty to nonempty at most once on a branch, contributing at most one bounded exceptional block. While empty, retained high zeros are trimmed. Thus any peak is bounded by a constant plus the marked sum on some branch. A positive circuit can be repeated on that branch, completing all other children by productivity. Without one, deletion of cycles bounds the sum. Edge excursions have unbounded peak precisely when one of their earlier-sibling variables passes this test.

## 2. All possible limiting speeds

For each reachable strongly connected component $B$ of the unfinished graph containing a circuit, let
$$
u_B=\max_{C\subseteq B}\frac{\sum_C g_e}{\sum_C\min D_e},
\qquad
l_B=\min_{C\subseteq B}\frac{\sum_C g_e}{\sum_C\sup D_e}.
$$
Use zero for a denominator of infinity, including when the numerator is zero. Only simple cycles need be considered. The minimum is zero whenever an internal edge has unbounded duration.

**Theorem 3.** The set of limiting speeds realized by infinite paths from the specified start is exactly
$$\bigcup_B[l_B,u_B].$$
The set realized by escaping paths uses just the components with $u_B>0$, retaining the zero endpoint if present.

For necessity follow the unique chain of first unfinished children of a chosen infinite execution. At successive exposures, length is a fixed starting offset plus the accumulated marks, with at most one bounded adjustment at the change of suffix flag. Times are sums of chosen durations. Eventually the walk stays in one component. Removing complete cycles leaves boundedly many edges. For the upper estimate only their bounded marks matter. For a positive lower estimate every internal edge has bounded duration. The estimates on exposure subsequences constrain any limit of the whole run. If the component has no positive mark, these exposures stay bounded, excluding escape.

For sufficiency any finite choices can be concatenated because a return depends only on its entry, exit, letter and summary. Repeat a maximizing cycle using shortest durations, or a minimizing one using longest durations when finite. Any interior value between two realized cycle ratios is obtained by mixing their total **times** in the desired proportion. In stage $j$ use integer lap counts rounded from the desired two time allocations in a budget $j$, connecting the two circuits and returning by fixed paths. The overhead is $O(j)$ through $j$ stages against $\Theta(j^2)$ total time. The unfinished part of one stage changes length by at most a constant times its duration. This proves convergence at all steps.

For zero from an unbounded edge, use a closed walk through it with a duration growing linearly in the stage number, possible because an infinite unary regular set contains an arithmetic progression. In a component with positive marks include one fixed positive lap per stage. For zero from an unmarked cycle, use $j$ unmarked laps and one positive lap each stage. In both cases the permanent height tends to infinity but divided by time tends to zero. Within the long excursions the extra height is at most linear in the current stage number, while elapsed time is quadratic. The retained suffix is never touched. Without any positive marks, repeating a fixed loop already realizes zero. This proves the theorem.

## 3. Recurrence and deterministic monotonicity

**Unbounded recurrent paths** are possible exactly when a reachable circuit of zero marks has an edge with an unbounded peak in its earlier returns. Repeat that circuit with successively larger peaks. Conversely infinitely many visits to a bounded set forbid infinitely many marked steps down the unfinished chain, since retained sites above a positive tail are permanent for this computation. After the last mark the exposed word has bounded size. Unbounded peaks require some recurrent edge of the remaining walk to admit unbounded excursions. It lies on a zero-mark circuit and passes the peak test.

Duration alone would misclassify the binary choices $1\to1$ or $1\to\varepsilon$ with zero popping. A finite return can take arbitrarily long while all words stay bounded. In contrast $1\to11$ or $1\to\varepsilon$ admits successively longer push and pop excursions from a single 1. The choices $1\to1$ or $1\to11$ give escaping paths of every speed in $[0,1]$. Pushing at square times gives length of order $\sqrt t$. Pushing at powers of two gives logarithmic length. Alternating increasingly long dominant blocks of each choice can make the limit fail to exist.

Under determinism the unfinished graph is functional with fixed durations and the eventual speed is rational. An escaping orbit has positive speed. At each phase the low-first representation is $P_i V^j Z$. Its value is $\alpha_i q^{j|V|}+\beta_i$ for rational constants by the geometric sum. Comparing adjacent expressions, with $j+1$ at return, decides eventual strict or weak increase by the leading coefficient and then the constant difference. This also gives a finite cutoff for checking monotonicity from entry. In binary the rules $1\to0111$ and $0\to\varepsilon$ from a single 1 give a decrease at every second step and positive speed. The rule $1\to11$ increases at every step from that seed.

The speed construction uses ordinary stored digits. With a length-changing decoder, growth of storage may disagree with growth of the physical integer. I do not transfer these numerical rates through the general [action compiler](RETURN_ALGEBRA_EXTENSION.md). [Pushdown mean-payoff games](https://arxiv.org/abs/1201.2829) concern a broader game setting. Here one path selects the choices, the denominator includes completed returns and the peak question concerns the intermediate stack.
