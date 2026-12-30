# Finite actions on the higher digits

The [finite-control proof](notes.md) uses the fact that the old suffix stays intact while I process a replacement. I can remove this restriction on the arithmetic rule if each transformation of that suffix comes from a finite monoid of digit transducers. The stored word still has an unchanged suffix, while a tag tells me how to interpret it.

## Hypotheses and result

Read from the units end. Let $M$ be a finite monoid with identity $e$ acting on digit words, with $gh$ denoting $g$ after $h$. I assume
$$
g(dZ)=b\,g_d(Z),\qquad b=g(d),\qquad b=0\ \Longleftrightarrow\ d=0,\qquad g_d\in M.
$$
Each action fixes the empty word. Here $g_d$ is the action remaining after the first digit. The tables are given explicitly and satisfy $e_d=e$ and $(gh)_d=g_{h(d)}h_d$. One may take the elements to be the actual word functions when they form a finite set closed under composition and taking these residual actions.

The controller sees the physical digit $d$ and the regular summary $\sigma(Z)$ as before. A rule now has the form
$$
(p,dZ)\longmapsto(r,u\,t(Z)),\qquad t\in M.
$$
I trim high zeros and stop at the empty word, which represents $n=1$.

**Proposition.** For these rules both strong and weak termination are decidable, for specified starts and universally. Their sets of inputs in each control are regular. The nilpotency criterion applies to an expanded table, and in the strong case its max-plus reader gives exact worst-case first passage times on the original input. Existence of a nonterminal cycle and existence of an escaping run remain decidable. Any failure of strong termination still has a witness in $\mathcal W_1$ after finite entry and phase refinement.

## Construction

Store a control $(p,g)$ and digits tagged by elements of $M$. The physical word decoded from the stored word $W$ with pending action $g$ is defined recursively by
$$
D_g(\varepsilon)=\varepsilon,\qquad
D_g((d,h)W)=g(d)\,D_{g_dh}(W).
$$
In particular $D_g(W)=g(D_e(W))$, by induction using the composition law. Encode an initial word with all tags and pending action equal to $e$. The tag on a letter applies to the digits strictly above it. This allows a transformation to affect the older digits without changing any newly written digits.

Store as the summary of $W$ the tuple $(\sigma(D_f(W)))_{f\in M}$. This is a regular summary because prepending $(d,h)$ replaces coordinate $g$ with $\delta_{g(d)}$ applied to the old coordinate $g_dh$. Starting with the tuple of empty summaries and closing under these transitions gives just the reachable summaries.

Suppose the stored word starts with $(d,h)$, the pending action is $g$ and the remaining stored word is $W$. Set $a=g_dh$. Consult the physical rule at $g(d)$ and the summary in coordinate $a$. For each allowed output $(r,u,t)$ put $k=ta$. The required physical output is $uD_k(W)$. If $W$ is empty, first remove all high zeros of $u$. Zero preservation guarantees that a nonempty valid $W$ never needs trimming.

* If $u$ is empty, delete the stored head and take control $(r,k)$.
* Otherwise write $u$ with identity tags except for tag $k$ on its last digit, and take control $(r,e)$.

Both branches decode exactly to the claimed output. Every legal physical move is available, and every simulated step from a valid word represents one legal physical move. Thus the two computations have the same stopping time, including time zero.

**Canonical words.** Number the identity 0 and use alphabet digits $d+qh$ in radix $q|M|$. A valid nonempty word ends at a digit with $d\ne0$. A canonical word in the new radix could instead end at $(0,h)$ with $h\ne e$. The compiler assigns these words a separate summary and pops every letter of such a word, including the last one. They all terminate, and valid starts can never generate them. The ordinary high padding symbol $(0,e)$ still has zero cost at an empty suffix. This treatment lets the universal test run on the whole expanded radix. Every valid enlarged start decodes to an allowed original start, and conversely the identity encoding covers all original starts.

## Consequences

The [return relations and dependency matrix](notes.md) now apply without alteration. Restrict the max-plus reader to the identity-tagged input digits and the initial pending action $e$. This gives the exact time in the expanded dimension bound. I do not claim that this expansion is minimal.

Valid stored words have precisely the physical length. Hence escaping runs lift and project to escaping runs. A nonterminal cycle projects to a closed walk. Repeating a physical cycle lifts to a bounded infinite computation, which contains a repeated stored configuration since the alphabet and controls are finite. This proves both existence tests.

For a growing witness the stored words at each fixed phase are $P V^j Z$. In decoding, each stored letter changes the pending action by a fixed function on $M$ and emits a single digit. The pending action at consecutive copies of $V$ is eventually periodic. After its finite entry, a whole period of copies therefore gives one fixed output block. Splitting $j$ by the period fixes the leftover copies and the action reaching $Z$. Taking common periods across the finitely many phases gives a $\mathcal W_1$ witness for $n-1$. The argument for adding one in [Section 5](notes.md) gives the statement for $n$.

## A noninvertible example

In base three take a subset of the two parities. In a higher word turn a 2 into a 1 if the number of zeros already read in that word has a parity in the subset. Other digits remain unchanged. Since the zero positions never change, composition takes the union of subsets. Reading a zero interchanges the two parities for the remaining scan. These four actions form the required monoid. Denote the even and odd singleton actions by $E$ and $O$.

For the terminating test I used this table, in low-first order.

| Low digit | Higher word | Replacement | Action on higher word |
| --- | --- | --- | --- |
| 0 | Nonempty | $\varepsilon$ | $E$ |
| 1 | Any | $\varepsilon$ | $O$ |
| 2 | Contains 2 | $10$ | $E$ |
| 2 | Contains no 2 | $1$ | $O$ |

Each original 2 takes at most three steps including its descendants, since no rule creates a 2. The other digits pop in one step. A word of length $L$ consequently takes at most $3L$ steps.

The [program](actions.py) verifies the monoid identities, compiles this table and checks the resulting certificate independently. For $0\le n-1<3^8$ it also transforms the physical suffix directly on each step and compares that answer with a full decoding of the stored word. All 55,263 steps and 6,561 stopping times agreed. Replacing the two rules on 2 by a single rule emitting 2 with action $E$ gives a cycle, while emitting $21$ with action $E$ gives escape. The checker verifies both certificates. Run `python -B actions.py` in this directory to repeat the tests.

The finiteness assumption is on the entire set of compositions and residual actions. Even adding one modulo the length-dependent radix power takes only a finite carry in one scan, yet its iterates on words of length $L$ have period $q^L$. That operation also changes zero positions. The construction above leaves termination for such suffix operations open.
