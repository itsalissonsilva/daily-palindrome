# A finite check for growing words

A return from one integer to itself proves a cycle. Binary reverse-and-add has no such return, since every addition increases the integer. I used the same check for a cycle and for growth by allowing the words at a given phase to depend on the number of previous returns.

## Statement and proof

Fix a radix $B\ge2$ and a list of $p$ phases. Each phase consists of fixed words and blocks $U^t$, all using the same integer $t\ge0$. For example $A U^t C V^t D$ has two growing blocks. Here I write the most significant digit first. Assume a direct finite calculation reaches the first phase at $t=0$ without passing through the target. For reverse-and-add the word represents the integer itself. For a residue map it represents either $n$ or $n-1$, with the convention fixed for all phases.

**Proposition.** There is a finite exact test for the following certificate. The words are canonical positive words, phase $i$ goes to phase $i+1$ at the same $t$, the last phase goes to the first at $t+1$, and no phase meets the target. For residue maps this version requires a fixed input residue for each phase. Acceptance proves avoidance for every time. If the first phase contains a nonempty repeated block, the represented values on returns tend to infinity.

**Proof.** For a word $D$ of length $\ell$ and positional value $v$, use the matrix

$$
A_D=\begin{pmatrix}B^\ell&0\\v&1\end{pmatrix}.
$$

The bottom left entry of $A_D A_E$ is the value of the concatenation $DE$. With $z=B^t$, a repeated nonempty block contributes

$$
A_{D^t}=\begin{pmatrix}z^\ell&0\\v(z^\ell-1)/(B^\ell-1)&1\end{pmatrix}.
$$

The product has polynomial entries over the rationals. Empty blocks contribute the identity. Testing the leading digit at $t=0,1$ suffices because the location of the first nonempty block is fixed for $t\ge1$. Reversing the order of the blocks and reversing each block at its written width gives the polynomial of the reversed integer, including any trailing zeros of the input.

Let $P$ be the current value polynomial, with the offset added for residue maps. Let $Q$ be the next polynomial, substituting $Bz$ for $z$ on return. For reverse-and-add check $P+\operatorname{rev}(P)=Q$, where the reversal is evaluated from the word. For $F(qm+r)=\alpha_r m+\beta_r$ check $qQ=\alpha_r(P-r)+q\beta_r$. Equality on infinitely many powers is equivalent to equality of coefficients.

For residue $r$ and degree $D$, check $P(B^i)\equiv r\pmod q$ for $0\le i\le D$. The integer sequence $P(B^t)-r$ satisfies the monic recurrence with characteristic polynomial $\prod_{i=0}^D(X-B^i)$, since each exponential satisfies its own linear factor. Hence the congruence holds for all $t$, even when denominators in the coefficients are not invertible modulo $q$.

For target avoidance take the difference $P-\operatorname{rev}(P)$ or $P-1$. Reject the zero polynomial. Clear denominators and remove powers of $z$. A positive integer root divides the remaining nonzero constant coefficient. Testing powers of $B$ up to its absolute value therefore decides avoidance, including the intermediate phases. Induction on returns proves the proposition.

[blocks.py](../certificates/blocks.py) performs the contractions and comparisons. The two by two matrices are over a polynomial ring. Their coefficients grow with the templates. This is a finite verification procedure for a supplied family, with no bound on the time needed to find one.

## Checks on distinct systems

* **Binary 22.** After the four additions in the [word proof](../reverse_add/notes.md), the first phase is 180. For $z=2^t$ the checker derives the four polynomials $192z^2-12z$, $192z^2+36z-3$, $384z^2-24z$, $384z^2+24z-3$. The last edge returns to the first polynomial at $2z$. [Gaudin's certificate](https://zenodo.org/records/24161949) also uses integer identities in a power of two with a different entry point.
* **Base six.** I took the two seed formulas and the 98-digit center from [Hughes, pp. 1 and 2](https://hexagonmath.org/pdf/2612.02859v1). For each family and each starting parameter $0,1,2$, I computed 48 rows and checked the returns after 12, 24 and 36 additions. For each of the twelve phases beginning at time 24, [six.py](../experiments/six.py) inferred two positions at equal distances from the ends where inserting three digits in each position produced the row twelve steps later. The polynomial check then proved every transition with degree six and excluded every palindrome for all later returns. It also checked that phase zero is exactly the published family at parameter $r+6+3t$. This verifies the two avoidance claims independently of the preprint's proof. I did not check disjointness of the six orbits or the counting claim. These are different seeds from the small base-six seed 1079 in the finite scan.
* **Residue maps.** For even halving and odd tripling, the ternary words $10\,0^t$ give $3^{t+1}$, always odd. For each recurrent head in the [digit replacement family](residue_maps.md), the suffix description yields one repeated block per phase in the reversed reading order. The program checks each resulting formula against the actual residue coefficients, without consulting its dependency graph. The three nonterminal shortcut cycles serve as constant-word witnesses.

The negative controls deliberately change the entry value, truncate the binary cycle of phases, use a leading zero, insert a palindrome, change the parity along a supposed branch and hit 1. A polynomial with a root only at $2^{100}$ tests the integer-root check beyond the first few repetitions.

## Two limitations with proofs

**Odd shortcut multipliers.** For positive odd $a,b$, any orbit of $T_{a,b}$ described from some point onward by these templates in any integer radix is eventually periodic as an integer sequence. In particular this method cannot prove noncyclic escape for a shortcut map, even if the fixed-residue requirement is dropped.

To see this, the value in each phase satisfies an integer linear recurrence as above. Modulo two a finite window therefore evolves deterministically on finitely many states and becomes periodic. Interleaving the phases gives an eventually periodic parity sequence. If its period is $p$, two sufficiently late states $p$ steps apart have identical parity words of every length $k$. They are congruent modulo $2^k$ for every $k$ by [parity admissibility](../collatz/notes.md), so the integers are equal. This is the direction from periodic parity to a cycle familiar from the [classical conjugacy](https://websites.umich.edu/lagarias/doc/bernstein.pdf). The argument also applies to any finite interleaving of integer sequences satisfying monic integral recurrences.

**Decimal 196.** Let $L_i$ be the canonical width at time $i$. Within phase $j$ the width has the form $c_j+h_jt$. An addition changes the width by zero or one. Since the differences between successive phases are bounded for all $t$, the $h_j$ must all be equal, including across the return. Thus $L_{i+p}-L_i$ must be constant from entry onward.

I tested this necessary condition for $1\le p\le1024$ using the first 3,072 additions. For each $p$, I compared the difference at $i=1024$ with subsequent differences. In every case it changed by $i=1050$ at the latest. The two unequal values refute every entry at or before 1,024 for that $p$. In fact all required widths occur by time $1050+1024=2074$. The [script](../run.py) extends through step 3,072 to give the largest candidate two full periods after the latest allowed entry. There was no hit, and the final width was 1,298. This excludes all templates in the specified rectangle regardless of the number of blocks. A later entry, a longer period or a different description remains possible.

There is a separate restriction independent of entry time. A phase's digit sum is affine in $t$. Modulo 9 the value of the integer is its digit sum, and each addition doubles that residue. The second difference along a phase must therefore vanish, giving $9\mid 196\cdot 2^i (2^p-1)^2$. This requires even $p$. It excludes every odd period for this seed at every entry time. It gives no exclusion for even periods.

## What the linear dual tells us

For a finite graph retain every nonterminal edge and the edges to an absorbing target, with the target's rank fixed at zero. Let $B$ have rows $e_x-e_y$ for edges $x\to y$, with the target coordinate deleted. A vector $f\ge0$ with $Bf\ge\mathbf1$ exists exactly when the nonterminal graph is acyclic. Longest remaining path lengths work in an acyclic graph, and summing the inequalities on any cycle gives a contradiction. Equivalently a nonzero nonnegative circulation on nonterminal edges certifies failure, since its support contains a cycle. A transition outside a finite cutoff must remain unresolved.

If the proposed ranks are restricted to $f=\Phi w$, cancellation after multiplication by $\Phi$ can arise without a circulation. For the terminating path $3\to2\to1$, where 1 is the target, mapping 3 and 2 to the same feature vector already creates a zero row in $B\Phi$. The cancellation excludes that feature choice. For digit replacement the persistent bad digit gave the additional implication from infeasibility to an actual orbit. For the decimal carry summary the collision between 194 and 196 rules out an avoidance certificate using those features, with no implication that their futures agree.
