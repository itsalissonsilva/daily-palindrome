# A width boundary for controlled translations

[Report](REPORT.md) · [Read-only verifier](boundary/check.py) · [Finite graphs](boundary/results.json)

I kept the width constant and added a second independent translation to the binary odometer. Every concrete input then has a finite state space. The unresolved quantifier is the width of the input, and the construction below makes the set of widths admitting a cycle either empty or a whole final interval.

## 1. The theorem

Consider a deterministic finite controller. Each rule reads and restores the same guard digit, applies a synchronous action to the suffix and uses regular tests. Every valid suffix holds two interleaved binary fields of equal length $L\ge1$ followed by a high sentinel. Allowed actions are identity and signed unit translation on either field. Stop on a malformed word or a failed capacity check. There are no insertions, deletions, width changes or implicit trimming.

**Universal termination is $\Pi^0_1$-complete** for this family. Equivalently, existence of a cycle is $\Sigma^0_1$-complete. Both classifications hold also when starts are restricted to one fixed control and the single regular language consisting of two zero fields of arbitrary common width. For a specified literal input both questions are decidable. No orbit escapes at any fixed width.

In the reduction the following stronger properties hold simultaneously.

* Each literal run has bounded pending actions, even when it runs forever. The number of distinct pending actions reached through time $t$ over all starts is $\Theta(t^2)$ and there is no uniform radius.
* At each width either every run stops or there is exactly one cycle. A cycle exists precisely when the distinguished zero start at that width runs forever.
* From any internal control there are at most $128\cdot 2^L$ configuration visits before stopping or repeating. There is no computable cutoff on the first width admitting a cycle as a function of the finite controller description.

The comparison with one ordinary signed odometer concerns fixed-width guarded translation systems. It is not a claim that every residual monoid of linear growth admits a decision procedure. The [one-field counter simulation with width changes](../residuals/ODOMETER.md) uses a different operation on the stored word.

## 2. Two alternating tracks in one binary integer

Read the word from its low digit. Its physical form is

$$
0\,a_0 b_0\,a_1 b_1\cdots a_{L-1} b_{L-1}\,1.
$$

Let $A=\sum_i a_i2^i$, $B=\sum_i b_i2^i$ and $C=2^L$. Checking the syntax and whether either field consists entirely of zeros or entirely of ones uses fixed regular tests. Increment at $C-1$ stops. Conditional decrement at zero takes the zero branch by identity. All other calls change just the selected field by one. Model the action on a raw suffix by adding $u,v$ independently on its even and odd positions modulo the available precisions. The final sentinel is an extra bit of the first track. The guards prevent any carry or borrow from changing it.

Writing $g_{u,v}$ for the action and $x$ for the first suffix bit gives

$$
g_{u,v}|_x=g_{v,\lfloor(u+x)/2\rfloor}.
$$

The tracks exchange roles after reading one bit. Products add their vectors. Every signed unit section is a signed unit or identity, and different translations separate at sufficiently long widths. Hence the residual group is $\mathbb Z^2$ and the radius-$r$ ball has exactly $2r^2+2r+1$ elements. The weighted length $3|u|+4|v|$ contracts under a single section with factor $3/4$ and additive constant 2. The nucleus is precisely $\{-1,0,1\}^2$. Two bits halve both coordinates up to rounding. Each of the nine vectors persists at arbitrarily large even depths by choosing a one on a positive coordinate and a zero on a negative one.

In the [stored representation](../residuals/CONTRACTION.md), the guard is always re-emitted and its tag starts at identity. The control action stays identity. Thus the tag after $t$ steps equals $g_{A_t-A_0,B_t-B_0}$, with no hidden modular wrap. Its ordinary length is at most $2(C-1)$. The reset routine below decrements first $A$ and then $B$. Starting it at arbitrary values $i,j$ exposes $g_{-i,-j}$ in at most $i+j+1$ steps. Varying the initial width realizes every such pair with $i+j<t$, giving the quadratic lower bound. Each raw step costs at most one unit, proving the matching upper bound. The lower bound ranges over all starts, independently of the behavior on the clean zero starts.

## 3. Reduction with a clock in the same field

Use a deterministic two-counter program $P$ starting at zero. Its instructions increment and jump, conditionally decrement and branch on success or zero, or halt. I use the standard halting problem for this instruction model, see [Dudenhefner, Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=4) and the [register compilation](../classification/DECIDABILITY_FRONTIER.md). An arbitrary fixed input can be installed by a finite initialization program.

The distinguished entry is a reset that clears $A$, clears $B$, sets $A=1$ and enters the first program label. Check $A>0$ and $B=0$ at every label, stopping on failure. At a clean boundary after $t$ nonhalting source instructions with source counters $x,y$, the representation is

$$
A=2^x3^y5^t,\qquad B=0.
$$

The prime 5 records elapsed time. It forces growth even if the simulated program revisits a source configuration. **A source halt goes to reset.** A capacity failure stops the physical run.

For counter prime $p=2$ or $3$, implement the following using unit steps.

1. For an increment drain $A$ into $B$ at rate $5p$ per unit, then transfer $B$ to $A$ one for one. This gives $A'=5pA$.
2. For a conditional decrement drain $A$, remembering its residue $s$ modulo $p$ in finite control. Add one to $B$ per complete group. If $s=0$, transfer $B$ back at rate 5 and take the success branch. Otherwise transfer at rate $5p$, add $5s$ and take the zero branch. The two possible results are $5A/p$ and $5A$ respectively.

Here a rate means a fixed chain of unit increments after a single successful source decrement. Every check, branch and transfer is a raw instruction of the stated type. On a successful macro the maximum value reached in either field is exactly $A'$. For multiplication the scratch field reaches this value first. For division the scratch field holds at most $\lfloor A/p\rfloor$, and restoration is monotone.

At **any** checked label, including one reached from an arbitrary start, the next completed nonhalting instruction satisfies $A'\ge(5/3)A$. No infinite path at fixed width can pass through only such labels. Starting partway through any macro, its transfer loops drain a designated field and its other paths are finite chains. One therefore stops or reaches a checked label or reset. An arbitrary partial reset may create an unintended boundary, but the next full reset always gives the clean boundary. Every infinite run must complete infinitely many full resets. This is the part of the reduction that rules out stray cycles from internal controls.

If $P$ never halts, a clean trial cannot reset, so it eventually overflows at every finite width. There is no infinite run from any control. If $P$ halts after $T$ nonhalting instructions at $(x_T,y_T)$, set $K=2^{x_T}3^{y_T}5^T$. The clean trial completes exactly when $C>K$, by the peak calculation. The clean boundary then repeats. Every cycle contains that same boundary and determinism forces uniqueness. Thus the set of cycle widths is exactly

$$
\{L\ge1:2^L>K\} \quad\text{in the halting case, and empty otherwise.}
$$

Each fixed width has a finite graph, so enumerating widths semidecides cycle existence, while the reduction gives hardness. A computable bound on the first successful width would decide source halting by finitely many graph searches. This also excludes a computable bound depending only on the number of controls for these fixed guard tests and actions.

### Time bound within a single width

In the [explicit compiler](boundary/check.py) each completed nonhalting macro uses at most $7A'$ visits. For multiplication the count is $A+3A'+3$, and for division or a failed divisibility test it is $A+2\lfloor A/p\rfloor+A'+3$. In any chain of completed instructions the sum of the new values is below $C\sum_{j\ge0}(3/5)^j=5C/2$. Each chain therefore costs less than $18C$ visits.

An incomplete macro costs at most $38C$. Each of at most two transfer phases uses at most $16C$ visits, allowing an initial partial chain, at most $C-1$ source units with at most 15 increments per unit, and a final test. The guard and trailing additions cost at most 11 more visits. A reset including the source halt label takes at most $2C+2\le3C$ visits. Until the first stop or repeated clean boundary, allow two incomplete macros, two complete chains and three resets including a possible initial partial reset. Including final tests gives the stated $128C$ bound.

## 4. Two supplied generators suffice with paired digits

An alternative uses radix five. Encode a pair by $1+a_i+2b_i$, use guard 1 and append digits 0 then 4. Act on the paired field up to the first zero, then copy all remaining digits. The zero delimiter allows modular arithmetic within a macro, and every action preserves the zero versus nonzero distinction on every digit.

Supply only $a(x,y)=(x+1,y)$ and $c(x,y)=(y-1,x)$ on the paired fields, interpreted modulo their width. The latter swaps the tracks letterwise before subtracting one from the first. In chronological order the word $ca$ swaps the two fields. Thus $cac$ decrements the first field. Conjugating the first-field updates by $ca$ gives the second-field updates and $caca$ is identity. Check the original guards at macro entry and use a finite chain of fresh controls for each word. Even from an internal start each chain reaches a boundary or stops. The same hard decision problem follows.

Here the residual group is $\mathbb Z^2\rtimes C_2$, with the order-two element swapping coordinates. Sections retain the permutation and take the appropriate binary carries, or become identity at the delimiter. Every generator section has translation norm at most one, and both signed coordinate moves and the swap have bounded expressions. Hence ball growth remains quadratic. The direct binary construction is the commuting version.

## 5. Finite replay

From this directory run `python -B boundary/check.py`. The verifier compiles seven source programs and enumerates all 349,184 valid configurations, including every intermediate control, at field widths one through five. The [stored graphs' summaries](boundary/results.json) include cycle lengths, the maximum number of visits and the count of nonterminating starts. Both round trips have peak 25 and acquire a cycle at width five. A source program looping at the same counter values still gives no physical cycle because the clock grows. A separate check compares 108,204 permitted binary updates through width seven with ordinary integer arithmetic, and checks the two-generator words.

The source-machine simulation uses standard counter techniques. The width threshold and the uniform control of internal starts are proved above for this compiler. I make no priority claim. The construction does not address arbitrary actions of linear growth at fixed width.
