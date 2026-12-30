# The decision boundary for a transformed suffix

[Classification](CLASSIFICATION.md) · [Positive return theorem](RETURN_ALGEBRA_EXTENSION.md) · [Replay](frontier/check.py)

The [invertible variant](INVOLUTION.md) gives the halting and escape reductions with a finite group of sequential transformations. The cycle claims below use the two implementations in this chapter.

A single idempotent digit transducer suffices for undecidable termination when the control can test regular properties of the remaining word. The transducer itself is fixed. It delays data by two places on one marked input cylinder and acts as the identity elsewhere. The delay can be used to remove the oldest symbol of a queue. The same decision lower bounds hold for identity and reversal without regular suffix tests.

## The decision problems

Use finite control, low digits first, no high zeros, and the empty word for zero. In a live configuration $(p,dZ)$ one step chooses a new control and emits $uG(Z)$, trimming high zeros if necessary. In this chapter the rules are deterministic, with $|u|\le2$. The terminal set is regular. Empty input always stops. A failed guard stops, and every live configuration has a successor. A cycle is a nonterminal repetition of the **entire** configuration. Escape means tending to infinity in numerical value. Universal termination quantifies over all initial controls and all canonical words, including the internal controls of the simulation. The time may depend on the start.

**Theorem.** The following are the exact many-one completeness levels for either of two families.

1. Binary words, no suffix tests, and a choice between identity and reversal of $Z$.
2. Binary words, fixed regular tests, and one mandatory length-preserving Mealy transformation of $Z$. On raw words the generated monoid consists of the identity and one idempotent. The construction also works in radix three with a total action preserving canonical syntax on every canonical suffix.

| Question | Level |
| --- | --- |
| Does a supplied seed terminate? | $\Sigma^0_1$ |
| Does it have an infinite run? | $\Pi^0_1$ |
| Does it reach a nonterminal cycle? | $\Sigma^0_1$ |
| Does it escape? | $\Pi^0_1$ |
| Is there any nonterminal cycle? | $\Sigma^0_1$ |
| Does every start terminate? | $\Pi^0_2$ |
| Is there any infinite run? | $\Sigma^0_2$ |
| Is there any escaping run? | $\Sigma^0_2$ |

Here the rule table is part of the input. The upper bounds follow by finite simulation. A deterministic run that neither stops nor repeats visits every bounded numerical interval only finitely often, since each such interval admits finitely many controlled configurations. Consequently the complement of seeded escape is witnessed by a stop or a repetition. Adding an existential quantifier over starts gives the two existence bounds in the last rows. For universal termination use $\forall x\,\exists t$ with the decidable predicate that $x$ stops by $t$.

The two implementations below simulate the same counter program. A separate argument handles arbitrary internal starts. Converting just the intended initial configuration would not establish the bottom three rows.

## 1. A counter program with controlled behavior from every state

I use ordinary deterministic registers holding natural numbers, with increment and a conditional decrement that branches separately on zero and success. Program labels and jumps are finite control. [MIT's counter machine notes](https://ocw.mit.edu/courses/6-844-computability-theory-of-and-with-scheme-spring-2003/b3cd4c140068033aa77d3531c35ae049_counter_machines.pdf) describe the compilation model. One can implement two tape stacks in two registers by radix encoding with nonzero digit codes, multiplying by the radix and adding a digit to push, or dividing with remainder to pop. Scratch registers implement each operation by transfer loops. Empty stacks supply blanks. Thus an ordinary computation on unary input $X$ can be compiled effectively, including its input setup.

For a partial computation $P(X)$ construct a program with registers $X,T$ and work registers. At the trial label do the following.

1. Clear all work registers. Copy $X$ to the simulated input and $T$ to a fuel register, restoring both source registers.
2. Simulate $P$ from its entry. At each simulated instruction first check for a halt, then check for fuel. A halt stops the whole program. With no fuel increment $T$ and restart at the trial label. Otherwise consume one fuel unit and execute one simulated register instruction.

A copy drains its source into both destination and temporary registers, then restores the source by draining the temporary register. Clear, copy and restore loops decrease their respective source on every circuit, even from arbitrary internal controls. In the simulation every circuit consumes fuel. Consequently every start stops or reaches a fresh trial after finite time. Its $X,T$ at that point may be arbitrary. Thereafter $X$ is fixed and the trial bounds increase through all larger values until a halt.

If $P$ halts on every input, all starts therefore stop. If $P(x)$ diverges, the clean start $(X,T)=(x,0)$ escapes through infinitely many distinct trials. A repeated configuration would force all later trials to repeat as well. In fact every infinite run of this program escapes.

**Compilation to two counters.** At each register-program boundary require $A>0$ and $B=0$, stopping on failure. Interpret register $i$ as the exponent of its assigned prime $p_i$ in $A$. A factor prime to all assigned primes is harmless. The canonical encoding uses just the product of the assigned prime powers. A nondestructive zero test is a conditional decrement followed, on success, by an increment.

* Increment register $i$ by draining $A$ into $B$ at rate $p_i$ per unit, then transferring $B$ back to $A$.
* For conditional decrement drain $A$, keeping a residue modulo $p_i$ in control and adding one to $B$ per complete group. At residue zero transfer $B$ to $A$, obtaining the quotient and taking the success branch. At a nonzero residue reconstruct the original number by moving each unit of $B$ back as $p_i$ units of $A$ and adding the residue. Take the zero branch.

Each finite routine from an arbitrary internal label reaches a boundary or a stop. Its only loops drain a designated source, and the second transfer does not return to the first. Once a boundary passes its guard the simulation is exact. Hence the two-counter machine terminates everywhere if $P$ is total, and otherwise has an escaping run. This explicitly protects the reduction against initially inconsistent scratch space.

## 2. Two ends via identity and reversal

A boundary configuration has a guard 1 followed by $X$ or by its reversal, with the orientation in control. For counters $i,j$ use

$$
X=(11)^i\,1011\,(01)^j.
$$

The following operations inspect only the exposed digit. Pushing a bit $b$ means replacing exposed $d$ by $bd$. Popping means replacing it by the empty word. All use identity on the suffix except the one explicit reversal.

At entry verify the guard, pop it, require the next bit to be 1 and restore the guard. To switch active ends, rewrite $1Z$ as $1\,\mathrm{rev}(Z)$. Both ends of this $Z$ are 1. In the active orientation the token for the relevant counter is $1s$, with $s=1$ on the left and $s=0$ on the right.

* To increment, replace the guard by $1s$ and then push 1.
* To test and decrement, pop the guard and the next 1. If the exposed bit equals $s$, pop it, require a new leading 1 and push the guard. Otherwise restore the two popped ones and take the zero branch.

The middle word starts with 10 and ends with 11, so both zero tests have the required meaning. Correctly encoded inputs never fail a guard.

**Arbitrary starts.** After the entry check, decode even a malformed $X$ by taking its maximal initial run of 11 tokens and maximal final run of 01 tokens. They cannot overlap, since any overlap includes the zero starting the final run. Inserting a left 11 token cannot extend the right run through that token, and inserting a right 01 cannot extend the left run. Removing a matched token preserves the opposite count by the same disjointness. On every successful instruction the remaining middle word stays fixed. A missing exposed bit or failed validation can only stop the run. Thus every infinite execution at boundaries projects to a genuine infinite two-counter execution. Arbitrary internal states reach such a boundary or stop in a bounded number of steps, since the instruction routines have no internal loops. This includes starts immediately before reversal where a malformed suffix might first be trimmed.

## 3. One fixed idempotent Mealy transformation

Write $\operatorname{pref}_m$ for the first $m$ letters. Use the same action on the older suffix at **every** step,

$$
G(00Z)=01\,\operatorname{pref}_{|Z|}(11Z),\qquad G(w)=w\quad\text{otherwise}.
$$

It preserves raw length. A seven-state implementation uses initial, first-zero and copy states and four delay states holding two bits. Copy the first bit. If it was zero, output 1 on the next bit, entering delay state 11 precisely when that next input was zero. In delay mode emit the older buffered bit and append the current bit to the buffer. All other continuations copy. The changed prefix 01 switches off further applications, so $G^2=G$.

Nevertheless the section at 00 is $D(Z)=\operatorname{pref}_{|Z|}(11Z)$. Its $r$th power prepends $2r$ ones and truncates to the input width. These powers are distinct on sufficiently long words of zeros followed by a 1. Thus the monoid of available whole actions is finite while the closure under sections and composition in the [positive theorem](RETURN_ALGEBRA_EXTENSION.md) is infinite.

### Queue operations

Represent a queue by $11X$, where $X$ comprises blocks $b1$ with the newest bit on the left. In the following displays every arrow consumes exactly one head and applies $G$ to its remaining suffix.

Enqueue bit $b$ by $11X\to1b1X\to11b1X$. Neither suffix starts with 00. To remove the oldest bit from $X=Yb1$ use

$$
11X\to101X\to1001X\to01111Y\to1111Y\to111Y\to11Y.
$$

The first two prefix outputs are 10. The next four are empty. On the third step the remaining suffix starts with 00, and the delay discards exactly the last two symbols. All words in both routines are canonical. The oldest bit is read before deletion by a regular test. No second transformation is available to the controller.

Package pairs of queue bits as tokens $A,C,B,D$ with respective chronological codes $00,01,10,11$. A token with bits $ab$ occupies $b1a1$ in $X$. At an instruction boundary require oldest-first token order $A^iCB^jD$. A finite reader checks this by reading the reversed token order in the actual representation. These guards and all other whole-word tests are regular suffix tests after conditioning on the head digit.

Sweep from the oldest token through the delimiter $D$. Dequeue each token and enqueue its replacement. To increment the first or second counter insert one $A$ before $C$ or one $B$ before $D$, respectively. To conditionally decrement skip the first token of the chosen kind if present, recording success in control. All other tokens are copied. Upon copying $D$ go to the next instruction. Old tokens precede every newly emitted token. This proves the exact update and both outcomes of each conditional branch.

**Arbitrary starts.** At each token boundary in a sweep require a valid packing containing a $D$ and read the oldest token. Every token other than $D$ strictly decreases the number of old tokens before the first $D$, even for a malformed order or several delimiters. A $D$ ends the sweep. All routines between token boundaries have bounded length. Hence arbitrary initial control, flags and data either stop or reach a full instruction boundary, where the form $A^*CB^*D$ is checked anew. At that point there are legitimate counter values. All tests are independent of the simulated program. Additional regular guards can reject noncanonical intermediate outputs by taking the finite-state preimage of the canonical language.

**Canonicality.** On unrestricted binary inputs $G$ can expose a high zero. Canonical trimming is allowed in the stated binary model and is never needed in a valid queue operation. For a total Mealy transformation preserving every canonical suffix use ternary digits and recode logical 0 as 2, keeping 1 unchanged. Change the trigger to 22, its output to 21 and feed the delay the input with any literal 0 mapped to 1. Leave all nontriggered inputs unchanged. Triggered outputs use only digits 1 and 2 and start with 21. The resulting action is idempotent and globally preserves canonicality. Reject literal zeros at instruction and token boundaries. The same simulation and all-start argument apply.

## 4. Completing the reductions

At legal instruction boundaries both implementations lift each counter instruction exactly. At every such boundary the word determines both counts and the program label. From any internal start an infinite run must visit infinitely many valid or successfully decoded boundaries. Thus if the register program is total on all configurations, every word execution terminates. Conversely a divergent input gives a clean simulated run with infinitely many distinct trials, which cannot repeat any configuration because the dynamics is deterministic. It therefore escapes, including along all intermediate steps.

* For the seeded claims, hardwire an arbitrary computation $Q$ into $P$ ignoring $X$. Its clean initial trial halts exactly if $Q$ halts, otherwise it escapes. This gives the seeded halting, nontermination and escape lower bounds.
* For the global claims, take the arbitrary program $P$ with input $X$. Totality is $\Pi^0_2$-complete. Indeed any property $\forall x\,\exists t\,R(e,x,t)$ with decidable $R$ reduces to totality by searching for $t$ on input $x$. The construction gives universal termination exactly on total programs. On nontotal programs there is both an infinite execution and an escaping one. This gives both existential lower bounds.
* For cycles, use the hardwired $Q$ again. Replace a successful simulated halt by a routine clearing all registers, including $T,X$, and reentering the clean trial. This reset is in the register program before prime encoding. If $Q$ halts, the clean run has a cycle since it returns to the same trial, with only finitely many possible orientations. If $Q$ diverges, a fresh trial never resets and the bounds increase. An arbitrary internal start can spuriously reset once, but afterwards reaches a fresh trial or stops. Thus no infinite execution can repeat a configuration. This proves hardness both from the specified seed and for existence of any cycle.

For the reversal implementation all failed checks can instead enter a cleanup mode popping to the empty word. The queue version also allows this with the mandatory action, since empty prefix output shortens the raw word by one. Cleanup has no infinite execution. The singleton numerical target zero then suffices, independently of control.

## 5. Scope and prior work

The [one-stack decision procedure](RETURN_ALGEBRA_EXTENSION.md) already handles regular inspection. Fixed bounded access below the head can also be compiled by popping a bounded buffer into control and writing back the changed prefix. An arbitrary internal buffer state either stops or finishes in bounded time. A single counter with finite control, increment, conditional decrement and zero test is a unary stack with a bottom marker. The two-counter construction locates a strict change in decidability under those operations. A second stack need only offer that unary access.

The radix and replacement bounds here have simple limits. Binary is the smallest ordinary radix. With length-preserving actions and $|u|\le1$, every run from a fixed seed stays in a finite graph, deciding seeded termination and making escape impossible. This reasoning alone does not decide termination over **all** widths. I have no lower bound on the necessary number of control states or Mealy states. I have not eliminated regular inspection from the idempotent example. No theorem here decides an individual Collatz or reverse-and-add orbit.

[Uezato and Minamide](https://sv.c.titech.ac.jp/minamide/papers/uezato-ATVA2013.pdf) use transductions on pushdown storage and closure under quotients and composition. [Dudenhefner, Theorems 6, 28 and 45](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf) records undecidability of two-counter halting, total boundedness and total mortality. His terminology distinguishes total mortality from a single common time bound. The latter is a different problem. [Marks, §16](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf) gives the background on the arithmetical hierarchy. The counter and queue simulations use standard methods. The explicit binary trigger, implementation restrictions and all-start reductions above are direct derivations, with no claim of priority.

Because the positive instances of all-start termination here are not recursively enumerable, no sound and complete system of finite, effectively checked proofs of that property exists for either entire family. This rules out an effective universal finite-return test there. It does not rule out restricted decidable certificate languages or a finite certificate for a particular machine.

## Replay

Run `python -B frontier/check.py` from the classification directory. This reads [results.json](frontier/results.json) without changing it. The script independently compares both implementations with integer counter updates for both operations and both counters at values 0 through 8, giving 648 reversal and 324 queue cases. It checks 8,191 inputs to the Mealy map, 16,376 starts at reversal instruction boundaries and 2,728 internal sweep cases including malformed token orders. These are finite checks of the local constructions. The completeness and arbitrary-start arguments are proofs above.
