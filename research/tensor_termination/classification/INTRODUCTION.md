# Termination, information transport and finite representations of arithmetic dynamics

Research manuscript · 28 December 2026

## Abstract

I study transformations of canonical integer words for which a finite controller replaces the first digit and may also act on the remaining digits. The behavior depends on what operations remain available after only part of an output has been consumed. When those operations have a finite description closed under residuals and composition, I can compute the possible returns of each letter and decide universal termination by nilpotency. A group of just two whole-word transformations can fail this condition. I give a binary example with one fixed involution and regular tests for which universal termination is $\Pi^0_2$-complete.

For deterministic replacement with an unchanged higher word and empty target, I obtain the exact exponential rate of the spatial Hankel rank of the graph of the $t$-th iterate. The rate is the larger of two quantities measuring how fast the machine consumes or retains digits and how much information the corresponding digit languages carry. Every universally terminating table of this type has positive rate, even though one fixed max-plus product gives the exact first-passage time at every input width.

I apply the same spatial test to shortcut maps and reverse-and-add. For positive odd $a,b$ the shortcut exponent is $\log\max(2,a)$ in every fixed radix with canonical low-end alignment, including killing at any fixed finite target. A different alignment of the same arithmetic outputs can change the exponent. For binary reverse-and-add I give an infinite regular family in folded digits and exclude every ordinary digit-order regular invariant through 22. Separate finite obstructions apply to the decimal seed 196. Neither its fate nor classical Collatz is decided here.

## 1. Why separate first passage from the endpoint?

Consider pure deletion in base $q$. On a canonical word the exact time to empty is its length. After $t$ steps, however, the output begins with the digits that followed the first $t$ input digits. A verifier comparing input and output as paired columns must distinguish $q^t$ possible blocks. One can see this without constructing the verifier. Hold the first $t$ input digits fixed, vary the next $t$ and append a fixed nonzero digit. Cutting the paired words after $t$ columns gives an identity matrix, since every crossed continuation supplies the wrong answer.

I use this example to distinguish three questions throughout the investigation. What must be kept when a local computation returns to its caller? How many contexts does a verifier of a specified iterate have to distinguish? What information is sufficient to prove termination or survival for arbitrarily many steps? The three answers can differ on one map.

## 2. Main results and assumptions

| Result | Hypotheses that affect the conclusion |
| --- | --- |
| Finite return calculation and sharp distinction from whole-action closure | Supplied finite tables of residuals and compositions, or an exact projected system. Regular terminal tests are allowed |
| Exact speed intervals and recurrent excursions | Unchanged older suffix. The duration of a completed return may be unbounded |
| Temporal exponent $h=\max(H_-,H_+)$ | Deterministic one-digit replacement, regular tests, ordinary stack, empty target, all entry controls |
| Identity or triangular minor bound $h\ge sv-\delta$ | Distinguishable transport at speed $v$ from a language of entropy $s$, collision loss $\delta$, existence of the rate |
| Universal termination $\Pi^0_2$-complete | Varying controller, fixed binary delay or fixed involution with regular inspection, or identity and reversal without it |
| Incompleteness of fixed scalar matrix ranks and regular invariants | Synchronized maps with the specified scalar order or safety language |
| Shortcut rank asymptotics | Positive odd parameters, canonical synchronized inputs and outputs. Finite targets may be killed |
| Reverse-and-add transport and separation | Explicit folding and boundary conventions. Carry-free and palindrome tests are distinguished |

The positive theorem gives a sufficient decision procedure. Its converse concerns storing exact pending transformations on unrestricted words. A quotient forgetting some physical digits can still decide a particular problem outside that representation. The two negative reductions establish hardness for whole classes of programs. They imply no hardness result for an individual shortcut map.

## 3. Verification

The [Python runner](check.py) uses the standard library, reads the saved data and writes no results. The [Lean source](Boundary.lean) proves the equivalence of a walk bound with bounded strictly decreasing integer heights, a cost bound along paths and the binary delay gate's idempotence. I checked it with Lean 4.35.0. It does not formalize the compiler, counter-machine reductions, asymptotic rank arguments or reverse-and-add constructions. Statements in the chapters below are mathematical arguments unless an explicit check is identified.

From the classification directory the two replay commands are

~~~text
python -B check.py
lean Boundary.lean
~~~

| Check | Scope |
| --- | --- |
| Variable-length action compiler | 2,187 ternary starts, 12,391 arithmetic transitions, 29,484 additional normalized products |
| Endpoint and algebra tests | 4,622 private rows and 4,008 evaluations of two-sided contexts |
| Ranks and path examples | 1,024 switched starts, five counter times, 2,500 comparison starts and 69 excursions |
| Sequential group of order two | 65,535 words including truncated cells and 18,724 counter instructions |
| Delay and reversal simulations | 8,191 delay inputs, 972 valid instructions plus malformed and internal cases |
| Shortcut ranks | 93 exact parameter rows, with additional tail and alignment checks |
| Reverse-and-add | Local tile joins, finite arithmetic checks, 946 and 741 pairwise state conflicts |

The [previous return solver and checker](../extensions/control/notes.md) are separate from this replay. The [first](../first_report.md) and [second](../second_report.md) investigations give the preceding terminology and arithmetic results. This draft reports explicit derivations and their relation to prior work without asserting priority.
