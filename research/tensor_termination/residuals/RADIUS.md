# How far can the finite radius test go?

[Controlled contraction](CONTRACTION.md) · [The cyclic simulation](ODOMETER.md) · [Saved saturation data](radius.json)

## 1. Even a single seed gives an undecidable existence problem

Fix the ordinary binary odometer $T$ with a protected delimiter and allow actions $1,T,T^{-1}$. Measure the length of $T^m$ by $|m|$ on all widths. Use the stored controls and tags of equation (1) in the controlled contraction chapter. In this representation the following problem is $\Sigma^0_1$-complete.

> Given a deterministic rule table and a literal seed, is there a finite bound on every pending action and individual tag along its computation?

Membership follows by enumerating proposed bounds and using the finite test for each one. For hardness I specialize the [trial program](../classification/DECIDABILITY_FRONTIER.md) to an arbitrary computation $Q$ ignoring its input. Its two counters at each simulated register-instruction boundary are $A,B$, where $A$ contains the product of prime powers encoding the registers and $B$ is the scratch counter. On a clean diverging execution the trial register grows without bound, so $A$ is unbounded on a subsequence of those boundaries.

Use the [ordinary one-bit mask](ODOMETER.md) with $i=A,j=B$. Insert a dummy increment of $j$ followed by its successful decrement at each simulated register-instruction boundary. Both terminate and restore the two values. The increment prepends a zero and then uses exactly $2^i$ consecutive guard rewrites applying $T^{-1}$. After the insertion the new guard has identity tag because it is the first of two emitted digits. Each scan step reads that guard with identity pending control, rewrites it to itself and changes its tag from $T^s$ to $T^{s-1}$. At the last subtraction the tag therefore has length $2^i$. Even measuring just before the final subtraction gives an unbounded sequence.

If $Q$ halts, this particular run is finite and has finite radius. If $Q$ diverges, the inserted scans force infinite radius. This is a many-one reduction in the required direction. It needs neither long rules nor noncommuting operations. Testing an individual radius remains decidable. The proof concerns a fixed representation of pending actions. It does not imply impossibility of another abstraction for a given program.

## 2. An executable finite saturation

[The program](verify.py) implements the bound test for the following subclass. Inputs are arbitrary literal binary payloads followed by a delimiter, every control is initial and the delimiter stops. The head rule is deterministic, sees the physical bit and uses a signed translation on the remaining payload. There is no further suffix guard in this implementation. The regular-guard construction in the theorem uses the additional summary tuple.

At a stored head $(p,x,d,y)$ the physical bit is $(x+d)\bmod2$ and the new exponent is
$$b=t+\lfloor(x+d)/2\rfloor+y.$$
If it exceeds the proposed absolute bound, reject the bound. Otherwise an empty replacement transfers $b$ to the controller. A nonempty replacement places it on the last digit. Start with all control entries of exponent zero. Record reachable heads, finite exits and calls, repeatedly exposing the next child when its prefix returns. The exit on an original digit becomes an entry on an arbitrary next original digit. The procedure stops because under a bound $R$ there are at most $2|P|(2R+1)^2$ distinct heads, with at most one finite exit per head.

Every recorded exposure is feasible. A head in this subclass sees no higher tests and any finite sequence of such returns can be replayed over any remaining payload. Thus adding an arbitrary original next digit after an original return is sound. Conversely induct on the number of steps to exposure and on the finite return derivation for every earlier sibling. Each head reached before overflow is eventually recorded. This proves exactness, including when an unsuccessful radius search encounters an overflow.

On success the same graph gives the nilpotency test. Acyclic rows have cost one plus the costs of the children in order. For a nonreturning head, the first nonreturning child gives an edge to another such head, so the finite graph has a circuit. The [saved rows](radius.json) include the positive three-control example and the alternating cancellation example. Empty exits and absent times in the latter are intentional.

## 3. Results and negative controls

I enumerated every one-control table with each physical bit independently choosing a replacement of length at most two and a translation in $\{-1,0,1\}$. There are $21^2=441$ tables. At radius four the exact counts are

| Outcome | Tables | Interpretation |
| --- | ---: | --- |
| Closed and terminating | 43 | All payloads terminate |
| Closed with a circuit | 298 | At least one payload admits an infinite run |
| Overflow | 100 | The proposed radius fails. No termination conclusion is drawn |

The replay also compares 5,461 direct first-passage times on the 43 terminating tables with their row products. In the expanding three-control example it compares 3,069 cases over payloads of lengths zero through nine. Saturation without any width cutoff finds 19 heads, closes at radius four and fails at three. The exact tests also cover cancellation at radius one, rejection of the unguarded positive pump at each radius zero through nine and the dummy scan costs through $i=12$.

The classification therefore has three distinct kinds of negative information. A rejected estimate can be improved by tracking signs. A proven infinite radius can occur in a universally terminating system. Undecidability concerns an algorithm required to decide all instances of the stated problem.
