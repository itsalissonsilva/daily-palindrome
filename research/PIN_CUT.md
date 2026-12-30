# Cutting the 48-pair wave at its first seam

I use the [physical half-line](GLOBAL_CARRY_REACHABILITY.md) for the five-position center. A pin at column \(m\) means the raw wave and its carry data agree at every column from \(m\) onward throughout the 48 pairs. The physical edge must keep its 17 and the entire half-line must return after 48 pairs. The statement also works for a multiple of 48 with the same periodic tail. A strip with free inputs on the left does not meet the physical hypothesis.

**Cut lemma.** Rotate the starting time by a multiple of eight pairs so the wave residue at \(m\) is 0 or 1. This is possible since eight pairs shift the wave by two sites and the history is cyclic. If the residue is \(c\in\{0,1\}\), a prefix of length
\[
 n=m-c
\]
already gives the phase-zero return \(T^{24}(A)=A I_0^2\), where \(A\) consists of columns \(0,\ldots,n-1\). I assume \(m\ge 3\). The same proof gives \(T^{24b}(A)=A I_0^{2b}\) for a \(48b\)-pair history.

## Local proof

Write \(u\) for growth codes, \(q\) for joins and \(F,H\) for forward and reverse outgoing stay carries. For the join at the pin we know the next sum \(y\), the bit \(F_m\), the reverse input \(R=H_{m+1}\) and the pin code \(u_m\). Put \(\ell=F_{m-1}\). The equations are
\[
 y=[q_m+\ell]_{10}+[q_m+R]_{10},\quad
 F_m=\lfloor(q_m+\ell)/10\rfloor,\quad
 u_{m-1}=q_m-\tau(u_m).
\]
Here \(\tau\) exchanges \(-1\) and 10. Keeping \(0\le q_m\le18\) and \(-1\le u_{m-1}\le10\) gives these unique solutions. Pair times count from the rotated start.

| Pin residue at start | Pair time | \(q_m\) | \(\ell\) | \(u_{m-1}\) |
| :- | -: | -: | -: | -: |
| 0 | 0 | 17 | 1 | 7 |
| 1 | 0 | 1 | 1 | −1 |
| 1 | 1 | 9 | 1 | 6 |
| 1 | 2 | 10 | 0 | 0 |

**Residue 0.** The seam 9 is pinned at \(m\) with forward growth bit 0. Its predecessor must therefore have forward bit 0, so code 7 forces raw 7. The join at the seam is exactly the exposed join 17 required by the [prefix map](mixed_seam.py).

**Residue 1.** Initially the code \(-1\) at \(m-1\) forces a raw 9 with forward bit 0 and reverse bit 1. This is the missing seam. Let \(p\) be the raw sum at \(m-2\). It has forward bit 0, so it is low or 9. For \(p=9\) the seam join at \(m-1\) would be 9. It has forward outgoing bit 1 and reverse input 0 since \(q_m=1\), giving output 9. But the next code at \(m-1\) is 6, requiring output 6 or 15. Thus \(p\) is low. Its exposed join \(10+p\) gives output 6 or 15 precisely for \(p=3\) with incoming forward bit 0 or \(p=7\) with incoming bit 1.

At the second growth the end code 6 creates the required join 9 at \(m\). The table gives the required forward stay bit 1 at \(m-1\), and the reverse input there is 0 since the seam transmits the low bit from the right. These are the closing guards of frame zero. The next frame starts with its seam at \(m\). The last line of the table forces the preceding raw sum to be 0 because the forward bit entering the pinned 9 is 0. Its exposed join is 10.

**Continuation.** In both cases the moving seam at frame \(j\) is at \(n+j\). Once this exceeds \(m\), the preceding column and the seam are both in the exact wave. At every frame the first growth uses the exposed join and the first stay receives the specified reverse bit from the pinned center. The intermediate row receives the correct reverse growth bit from its first center sum. The end code and the two closing stay bits are the wave values, including in the initial cuts just proved. The physical 17 supplies the other end. Consequently the finite prefix update agrees with the half-line through the next prefix. After 24 frames periodicity returns the original exterior. The extra 24 entries start at the original seam, which in residue 1 was recovered above, so they are exactly two tiles. The [insertion identity](EXCEPTIONAL_DYNAMICS.md) now supplies all subsequent returns.

## Consequence for the current run

The [agent's reported exclusions](agent_results/mixed-seam-prefix/2026-12-17_0651_agent/PROGRESS.md) for phase zero through \(n=18\) imply \(m\ge19\) at even pins and \(m\ge20\) at odd pins. In particular a pin at 18 would give a return at 18 or 17, and an odd pin at 19 would give a return at 18. These are implications of the coverage and filter claims, without an independent replay of the full search. The [local checker](pin_cut.py) verifies the four inversions, the exposed alternatives and the moving wave data in all 24 frames. Run `python -B -m research.pin_cut` from the repository root.

For a given length \(n\), the even test at \(m=n\) and odd test at \(m=n+1\) both produce returns of length \(n\). Every even pin at \(n\) automatically supplies the adjacent odd pin at \(n+1\), by retaining one more exact column on the left. Thus the odd test alone covers both. A return can have its exact wave farther to the right, so failure at those pins does not exclude every return at length \(n\). Conversely, the first open normalized lengths give concrete constructions to test. At \(n=19\) retain the unrestricted physical exterior, require the agent's four possible final triples, and match all pair histories to the odd pin at \(m=20\). A solution can be replayed directly, with no need for an additional recurrence argument.
