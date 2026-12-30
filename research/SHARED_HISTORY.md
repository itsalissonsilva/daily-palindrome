# Shared growth histories and exact centers

15 December 2026 · [Daily plan](LYCHREL_PLAN.md) · [Previous results](LYC_055_057.md) · [Lean](../formal/Continuum/SharedHistory.lean) · [Shared schedule replay](shared_history.py) · [Exact inverse search](odd_history.py)

**The 196 problem is open.** The exact center calculation gives a sharp depth of 14 for one branch of the odd flat target, at arbitrary width. This doubles the previously exhibited depth seven for the odd target. The bound depends on the branch. Other histories may reach the very same row.

For a positive integer n of width W, write R(n) for its W mirror sums, in order from the outside, including both copies of each pair. T adds the decimal reversal. An F row has every sum ≤9. Depth counts additions to this row. Write Q_W for (1,2,…,2,1). Write G for an addition increasing width by one and S for an unchanged width. Read schedules **newest first**.

## A single schedule for every length

[Lean](../formal/Continuum/SharedHistory.lean) proves the following statements in `shared` and `decimal_shared_history_196`. Every actual history of length d admits a single binary schedule of length d. Its number of G symbols is the total width gain. For every r from 0 to d let g(r) count G in the first r positions. A block at offset i of length l must survive the first r symbols whenever

    i + l + g(r) ≤ W.

At the outside start with the actual exterior carries and require a positive first sum at each layer. At other offsets allow arbitrary incoming low and outgoing high carry bits and, for a growth, a pending high digit in 0…9. At each inverse step pass one entire candidate block to the next layer. The genuine preimage always appears among the candidates by the column equations. Induction on d uses the same last width change for every block. The witnesses for different blocks may still disagree.

For a hypothetical first F from 196 the [depth cut](../formal/Continuum/FirstDepth.lean) supplies d=2W+348. The schedule has at least ⌈(2W+344)/4⌉ growths. This holds for arbitrarily large W. It imposes a necessary condition and supplies no upper bound on d.

## A sharp exclusion using the two most recent growths

Suppose a row starts with 1109 and contains 0339900 at zero-based offset i with i+9≤W. **It has depth at most two.** The result applies even outside F. Lean proves the exclusion and its all-time consequence for 196 in `decimal_two_growth_exclusion` and `decimal_two_growth_exclusion_196`.

| Test | 1109 at the outside | 0339900 inside |
|---|---|---|
| Previous last-growth test, allowed stays | 0, 1, 2, 3 | 0, 1, 2, 3 |
| New inverse test | Three steps require GGG or GGS | Two steps allow GS, SG or SS |
| Seed reaching first F in five steps | 26655944562 | 2622850937290582261 |
| Actual schedule and offset | GGGSS at 0 | GSGSS at 3 |

For three available additions the prefix forces GG as the newest two changes. The interior refuses GG even with unrestricted boundary carries. Independently, its 13 distinct local growth parents all fail the previous polynomial growth test. Any longer history would contain the forbidden last three additions.

**Sharpness at arbitrary separation.** Let j≥0 and use the following half words. A power of zero denotes repetition.

    P = (5,0,0,9) 0^(2+j) (1,10,4,0,0,0)
    U = (10,0,0,18) 0^(2+j) (3,0,9,0,0,0)
    V = (1,1,0,9,9) 0^j (0,3,3,9,9,0,0)

Append the reflection to P and U. Insert a center zero before the reflection of V. The three rows occur consecutively under T with schedule GS. At j=0 a seed is 100900152000000250000004. In the two additions the cuts at offsets 5 and 6 agree, with frames (0,0,10) and (0,0,0) respectively. Inserting copies of that zero pair preserves all column equations and both centers. P and U each have a sum ≥10, and V is free. The replay also chooses digit splits meeting the phase modulo 99.

## What the independent blocks miss

The Lean theorem `transparent` proves that an interior block consisting entirely of twos accepts **every binary schedule**, at any length. The same is true of every constant in the cycle

    2 → 4 → 8 → 16 → 14 → 10 → 2.

For input sum a set e=1 when a≥10 and zero otherwise. With both carry bits equal to e, the digit on each side is a−9e. A stay uses sentinel 10, and a growth holds this very digit pending. The frame reproduces itself and the emitted sum is 2(a−9e). Traverse the cycle backward for the requested number of layers. This argument applies only with free interior boundary states.

There is also a failure when **every** permitted block, including the exterior, is checked. By `truncate`, after a last growth the test never sees the final column. A shorter target agreeing on its whole proper prefix with a longer accepted row inherits its tests. The following exact counts use GGSSS and merge identical predecessor rows.

| Target | All block tests | Numbers of exact rows after 1, 2, 3, 4, 5 inverse steps |
|---|---|---|
| Q₈ | Pass | 4, 0, 0, 0, 0 |
| Q₉ | Pass | 8, 3, 2, 1, 1 |

The seed 1293910 reaches Q₉ in five steps. Lean's `decimal_joint_gap` proves Q₈ has a five-step schedule passing every block test and that **no** true five-step history reaches Q₈, using the [even-width theorem](../formal/Continuum/EvenFlat.lean). In fact every even Q of width at least four inherits a seven-step test from a sufficiently large odd Q of the [earlier repeating family](LYC_055_057.md). A shared schedule alone loses the center.

## Exact centers give a sharp branch bound of 14

**Computer-assisted result.** Fix an arbitrary odd width W≥3. If a path ends at Q_W and its last eleven additions read `GSSSGGSSGSG` newest first, then it has at most fourteen additions in total. This allows earlier visits to F. There are first visits of depth fourteen on this branch at unbounded widths. The calculation does not bound paths with another schedule.

### The inverse construction

The [exact search](odd_history.py) represents whole rows by the half word of distinct positions from the outside, plus a center marker. A marker of −1 means the two halves meet with no central column. Otherwise the marker is a doubled decimal digit. Odd Q has first letter 1, a loop on 2 and center 2.

To invert a layer, pair each state of the current machine with the frame (a,b,h) of low incoming bit, high outgoing bit and pending digit. At the outside use (0,0,10) for S or (0,1,1) for G. For each output letter q, try every input sum u and high incoming bit e. Divide u+a and u+e by ten, giving quotient and remainder pairs (f,l) and (b′,z). Keep b′=b. Require q=l+z for S or q=l+h for G. The new frame is (f,e,10) or (f,e,z). Require u>0 at the exterior.

| Input center | S | G |
|---|---|---|
| Even, no central column | Require a=b and an even meeting | Require a=b and output center 2h |
| Odd, central sum p | Divide p+a by ten, require quotient b and output center twice the remainder | Require the same quotient, emit the remainder plus h as one last pair and require an even meeting |

One-digit inputs require p>0. The empty row is forbidden. These equations are necessary by decimal addition. Conversely an accepting path supplies the two carries at each inward cut, accounts for every emitted column and joins both sides at the center. Reflecting the input sums and splitting each pair into digits realizes a positive integer. This proves exactness one layer at a time. Deleting states with no path to a legal center preserves the language. The quotient merges states agreeing on the center set and on successor classes for every label, keeping the exterior separate. Refining to stability preserves every finite path to a center by induction on its length.

### Two checks of the bound

The short calculation builds the first eleven inverse machines. Their state counts are

    5, 13, 39, 135, 22, 123, 432, 1613, 1322, 4867, 2370.

All paths in the last machine read at least six pairs before a legal center. Their six-letter prefixes are exactly the Cartesian product

    (14) × (8,17) × (1,10) × (2,11) × (7,16) × (7,16).

The row eleven steps back has width at least twelve. Four earlier additions therefore leave room for all six letters. Allow either S or G at each earlier step and relax the center. The numbers of distinct prefixes are **32 → 32 → 22 → 20 → 0**. The [Lean proof](../formal/Continuum/SharedHistory.lean) checks the four-step exclusion `decimal_six_history` for these 32 prefixes. Computing the set of prefixes via the first eleven inverse machines remains a Python calculation.

As a cross-check, continue with the exact center at each step. From the eleven-step machine the next G has empty inverse. The same holds after one and after two older S steps. The surviving S machines have 8622, 32271 and 120424 states. Every accepted initial row in the last one begins (1,16) or (1,17). Neither prefix has a parent, as checked in `decimal_odd_history_roots`. Indeed outer sum one forces a growth whose input outer sum is ten. The pending high digit after the first column is then at most one, so the next output sum is at most ten. The two checks share the single-column equations.

### A repeating family attaining the bound

Let C be the 77 entries at indices 1 through 77 of the row of the 156-digit integer `BASE` in [odd_history.py](odd_history.py). Let B be the first 58 entries of C followed by (4,11,12,9,5,0,0,0,0,1). Use the half word (1) B^r C, append its reversal and split each sum evenly with the larger digit on the high side. Write V=156+136r for the starting width.

For r≥0 the first F occurs at depth 14 with row Q_(V+5) and schedule `GSSSGGSSGSGSSS`. The outside sequence is

    1, 3, 7, 14, 5, 11, 2, 4, 9, 10, 1, 2, 5, 10, 1.

To check arbitrary r, use r=1. At offsets 1 and 69 the frames agree at every layer, chronologically as follows.

    (0,1,10) (0,1,10) (0,0,10) (1,0,4) (0,1,10) (1,0,1) (0,0,10)
    (0,1,10) (0,1,0)  (1,0,0)  (0,0,10) (0,1,10) (0,0,10) (1,1,1)

Copying or removing the segment between equal cuts at all layers preserves the column equations, both outer boundaries and all centers. The final inserted pairs are twos and each earlier row has a sum ≥10 outside the segment. This proves the first-visit assertion by repetition. The short replay checks r=0,1,2,12.

For r=12+99h with h≥0, set the initial time label to j=3V. The balanced split is 94+16r modulo 99, by computing r=0,1 and noting that inserting 68 digits on either side moves the old digits by even offsets. Thus the initial residue is 88, as required for j divisible by six. Divisibility by eleven persists and the residue modulo nine doubles. Since V≥1788 and each width w lies in [V,V+5], the age band 2w+348 ≤ j+i ≤ 4w−1412 holds throughout i=0…14. At r=12 the example starts at width 1788 and ends at width 1793. The time labels are hypothetical. The initial pair (1,16) rules out any earlier step, so this is **not a trajectory from 196**.

## Next proof target and reproduction

Use the exact machines to classify other schedules to odd Q, retaining the center until a short prefix obstruction is available. Branches beginning GGG are a priority. Find a finite set of such obstructions covering every surviving schedule or identify a repeatable sequence of older inverse layers. Repeating spatial columns at fixed depth does not supply such a sequence. Even a full bound for odd Q would leave general F rows.

Run from the project root.

```
python -B -m research.shared_history
python -B -m research.odd_history --compact
python -B -m research.odd_history --discover
python -B -m unittest discover -s tests -q
```

The compact and full searches both use exact centers. The full search also reconstructs a shortest accepted seed and is more memory intensive. The tests compare all schedules through three steps with direct forward arithmetic for every valid positive row through width five. Run `lake build` in `formal` to check the Lean results. The complete eleven-layer automaton calculation and the repeating family have no Lean certificate here.
