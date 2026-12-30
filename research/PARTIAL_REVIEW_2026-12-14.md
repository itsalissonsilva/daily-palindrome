# Independent check of the 196 research drafts · 14 December 2026

I checked the [Antigravity run](agent_results/2026-12-14_2135_antigravity/) before its handoff. These are reproducible checks and a short mathematical deduction. The decimal 196 question remains open.

## A stronger consequence of the window example

Let T add a number to its decimal reversal. Write x(t) = T^t(196). Let z(0) be the comparison seed from [m6_k4_closure](agent_results/2026-12-14_2135_antigravity/evidence/line1_witnesses.json) and z(i) = T^i(z(0)). The [project observation](../formal/Continuum/Window.lean) retains digit count, four digits at each end and residue modulo 99.

**The observations agree for every offset 0 through 10 inclusive.** Only z(10) is palindromic at the final offset. This gives ten matching observations before the hit, plus a match at the hit itself.

For any history length m from 1 through 10, take the m observations ending at x(165). They agree with those ending at z(9), starting at x(166 − m) and z(10 − m) respectively. A rule accepting that history for 196 must accept the identical history for z. Yet the next value z(10) is a palindrome. Thus no rule on these observations alone can cover the 196 orbit at that point and guarantee a nonpalindromic next step for every input it accepts. **This argument needs no closure assumption.** Longer histories, rules starting later and richer observations remain possible.

Reproduce from the repository root with standard Python. The low digits are read units first, as in Lean.

```python
import json
from pathlib import Path

run = Path("research/agent_results/2026-12-14_2135_antigravity")
w = json.loads((run / "evidence/line1_witnesses.json").read_text(encoding="utf-8-sig"))["m6_k4_closure"]

def step(n):
    return n + int(str(n)[::-1])

def obs(n):
    s = str(n)
    return len(s), s[:4], s[::-1][:4], n % 99

x, z = 196, w["z0"]
for _ in range(156):
    x = step(x)
assert x == w["x0"]
for i in range(11):
    assert obs(x) == obs(z)
    assert str(x) != str(x)[::-1]
    assert (str(z) == str(z)[::-1]) == (i == 10)
    x, z = step(x), step(z)
```

## Two other checks

- **Backward reachability.** I regenerated every predecessor using the project's `agents.dynamics.predecessors` for the [five rank tables](agent_results/2026-12-14_2135_antigravity/evidence/line2_rank_certificates.json). All 1,290 table entries passed. Every predecessor was present with lower rank. The roots are 1209, 1110, all ten five-digit extensions of 1212, 112995418 and 112995419. The draft uses additional reasoning to address 120. Applying these tables to every possible palindrome on the orbit still requires checking the projection, width changes and short cases. The three tested 1123 fragments at widths 4–6 also failed the extra-column check. Other 1123 paths remain possible.
- **Carries.** The [138 seed and time pairs](agent_results/2026-12-14_2135_antigravity/evidence/w2_lean_cover.json) cover all 361 ordered pairs of adjacent mirrored digit sums, allowing boundary positions. Every listed hit occurred in 1–16 steps. A nonempty test that accepts a number whenever some allowed pair occurs anywhere must accept a seed that hits. If the test persists under T, it cannot guarantee a nonpalindromic successor on all positive inputs. Position-sensitive tests remain possible.

## Lean status at review

I ran Lean 4.34.0 on snapshots of the four drafts. The window, rank and block files each exceeded the 165-second limit. Their formal status is unresolved. The [carry draft](agent_results/2026-12-14_2135_antigravity/lean/Line3CarryWitnesses.lean) at SHA-256 prefix `f7cd8a1e7a` reported 13 errors, including failed `omega` goals at lines 54, 94 and 102. The axiom report for `block_transition_law` included `sorryAx`. The reports for `special_predecessor_structure` and `strong_two_column_witness` listed only the usual axioms. Recheck the final files before integration.

For the next investigation, test a carry condition at a specified position and track how that position moves when the digit count increases. The comparison at offset zero already differs in total carries (40 against 12), but the separate step-29 example matches the first carry count. Check both when choosing what information to retain.
