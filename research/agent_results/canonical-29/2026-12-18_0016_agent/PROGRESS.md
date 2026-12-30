# Canonical-29 Investigation Progress (COMPLETE)

Run directory: `research/agent_results/canonical-29/2026-12-18_0016_agent/`
Completed: 2026-12-18 04:30 America/Sao_Paulo

## Final Result
- **COMPLETE ALL-WIDTH NEGATIVE RESULT FOR THE 29 REMAINING CASES:**
  - **29 / 29 representatives (55 / 55 ordered histories) EXCLUDED AT ALL WIDTHS.**
  - **0 / 29 open cases remaining.**
  - **0 physical witnesses found** (every `contact24` check across all 29 representatives, both applicable block orders, all 4 exterior phases, and all depths `26 <= d <= D - 1` reached the empty set within `<= 9` pair times).
- Combined with the prior exclusions in `BACKWARD_WAVE.md`, `CLOCK_HISTORIES.md`, `CLOSED_CLOCK.md`, and `CANONICAL_CUTS.md` (including the shared physical lower bound `m >= 34` covering the 4 parent-0 controls), **no physical decimal seed admits an exact 48-pair (`b = 1`, 24-frame) connection to the five-position `w5_I0` wave at any width**.
- Decimal Lychrel existence and the orbit of 196 remain **open** (higher clocks `b >= 2`, non-periodic exteriors, and other centers/waves are unaffected).

## Complete Summary Table (All 29 Representatives / 55 Ordered Histories)
| Rep | Orders | Vanish Depth `D` | Peak Edges | Max `contact24` (`d=26..D-1`) | Certificate |
| :- | :-: | -: | -: | :-: | :- |
| `(0,2)` | 2 | 107 | 1,496,473 | `[6,7]` | `certificates/excl_0_2.json` |
| `(0,3)` | 2 | 107 | 11,635,050 | `[8,7]` | `certificates/excl_0_3.json` |
| `(0,5)` | 2 | 43 | 945,642 | `[6,5]` | `certificates/excl_0_5.json` |
| `(0,9)` | 2 | 24 | 293,930 | `n/a (D<26)` | `certificates/excl_0_9.json` |
| `(0,10)` | 2 | 42 | 354,140 | `[4,5]` | `certificates/excl_0_10.json` |
| `(0,11)` | 2 | 53 | 2,054,612 | `[5,6]` | `certificates/excl_0_11.json` |
| `(1,2)` | 2 | 72 | 10,439,461 | `[7,7]` | `certificates/excl_1_2.json` |
| `(1,3)` | 2 | 101 | 26,105,810 | `[8,8]` | `certificates/excl_1_3.json` |
| `(1,4)` | 2 | 53 | 1,603,754 | `[6,5]` | `certificates/excl_1_4.json` |
| `(1,5)` | 2 | 133 | 5,208,548 | `[8,9]` | `certificates/excl_1_5.json` |
| `(1,6)` | 2 | 54 | 530,738 | `[6,6]` | `certificates/excl_1_6.json` |
| `(1,7)` | 2 | 47 | 267,676 | `[5,5]` | `certificates/excl_1_7.json` |
| `(1,8)` | 2 | 50 | 2,636,590 | `[6,7]` | `certificates/excl_1_8.json` |
| `(1,9)` | 2 | 87 | 46,751,874 | `[7,8]` | `certificates/excl_1_9.json` |
| `(1,10)` | 2 | 54 | 1,730,701 | `[6,7]` | `certificates/excl_1_10.json` |
| `(1,11)` | 2 | 138 | 17,960,510 | `[8,8]` | `certificates/excl_1_11.json` |
| `(1,20)` | 2 | 56 | 1,379,499 | `[6,6]` | `certificates/excl_1_20.json` |
| `(2,3)` | 2 | 55 | 719,663 | `[6,6]` | `certificates/excl_2_3.json` |
| `(3,3)` | 1 | 94 | 18,129,170 | `[7,7]` | `certificates/excl_3_3.json` |
| `(3,8)` | 2 | 56 | 1,079,573 | `[6,6]` | `certificates/excl_3_8.json` |
| `(3,9)` | 2 | 122 | 5,039,469 | `[7,7]` | `certificates/excl_3_9.json` |
| `(3,10)` | 2 | 59 | 461,059 | `[5,6]` | `certificates/excl_3_10.json` |
| `(3,11)` | 2 | 68 | 1,977,977 | `[7,6]` | `certificates/excl_3_11.json` |
| `(5,9)` | 2 | 43 | 754,147 | `[4,6]` | `certificates/excl_5_9.json` |
| `(8,11)` | 2 | 31 | 309,832 | `[3,3]` | `certificates/excl_8_11.json` |
| `(9,9)` | 1 | 137 | 19,890,621 | `[8,8]` | `certificates/excl_9_9.json` |
| `(9,11)` | 2 | 60 | 2,975,493 | `[7,7]` | `certificates/excl_9_11.json` |
| `(10,11)` | 2 | 35 | 300,938 | `[4,4]` | `certificates/excl_10_11.json` |
| `(11,11)` | 1 | 78 | 6,278,322 | `[7,7]` | `certificates/excl_11_11.json` |

## Independent Verification Audits (All Passed)
1. Untouched `research/closed_clock.cjs` (uncompressed 248-letter alphabet) independently reproduced exact extinction depths on `(0,9)` (`D=24`), `(8,11)` (`D=31`), `(10,11)` (`D=35`), `(0,10)` (`D=42`), and `(1,7)` (`D=47`).
2. Compat 128-color mode in `exact_cut.exe` reproduced `research/canonical_cuts.json` bit-for-bit on `(5,11)` (all 35 depths & 9 contacts) and `(2,2)` (all 41 depths & 15 contacts).
3. True ring `(1,1)` positive control survived exact multi-batch cyclic support through `d = 18` (`1,033,604` edges, `minV = 2,984`, `closed_ring_walk = true` at every depth `d = 0..18`).
4. Synthetic `physical3` 48-cycle positive/negative contact check verified `contact24` and `contact48_phase`.
5. Baseline repository checks `node research/canonical_cuts.cjs verify` and `python -B -m research.check_seam_witness --control` both pass unchanged.
