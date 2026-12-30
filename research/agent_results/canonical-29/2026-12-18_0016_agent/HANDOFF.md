# Handoff: Complete All-Width Exclusion of the 29 Remaining Canonical-Cut Cases

Date: 2026-12-18 (America/Sao_Paulo)\
Run directory: `research/agent_results/canonical-29/2026-12-18_0016_agent/`\
Assignment: `research/CANONICAL_29_AGENT_BRIEF.md`

## 1. Strongest Verified Claim & Scope

**Complete negative result for the exact 48-pair `w5_I0` wave family (computer-assisted, independently cross-checked).**

All **29 remaining representatives** in `research/canonical_cuts.json` (covering all **55 ordered histories**, 3 diagonal and 26 off-diagonal) are **excluded at all widths**. Specifically, for every representative `(i, j)`:
1. Under exact 48-cycle edge support on the 128-class canonical demand graph, the 48-slice cyclic graph becomes **completely empty** at a finite depth `D <= 138` (deepest extinction: `(1,11)` at `D = 138`; largest peak graph: `(1,9)` at `46,751,874` edges, vanishing at `D = 87`). This rules out every odd pin `m >= D + 6` (and every even pin `m >= D + 5`) — and in fact rules out any free-exterior 48-periodic backward extension of length `D` from column `m - 4`.
2. Every earlier admissible odd pin `32 <= m <= D + 5` (contact depths `26 <= d <= D - 1`) fails the physical three-column four-cycle check (`contact24`) in **both** applicable block orders (`(i, j)` and `(j, i)` when `i != j`) and **all four** exterior phases simultaneously, extinguishing within at most **9 consecutive pair times** (out of 24).
3. Combined with the previously verified shared physical lower bound (`m <= 33` odd, `m <= 32` even, covering all blocks including the 4 parent-0 controls in `research/canonical_cuts.json#widths`, `research/closed_clock.json`, and `research/backward_wave.cjs`) and the earlier all-width exclusions in `CLOCK_HISTORIES.md`, `CLOSED_CLOCK.md`, and `CANONICAL_CUTS.md`, **no physical decimal seed admits an exact 48-pair (`b = 1`, 24-frame) connection to the five-position `w5_I0` wave at any width**.

### Scope Caveats
- **Decimal Lychrel existence and the orbit of 196 remain open.**
- This result settles **only** exact 48-pair (`b = 1`) returns to the `w5_I0` wave (`I_0 = (9,11,14,12,14,11,9,7,4,6,4,7)`). Higher multiples of the clock (`b >= 2`, e.g. 96-pair returns), non-periodic exteriors feeding `w5_I0`, and other centers/waves remain open.
- This is a finite computer-assisted proof (Rust + Node.js cross-checks) without a Lean formalization of the graph computations.

---

## 2. Algorithmic Breakthrough: Why Exact Cyclic Support Closed All 29 Cases

In `research/canonical_cuts.cjs`, `support(B)` hashed all starting vertices at the narrowest slice `s` into at most **128 colors** (`w = Math.min(4, ...)` = 128 bits) and ran only every 3 depths (`d % 3 === 0`). Once `N[s] >> 128`, color collisions caused non-closing 48-walks to masquerade as closed walks, creating exponential false-positive blow-up (for example, `(3,10)` grew past 1.99M edges by depth 46 in `canonical_cuts.json`, whereas under exact cyclic support it peaks at only `461,059` edges and vanishes at depth 59).

Our zero-dependency Rust engine (`src/exact_cut.rs`) implements:
1. **Exact batched 48-cycle support (`support_exact`) at every depth (`d >= 1`)**: partitions vertices at the narrowest slice `s = argmin_t |V[t]|` into disjoint 256-bit batches (`[u64; 4]`), deduplicates edges into unlabeled CSR per slice (since 48-cycle membership depends only on endpoints `(u, v)`), and runs forward/backward bit-parallel reachability across threads, taking the exact union of alive edges across all batches. An edge is retained **if and only if** it lies on a genuine closed 48-walk.
2. **Exact 48-partite neighborhood minimization (`paired_fuse`)** before and after `support_exact` (iterated up to 10 passes per step with exact sorted-slice comparison, zero hash-collision merges). Because the graph is 48-partite, every 48-cycle visits each slice once, so merging vertices with identical outgoing (or incoming) labelled neighborhoods preserves the exact set of 48-cycle label sequences `L_48`.
3. **Compact 64-bit packed edges** (`28b src | 28b dst | 7b label` = 8 bytes/edge) and memory-bounded parallel batching, enabling exact graphs up to `46.75M` edges to run comfortably within ~3.5 GB RAM.

---

## 3. Reconciliation Against the Original 29 Representatives and 55 Orders

- **Verified witnesses:** **0**
- **All-width exclusions:** **29 / 29 representatives (55 / 55 ordered histories)**
- **Finite-only exclusions:** **0**
- **Open cases:** **0**

| # | Rep | Parent choices | Ordered histories | Vanished depth `D` | Pins excluded by `D` (odd / even) | Earlier odd pins checked | Max `contact24` (`ord0, ord24`) | Peak edges | Certificate |
| -: | :- | :- | :- | -: | :- | :- | :-: | -: | :- |
| 1 | `(0,2)` | `(0,1)/(1,0)` | `(0,2),(2,0)` | 107 | `>=113 / >=112` | `0..33` shared; `32..112` fixed | `6, 7` | 1,496,473 | `certificates/excl_0_2.json` |
| 2 | `(0,3)` | `(0,1)/(1,0)` | `(0,3),(3,0)` | 107 | `>=113 / >=112` | `0..33` shared; `32..112` fixed | `8, 7` | 11,635,050 | `certificates/excl_0_3.json` |
| 3 | `(0,5)` | `(0,2)/(2,0)` | `(0,5),(5,0)` | 43 | `>=49 / >=48` | `0..33` shared; `32..48` fixed | `6, 5` | 945,642 | `certificates/excl_0_5.json` |
| 4 | `(0,9)` | `(0,4)/(4,0)` | `(0,9),(9,0)` | 24 | `>=30 / >=29` | `0..33` shared (`D<26`) | `n/a` | 293,930 | `certificates/excl_0_9.json` |
| 5 | `(0,10)` | `(0,4)/(4,0)` | `(0,10),(10,0)` | 42 | `>=48 / >=47` | `0..33` shared; `32..47` fixed | `4, 5` | 354,140 | `certificates/excl_0_10.json` |
| 6 | `(0,11)` | `(0,4)/(4,0)` | `(0,11),(11,0)` | 53 | `>=59 / >=58` | `0..33` shared; `32..58` fixed | `5, 6` | 2,054,612 | `certificates/excl_0_11.json` |
| 7 | `(1,2)` | `(0,1)/(1,0)` | `(1,2),(2,1)` | 72 | `>=78 / >=77` | `0..33` shared; `32..77` fixed | `7, 7` | 10,439,461 | `certificates/excl_1_2.json` |
| 8 | `(1,3)` | `(0,1)/(1,0)` | `(1,3),(3,1)` | 101 | `>=107 / >=106` | `0..33` shared; `32..106` fixed | `8, 8` | 26,105,810 | `certificates/excl_1_3.json` |
| 9 | `(1,4)` | `(0,2)/(2,0)` | `(1,4),(4,1)` | 53 | `>=59 / >=58` | `0..33` shared; `32..58` fixed | `6, 5` | 1,603,754 | `certificates/excl_1_4.json` |
| 10 | `(1,5)` | `(0,2)/(2,0)` | `(1,5),(5,1)` | 133 | `>=139 / >=138` | `0..33` shared; `32..138` fixed | `8, 9` | 5,208,548 | `certificates/excl_1_5.json` |
| 11 | `(1,6)` | `(0,4)/(4,0)` | `(1,6),(6,1)` | 54 | `>=60 / >=59` | `0..33` shared; `32..59` fixed | `6, 6` | 530,738 | `certificates/excl_1_6.json` |
| 12 | `(1,7)` | `(0,4)/(4,0)` | `(1,7),(7,1)` | 47 | `>=53 / >=52` | `0..33` shared; `32..52` fixed | `5, 5` | 267,676 | `certificates/excl_1_7.json` |
| 13 | `(1,8)` | `(0,4)/(4,0)` | `(1,8),(8,1)` | 50 | `>=56 / >=55` | `0..33` shared; `32..55` fixed | `6, 7` | 2,636,590 | `certificates/excl_1_8.json` |
| 14 | `(1,9)` | `(0,4)/(4,0)` | `(1,9),(9,1)` | 87 | `>=93 / >=92` | `0..33` shared; `32..92` fixed | `7, 8` | 46,751,874 | `certificates/excl_1_9.json` |
| 15 | `(1,10)` | `(0,4)/(4,0)` | `(1,10),(10,1)` | 54 | `>=60 / >=59` | `0..33` shared; `32..59` fixed | `6, 7` | 1,730,701 | `certificates/excl_1_10.json` |
| 16 | `(1,11)` | `(0,4)/(4,0)` | `(1,11),(11,1)` | 138 | `>=144 / >=143` | `0..33` shared; `32..143` fixed | `8, 8` | 17,960,510 | `certificates/excl_1_11.json` |
| 17 | `(1,20)` | `(0,6)/(6,0)` | `(1,20),(20,1)` | 56 | `>=62 / >=61` | `0..33` shared; `32..61` fixed | `6, 6` | 1,379,499 | `certificates/excl_1_20.json` |
| 18 | `(2,3)` | `(1,1)` | `(2,3),(3,2)` | 55 | `>=61 / >=60` | `0..33` shared; `32..60` fixed | `6, 6` | 719,663 | `certificates/excl_2_3.json` |
| 19 | `(3,3)` | `(1,1)` | `(3,3)` | 94 | `>=100 / >=99` | `0..33` shared; `32..99` fixed | `7` | 18,129,170 | `certificates/excl_3_3.json` |
| 20 | `(3,8)` | `(1,4)/(4,1)` | `(3,8),(8,3)` | 56 | `>=62 / >=61` | `0..33` shared; `32..61` fixed | `6, 6` | 1,079,573 | `certificates/excl_3_8.json` |
| 21 | `(3,9)` | `(1,4)/(4,1)` | `(3,9),(9,3)` | 122 | `>=128 / >=127` | `0..33` shared; `32..127` fixed | `7, 7` | 5,039,469 | `certificates/excl_3_9.json` |
| 22 | `(3,10)` | `(1,4)/(4,1)` | `(3,10),(10,3)` | 59 | `>=65 / >=64` | `0..33` shared; `32..64` fixed | `5, 6` | 461,059 | `certificates/excl_3_10.json` |
| 23 | `(3,11)` | `(1,4)/(4,1)` | `(3,11),(11,3)` | 68 | `>=74 / >=73` | `0..33` shared; `32..73` fixed | `7, 6` | 1,977,977 | `certificates/excl_3_11.json` |
| 24 | `(5,9)` | `(2,4)/(4,2)` | `(5,9),(9,5)` | 43 | `>=49 / >=48` | `0..33` shared; `32..48` fixed | `4, 6` | 754,147 | `certificates/excl_5_9.json` |
| 25 | `(8,11)` | `(4,4)` | `(8,11),(11,8)` | 31 | `>=37 / >=36` | `0..33` shared; `32..36` fixed | `3, 3` | 309,832 | `certificates/excl_8_11.json` |
| 26 | `(9,9)` | `(4,4)` | `(9,9)` | 137 | `>=143 / >=142` | `0..33` shared; `32..142` fixed | `8` | 19,890,621 | `certificates/excl_9_9.json` |
| 27 | `(9,11)` | `(4,4)` | `(9,11),(11,9)` | 60 | `>=66 / >=65` | `0..33` shared; `32..65` fixed | `7, 7` | 2,975,493 | `certificates/excl_9_11.json` |
| 28 | `(10,11)` | `(4,4)` | `(10,11),(11,10)` | 35 | `>=41 / >=40` | `0..33` shared; `32..40` fixed | `4, 4` | 300,938 | `certificates/excl_10_11.json` |
| 29 | `(11,11)` | `(4,4)` | `(11,11)` | 78 | `>=84 / >=83` | `0..33` shared; `32..83` fixed | `7` | 6,278,322 | `certificates/excl_11_11.json` |

---

## 4. Independent Verification & Regression Audits

Every optimization in `src/exact_cut.rs` was cross-validated against uncompressed instances, untouched repository implementations, and the true periodic ring:

1. **Uncompressed 248-letter independent replay (`audit_verify.cjs` via untouched `research/closed_clock.cjs`):**
   - `(0,9)`: `D = 24` (exact match, peak 472,132 in 248-letter JS vs 293,930 in 128-class Rust)
   - `(8,11)`: `D = 31` (exact match, 5 edge checks)
   - `(10,11)`: `D = 35` (exact match, 9 edge checks)
   - `(0,10)`: `D = 42` (exact match, 16 edge checks)
   - `(1,7)`: `D = 47` (exact match, 21 edge checks)
2. **Bit-for-bit compat replay against `research/canonical_cuts.json`:**
   - `(5,11)` regression test: exact match on all 35 edge counts and all 9 `contact24` pairs.
   - `(2,2)` regression test: exact match on all 41 edge counts and all 15 `contact24` pairs.
3. **Deep true-ring `(1,1)` survival test (`exact_cut.exe ... ring_audit`):**
   - Confirmed the exact `w5_I0` 12-periodic ring closed 48-walk survives `fast_step + paired_fuse + support_exact + paired_fuse` at every depth `d = 0..18`, reaching `1,033,604` edges and `minV = 2,984` (exercising 12 concurrent 256-bit batches across 4 threads).
4. **Slice-sharding equivalence (`exact_cut.exe ... verify`):**
   - Verified on both `(1,1)` (`d=3..5`) and `(5,11)` (sharded at `d=16`, matching `D = 35`).
5. **Synthetic `physical3` positive/negative contact control:**
   - Verified `contact24` returns `0` and `contact48_phase` extracts the exact 48-edge closed walk on a planted `shift = 2` cycle while returning empty for `shift = 0, 1, 3`.
6. **Baseline repository integrity:**
   - `node research/canonical_cuts.cjs verify` -> `unresolved 29 ordered 55`
   - `python -B -m research.check_seam_witness --control` -> `Control OK. 344 additions, 72 prefix mismatches at frame 24, polarity fails at frame 86.`
   - All existing repository scripts, result files, and other agent directories remain completely untouched.

---

## 5. Reproduction Guide (Fresh Process)

From the repository root `palindrome-continuum/`:

```powershell
# 1. Verify baseline repo inputs
node research/canonical_cuts.cjs verify
python -B -m research.check_seam_witness --control

# 2. Regenerate model_data.txt / model_data.json and check input hashes
node research/agent_results/canonical-29/2026-12-18_0016_agent/init_ledger.cjs

# 3. Compile exact_cut.rs (zero external crates; MSVC x64 toolchain)
cmd /c "call ""C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"" >nul && rustc -O -C target-cpu=native research/agent_results/canonical-29/2026-12-18_0016_agent/src/exact_cut.rs -o research/agent_results/canonical-29/2026-12-18_0016_agent/exact_cut.exe"

# 4. Run full verification + independent cross-checks
research/agent_results/canonical-29/2026-12-18_0016_agent/exact_cut.exe research/agent_results/canonical-29/2026-12-18_0016_agent/model_data.txt verify 4
node research/agent_results/canonical-29/2026-12-18_0016_agent/audit_verify.cjs
research/agent_results/canonical-29/2026-12-18_0016_agent/exact_cut.exe research/agent_results/canonical-29/2026-12-18_0016_agent/model_data.txt ring_audit research/agent_results/canonical-29/2026-12-18_0016_agent/ring12_control.txt 18 4

# 5. Replay any representative (i,j) from depth 0 (or resume from checkpoints/pair_<i>_<j>_d<d>.bin)
research/agent_results/canonical-29/2026-12-18_0016_agent/exact_cut.exe research/agent_results/canonical-29/2026-12-18_0016_agent/model_data.txt run 1 9 100 50000000 6 - -
```

### Key Artifacts in This Run Directory
- `src/exact_cut.rs` — zero-dependency Rust exact-cyclic-support solver
- `init_ledger.cjs`, `update_ledger.cjs`, `audit_verify.cjs`, `reconstruct_witness.cjs` — ledger, certificate generator, cross-verifier, and witness reconstructor
- `model_data.json`, `model_data.txt`, `ring12_control.txt` — exported canonical transition table & wave controls
- `coverage.jsonl` — complete coverage ledger for all 55 ordered histories (110 lines: 55 baseline + 55 all-width exclusions)
- `logs/batch_results.jsonl` — complete raw JSONL trace of all 4 passes (50 records covering all 29 representatives)
- `certificates/excl_<i>_<j>.json` (29 files) and `certificates/MANIFEST.json` — per-case certificates with SHA-256 input/code hashes and exact replay commands
- `checkpoints/` — intermediate binary graph checkpoints retained for rapid partial replays (e.g. `(1,3)` at `d=34,40,50`, `(1,9)` at `d=27,30,40`)
