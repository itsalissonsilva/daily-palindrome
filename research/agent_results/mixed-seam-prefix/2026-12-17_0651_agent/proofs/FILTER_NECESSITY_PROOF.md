# Exact Filter Necessity Proof for Primary `w5_I0` Meet-in-the-Middle (`LeftCore` & `RightDP`)

**Run path:** `.\research\agent_results\mixed-seam-prefix\2026-12-17_0651_agent`\
**Audit script:** `experiments/audit_filters_and_control.py`\
**Audit artifact:** `evidence/filter_necessity_and_control_audit.json`

## 1. Exact Scope
We prove that for the primary mixed-seam wave `w5_I0` (`C_0 = [11,14,12,14,11]`, period 8 frames, tile `I_t = [9] + C_t + [9] + comp(C_t)` of length 12, return clocks `F = 24b` for **all** `b >= 1` and **all** starting phases `t_0 in {0..7}`), the meet-in-the-middle join
\[
  \mathrm{LeftCore}[L_1] \;\bowtie\; \mathrm{RightDP}[L_2][t_0]
\]
with `L_1 = 11`, `L_2 = 10` is **100% lossless** for every prefix `A` of length `n >= max(L_1, L_2) = 11` that satisfies `T^{24b}(A) = A I_{t_0}^{2b}` for **any** `b >= 1` (and more generally for every prefix `A` whose orbit survives at least `L_2 + 3 = 13` frames and eventually enters any periodic orbit on its first `L_1` columns).

---

## 2. Necessity of `LeftCore[L_1]`
Let `A` be a physical prefix of length `n >= L_1` satisfying an exact return `T^{24b}(A) = A I_{t_0}^{2b}` (for any `t_0 in {0..7}` and any `b >= 1`).

1. **Exact left-edge preservation at every pair:** Every frame `cap(·, t)` consists of two physical `(G, S)` pairs (`X_r -> B_r -> X_{r+1}`) with fixed left incoming carries `f_{-1} = 0`, `F_{-1} = 0` and mandatory left edge `X_r[0] = B_r[0] = 17`.
2. **Relaxation of the right cut at column `L_1`:** Restrict each row `Y_k` (`k = 0..48b-1`) to its first `L_1` entries `w_k = Y_k[0..L_1-1]`. The transition `w_k -> w_{k+1}` depends on columns `>= L_1` **only** through the two right-to-left incoming carry bits `(b_{L_1}, H_{L_1}) in {0, 1}^2` (with `b_{L_1}` irrelevant unless `w_k[L_1-1] == 9`). Therefore `(w_k, w_{k+1})` is a directed edge in the relaxed transition graph `G_{L_1}` built by `buildLeftCore(L_1)`.
3. **Recurrence / SCC closure:** Because `Y_{48b}[0..n-1] = A = Y_0[0..n-1]` and `L_1 <= n`, the sequence `w_0 -> w_1 -> ... -> w_{48b} = w_0` is a directed cycle in `G_{L_1}`. Hence `w_0 = A[0..L_1-1]` has both infinite forward and infinite backward paths in `G_{L_1}` — i.e., `w_0` MUST survive iterative in-degree-0 and out-degree-0 pruning and lie in `LeftCore[L_1]`.
4. **No exterior-cycle assumption:** `LeftCore[11]` (`2,410,282` words, `sha256 = 2aca17995327ce5b...`) assumes **no** period-4 exterior cycle, **no** complement symmetry, and **no** bound on `b`. Its positive control passes all 12 periodic-exterior growth prefixes (`Exterior(0,1,2)`).

---

## 3. Necessity of `RightDP[L_2][t_0]` (Resolving the 1-Frame `b[-1] = 9` Exception!)
During our audit of `ALLOWED_X_MASK` against `research.mixed_seam.cap`, we uncovered a subtle 1-frame exception that had not previously been proved away:

- **1-Frame Exact Necessary Set (`full_1frame`):** Checking all `a[-1] in {0..18}` and all incoming carry combinations `(F_in, f2_in) in {0, 1}^2` against `cap(a, t)` yields:
  - `t = 0, 2`: `{3, 7}` (matches `port_law`)
  - `t = 1`: `{0, 4}` (`a[-1] = 4` passes 1 frame via `b[-1] = 9`!)
  - `t = 3`: `{0, 5}` (`a[-1] = 0` passes 1 frame via `b[-1] = 9`!)
  - `t = 4, 6`: `{11, 15}` (matches `port_law`)
  - `t = 5`: `{14, 18}` (`a[-1] = 14` passes 1 frame via `b[-1] = 9`!)
  - `t = 7`: `{13, 18}` (`a[-1] = 18` passes 1 frame via `b[-1] = 9`!)

- **Computer-Verified Multi-Frame Collapse Theorem (`audit_filters_and_control.py`):**
  Running exact backward `RightDP` from the **unrestricted** `full_1frame` base sets (with all 16 left-boundary carry combinations `(c_g1, c_s1, c_g2, c_s2) in {0,1}^4` allowed at every step — strictly relaxing the left boundary!) gives the exact set of initial `a[-1]` outside `port_law` that can survive `>= L` frames:
  - `L = 1`: `{t=1: [4], t=3: [0], t=5: [14], t=7: [18]}` (4 values)
  - `L = 2`: `{t=1: [4], t=5: [14]}` (2 values; `a[-1] = 0` at `t=3` and `18` at `t=7` die by frame 2!)
  - `L = 3`: `{t=1: [4], t=5: [14]}` (2 values)
  - **`L = 4`: EMPTY across ALL 8 phases (`{0:[], 1:[], 2:[], 3:[], 4:[], 5:[], 6:[], 7:[]}`)!**
  - **`L = 5`: EMPTY across ALL 8 phases!**

- **Corollary (100% Losslessness of `port_law`-Based `RightDP[L_2][t_0]`):**
  Every prefix `A` surviving `>= L_2 + 3` frames (in particular, every `T^{24b}` return for any `b >= 1` and any `L_2 <= 21`, including `L_2 = 10`!) has at least 4 remaining frames at every step `r = 0, 1, ..., L_2 - 1`. Therefore `T^r(A)[-1]` **must** belong to `port_law_x[(t_0 + r) mod 8]` for every `r = 0..L_2 - 1`. By induction on the right lightcone (width grows by `+1` per frame, so `T^r(A)[-1]` depends only on the last `r + 1` entries of `A` plus at most the 4 left-boundary carry bits per frame), the length-`L_2` suffix `A[n - L_2 .. n - 1]` **must** lie in `RightDP[L_2][t_0]`.

- **Clarification of `RightDP` Scope:** `port_law`-based `RightDP[10]` may omit prefixes that survive `10..12` frames and die within 3 frames after hitting `b[-1] = 9`, which slightly lowers the reported `max_frames` for non-returning prefixes only if they die via `b[-1] = 9` at the very end; it **never** omits any prefix surviving `>= 13` frames, and in particular **never** omits any `T^{24b}` exact-return or §6 carry-absorption witness (`F >= 24`).

---

## 4. Independent Controls & Small-`n` Zero-Filter Verification
1. **Python `mixed_seam.cap` replay of `n = 17` control:** `best = [17,6,11,2,12,10,15,13,5,7,5,7,1,8,6,4,7]` completed 12 full frames (`0..11`) and failed inside frame 12 (`'central sum'`, `last = 11`). `research.check_seam_witness --control` passed (`344` additions, `72` mismatches at frame 24, polarity fails at frame 86).
2. **Unrestricted zero-filter direct enumeration (`n = 2, 3, 4, 5`, ALL `19^{n-1}` words × ALL 8 phases):**
   - `n = 2` (`19 × 8`): `max_completed_frames = 1`, `surv_ge24 = 0` (`0.00s`)
   - `n = 3` (`361 × 8`): `max_completed_frames = 1`, `surv_ge24 = 0` (`0.06s`)
   - `n = 4` (`6,859 × 8`): `max_completed_frames = 2`, `surv_ge24 = 0` (`0.92s`)
   - `n = 5` (`130,321 × 8`): `max_completed_frames = 3`, `surv_ge24 = 0` (`32.74s`)
3. **Exact 64-bit integer safety:** All cached tables (`checkpoints/leftcore11.bin`, `checkpoints/rightdp10_p0..7.bin`) are stored as exact little-endian `uint64` (`BigUint64Array`), with maximum code `< 19^{11} = 1.16 × 10^{14} < 2^{53}` (exact in both `u64` and IEEE-754 `Float64`, zero 32-bit truncation).
