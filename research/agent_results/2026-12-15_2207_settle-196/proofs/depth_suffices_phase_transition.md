# Quantitative Phase-Transition Analysis of `Continuum.decimal_depth_suffices` and Structural Diagnostics of the 196 Orbit

## 1. Exact Reduction & Parameter Regime (`Continuum.FirstDepth` / `Continuum.DepthGate`)

The conditional Lean theorem `Continuum.decimal_depth_suffices` proves persistence of decimal 196 if one can exclude `First n (2W + 348)` for **every** positive integer $n$ satisfying:
- Terminal width $W = \operatorname{width}(T^D(n)) \ge 882$ at depth $D = 2W + 348$,
- Starting width $U = \operatorname{width}(n)$ satisfying $4U + 344 \le 2W$ (i.e., $U \le W/2 - 86$),
- Shared absolute-time mod-99 phase ($n \equiv 0 \pmod{11}$ and $n \equiv 196 \cdot 2^j \pmod 9$ for $j + i \ge 3$),
- Without requiring $n$ to be an actual iterate of 196.

This cut replaces 196's actual starting width $U = 3$ with arbitrary seeds of width up to $U \approx W/2 - 86$. Below we evaluate the quantitative feasibility of this uniform exclusion using both exact finite-automaton calculations and measured stationary dynamics of $T$.

---

## 2. Sharpness of Outer Growth Bounds ($\alpha \in [1/4, 1/2]$)

`Continuum.EnergyAge` derives $2W + 348 \le t \le 4W - 1412$ from the 1-column outer potentials (`fast`, `slow`), corresponding to asymptotic width growth rate $\alpha = g / D \in [1/4, 1/2]$.

Exact Karp mean-cycle analysis on the relaxed outer-$L$ transition graphs (`experiments/outer_growth_bounds.py`, `evidence/outer_growth_bounds.json`) proves that **neither bound tightens at $L = 2$**:
- $\alpha_{\max}(1) = \alpha_{\max}(2) = 1/2$: realized at $L=2$ by the period-2 cycle $[8, 11] \xrightarrow{S} [17, 3] \xrightarrow{G} [8, 11]$, and realized on actual positive integers (e.g., `"89" * 15`, achieving 25 consecutive alternating `GS` steps with $\alpha = 0.520$).
- $\alpha_{\min}(1) = \alpha_{\min}(2) = 1/4$: realized at $L=2$ by the period-4 cycle $[10, 4] \xrightarrow{G} [1, 5] \xrightarrow{S} [2, 11] \xrightarrow{S} [5, 2] \xrightarrow{S} [10, 4]$, and realized for 16 consecutive steps (`(GSSS)^4`) on actual positive integers ending at odd flat First-$F$ target $Q_{83}$ (`evidence/depth23_odd_q_witness.json`).

Hence `2W + 348 <= t <= 4W - 1412` cannot be improved by any purely local outer-column growth potential.

---

## 3. Exact Terminal-$F$ Entropy & Positive Carry Correlation

1. **Exact terminal-$F$ DFA entropy (`experiments/test_terminal_f_entropy.py`, `evidence/terminal_f_entropy.json`):**
   - After a final growth `G`, the alternating-quotient SFT $z_i + z_{i+1} \le 9$ ($z_i \in \{0, \dots, 9\}$) has **exact** spectral radius
     $$\lambda_{\text{term}}(G) = \frac{1}{2 \sin(\pi / 42)} \approx 6.690745,$$
     explaining the `67/10` certificate of `LYC-052`.
   - Exact DFA values for `SG` ($\lambda = 6.35896$) and `SGS` ($\lambda = 6.35873$), together with grouped-powerset upper bounds for multi-growth schedules (`GG`: `7.42`, `GGG`: `7.43`, `GSG`: `7.32`, `GSSG`: `7.36`, `SSSG`: `6.43`), show that terminal-$F$ entropy plateaus around $\sim 6.3\text{--}6.7$ per half-column for live schedules (with `GGSG` collapsing to $\lambda = 1.0$ and $0$ with exact centers, proved in Lean in `lean/GGSGExclusion.lean`).
2. **Stationary $F$-probability per pair column (`experiments/depth_suffices_feasibility.py`, `evidence/depth_suffices_feasibility.json`):**
   - Measuring $T$ on 40 random 300-digit trajectories for 600 steps after 60-step burn-in yields mean growth rate $\alpha_0 = 0.414625$ (matching 196's $0.4156$) and block variance $\sigma^2 = 0.057069$.
   - Adjacent interior pair sums in $T^k(n)$ are **positively correlated** (zero outgoing carries cluster), so the empirical probability of $k$ consecutive carry-free interior columns decays strictly **slower** than independent $0.55^k$:
     - $k = 1$: $0.55272$
     - $k = 2$: $0.57775$
     - $k = 4$: $0.58774$
     - $k = 8$: $0.59476$
     - $k = 12$: $0.60282$
     - Stationary 1-step Markov eigenvalue: **$p_{\text{eff}} = 0.606694$**, giving
       $$\frac{1}{W} \log_{10} P_F(W) = \frac{1}{2} \log_{10}(0.606694) \approx \mathbf{-0.108515}.$$
   - (Notice $6.6907 / 11 \approx 0.608$, consistent with $T^k(\mathcal{W})$ concentrating on $\sim 11^{W/2}$ folded rows of which $\sim 6.69^{W/2}$ lie in $F$.)

---

## 4. Supercritical Phase Transition of `decimal_depth_suffices`

For a seed of width $U = (1 - 2\alpha) W$ executing $D = 2W$ steps at average growth rate $\alpha \in [1/4, 1/2]$, there are $19^{U/2}$ distinct folded-row orbits (since `row(n)` uniquely determines `T(n)`). Under the tilted outer-sum Markov chain large-deviation rate function $I_{10}(\alpha)$:
$$\frac{1}{W} \log_{10}\bigl(\text{expected distinct folded-row hits in } F\bigr) = \frac{1 - 2\alpha}{2} \log_{10}(19) - 2 I_{10}(\alpha) + \frac{1}{2} \log_{10}(p_{\text{eff}}).$$

| Tilt $\theta$ | Growth rate $\alpha$ | $U / W = 1 - 2\alpha$ | Folded-row supply $/ W$ | Net expected $\log_{10} / W$ |
|---:|---:|---:|---:|---:|
| $-4.0$ | $0.2659$ | $0.4683$ | $+0.10078$ | $-0.00774$ |
| $-3.0$ | $0.2788$ | $0.4425$ | $+0.12277$ | $+0.01425$ |
| $-2.0$ | $0.3090$ | $0.3820$ | $+0.14789$ | $+0.03938$ |
| **$-1.5$** | **$0.3354$** | **$0.3291$** | **$+0.15399$** | **$+0.04548$ (PEAK)** |
| $-1.0$ | $0.3663$ | $0.2674$ | $+0.14801$ | $+0.03950$ |
| $0.0$ | $0.4147$ | $0.1706$ | $+0.10909$ | $+0.00058$ |
| $+0.5$ | $0.4300$ | $0.1401$ | $+0.08641$ | $-0.02211$ |

**Key quantitative conclusions (heuristic compass, not a proof):**
1. **Supercriticality of `decimal_depth_suffices`:** Even at zero large-deviation bias ($\alpha = 0.4147$, $U/W = 0.1706$), the net exponent is positive ($+0.00058 W$); optimizing over slow growth ($\alpha^* \approx 0.3354$, $U/W \approx 0.3291$) yields **$\sim 10^{+0.0455 W}$ expected distinct folded-row counterexamples** ($\sim 10^{+40}$ at $W = 882$, $\sim 10^{+38}$ after mod-99 phase!).
2. **Empirical calibration against known delayed palindromes:**
   - `89` ($U = 2$, $D = 23$, $W = 13$): $D/W = 1.769$, $\alpha = 0.478$.
   - `10911` ($U = 5$, $D = 54$, $W = 28$): $D/W = 1.929$, $\alpha = 0.426$.
   - `1186060307891929990` ($U = 19$, $D = 260$, $W = 119$): $D/W = 2.185$, $\alpha = 0.385$, $U/W = 0.160$ (matching the formula's $U=19$ prediction $W \approx 115, D \approx 265$ to within $2\%$!).
   - 292-step comparison seed (`LYC-053`, $D = 292$, $W = 132$): $D/W = 2.212$.
3. **Why cutting at $j = t - (2W+348)$ crosses the phase transition:** Keeping 196's actual initial width $U = 3$ (or any $U \le 0.15 W$) remains strictly **subcritical** ($10^{-0.013 W} \to 0$). Cutting at $j$ expands the seed space to $U \le W/2 - 86$, crossing into the supercritical regime. Unless an undiscovered non-random global conservation law kills all $\sim 10^{40}$ candidates, `decimal_depth_suffices` is likely **false as a uniform statement** over all seeds of width $U \le W/2 - 86$ — even though finding a concrete $W = 882$ counterexample by random forward search is cryptographically infeasible ($P_F \approx 10^{-96}$ per trial).

---

## 5. Route-C Diagnostic: 196 vs Generic Mod-99 Trajectories

Comparing 196 (`t = 200..2200`, `experiments/probe_196_anomalies.py`, `evidence/orbit_196_anomalies.json`; extended `t = 0..3000` in `evidence/orbit_196_and_q34.json`) against 5 random 100-digit trajectories matched for $0 \bmod 11$ and $\gcd(n, 3) = 1$:
- **Growth rate:** $\alpha(196) = 0.4155$ (generic mean $0.4125$); sliding-200 range $[0.345, 0.455]$.
- **Pair-sum distribution:** Total variation distance `0.00852` (max entry diff `0.00214`).
- **Interior 3-grams:** 196 visits **`6,851 / 6,859 = 99.88%`** of all possible triples in $\{0, \dots, 18\}^3$.
- **Digit sum & carry density (`t = 200..3000`):** $S(x_t)/W_t = 4.5055$ (range $[3.547, 5.473]$), $C(x_t)/W_t = 0.5001$ (min `0.2870`).
- **Modular & $p$-adic saturation:** 196 hits 100% of allowed classes mod $9$ (`6/9`), $11$ (`1/11`), $27$ (`18/27`), $37$ (`37/37`), $101$ (`101/101`), $121$ (`11/121`), $1001$ (`91/1001`); $v_2, v_5, v_{11}$ follow exact random geometric distributions ($v_{11}$: `90.1%, 8.8%, 1.0%, 0.1%`).
- **Schedule 4-grams:** Max frequency deviation from generic orbits is `0.00474`.

Thus no local digit, carry-density, 3-gram, modular, or $p$-adic invariant distinguishes 196 from the generic stationary measure of $T$.
