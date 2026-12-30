# Odd Flat Targets $Q_{2m+1} = (1, 2, \dots, 2, 1)$: Complete Non-`GGGSSSSG*` All-Width Closure and Depth-19 / Depth-23 Periodic Ray `GGGSSSS(GSSS)^k`

## Summary of Results

We investigate the entire infinite binary growth-schedule tree (newest-first, `G` = width increase, `S` = unchanged width) ending at odd-width flat carry-free targets $Q_{2m+1} = (1, 2, \dots, 2, 1)$ ($W \ge 3$), addressing `LYC-058` and `LYC-059` directly:

1. **Unconditional All-Width Closure of Every Branch Outside `GGGSSSSG*`:**
   Every branch in the infinite binary schedule tree of odd $Q_{2m+1}$ outside the single subtree `GGGSSSSG*` (and in fact outside `GGGSSSSGSSSG*`) is unconditionally closed at **all widths** with maximum depth $\le 17$ — even **without** enforcing `First` (allowing earlier visits to $F$).
2. **Depth-19 and Depth-23 First-$F$ Witnesses on the Sole Open Ray `GGGSSSS(GSSS)^k`:**
   Shattering the previous depth-14 record of `LYC-057` (`GSSSGGSSGSGSSS`, $W = 161$), we exhibit independently verified First-$F$ integer witnesses reaching odd flat targets at:
   - **Depth 19** (`GGGSSSS(GSSS)^3`, `startW = 49 -> endW = 55`):
     $$n_{19} = \texttt{1371022590715603094629378628253903054170942101620}$$
   - **Depth 23** (`GGGSSSS(GSSS)^4`, `startW = 76 -> endW = 83`):
     $$n_{23} = \texttt{1355534636619053986405069636727207636335266017275269504046883409066363355520}$$
   Both witnesses satisfy `earlier_F_steps = []` (strictly non-$F$ at every step $0 \le t < d$), hit $Q_W$ at $t = d$, and hit the decimal palindrome $122\dots 221$ at $t = d + 1$.
3. **Resolution of `LYC-059` (Linked 4-Step Slow Returns):**
   The witnesses $n_{19}$ and $n_{23}$ execute **3 and 4 consecutive linked 4-step slow returns**
   $$p_0:\ 1 \xrightarrow{S} 2 \xrightarrow{S} 5 \xrightarrow{S} 10 \xrightarrow{G} 1$$
   immediately preceding `GGGSSSS` into odd $Q_W$, demonstrating that charging only two consecutive slow returns cannot exclude deep odd-$Q$ histories.

---

## Complete All-Width Coverage Ledger (Unrestricted Mode)

Every prefix-obstruction certificate uses `Continuum.SharedHistory.pull` soundness: if every accepted word in the exact-center machine has half-length $\ge h_{\min}$ (so full width $\ge 2 h_{\min}$), and the exact length-$L$ outer-prefix set $P_L$ ($L \le h_{\min}$) empties in $r$ relaxed inverse steps with $2 h_{\min} \ge L + r$, then **all widths** in that branch have total depth $\le d_{\text{node}} + r - 1$.

| Branch (newest-first) | Status | Certificate / Details | Max Depth (All Widths) |
|---|---|---|---:|
| `S` | `CLOSED_EMPTY` | Exact center (`outer = 1` forces `G`) | $\le 0$ |
| `GGSG` | `CLOSED_EMPTY` | Exact center (also proved for ALL of $F$ in Lean!) | $\le 3$ |
| `GSSG` | `CLOSED_EMPTY` | Exact center | $\le 3$ |
| `GSSSS` | `CLOSED_EMPTY` | `slow(1) = 3` (`decimal_late_growth`) | $\le 4$ |
| `GGSS` | `CLOSED_PREFIX` | $L=3, r=2$, `sizes=[1,1,0]`, $h_{\min} \ge 3$ | $\le 5$ |
| `GSGSSS` | `CLOSED_PREFIX` | $L=2, r=1$, `sizes=[2,0]`, $h_{\min} \ge 2$ (`GSG` empty under First-$F$) | $\le 6$ |
| `GGGSSSSS` | `CLOSED_EMPTY` | Exact center | $\le 7$ |
| `GGGSSSSGG` | `CLOSED_EMPTY` | Exact center | $\le 8$ |
| `GSSSGSSSG`, `GSSSGSSSS` | `CLOSED_EMPTY` | Exact center | $\le 8$ |
| `GSSSGGSSS` | `CLOSED_PREFIX` | $L=4, r=1$, `sizes=[4,0]` | $\le 9$ |
| `GGGSSSSGSG` | `CLOSED_EMPTY` | Exact center (and $L=6 \to 0$) | $\le 9$ |
| `GSSSGGGSSS` | `CLOSED_PREFIX` | $L=4, r=2$, `sizes=[6,4,0]` | $\le 11$ |
| `GGGSSGS` | `CLOSED_PREFIX` | $L=5, r=5$, `sizes=[28,59,55,3,2,0]` | $\le 11$ |
| `GGGSSSG` | `CLOSED_PREFIX` | $L=6, r=6$, `sizes=[24,23,26,29,2,2,0]`, $h_{\min} = 10$ | $\le 12$ |
| `GSSSGGSSGSG` | `CLOSED_PREFIX` | $L=6, r=4$, `sizes=[32,32,22,20,0]` (`LYC-057`, sharp 14) | $\le 14$ |
| `GGGSSSSGSSG` | `CLOSED_PREFIX` | $L=10, r=6$ (`SGSSS` empties), $h_{\min} = 23$ | $\le 14$ |
| `GSSSGGSSGSS` | `CLOSED_PREFIX` | $L=6, r=6$, $h_{\min} = 14$ (sharp check $\le 12$ at $h \le 50$) | $\le 16$ |
| `GSSSGGGSSGSG` | `CLOSED_EMPTY` | Exact center | $\le 11$ |
| `GSSSGGGSSGSS` | `CLOSED_PREFIX` | $L=8, r=6$, `sizes=[110,149,380,284,263,211,0]`, $h_{\min} = 30$ (sharp check $\le 13$ at $h \le 70$) | $\le 17$ |
| `GGGSSSSGSSSS` | `CLOSED_EMPTY` | Exact center (`outer = 1` forces `G`) | $\le 11$ |
| **`GGGSSSSGSSSG*`** | **OPEN / DEEP RAY** | **Attains verified First-$F$ depths 19 (`W=55`) and 23 (`W=83`) along `GGGSSSS(GSSS)^k`!** | **$\ge 23$** |

---

## Independent Verification of Witnesses

Both $n_{19}$ and $n_{23}$ are verified by pure decimal integer addition (`n -> n + int(str(n)[::-1])`) in `evidence/gsss_ray_results.json` and `evidence/depth23_odd_q_witness.json`:
- **`n_{19}`:** 49 digits, 19 steps strictly outside $F$, reaches $Q_{55}$ at $t = 19$ and the 55-digit palindrome $12^{53}1$ at $t = 20$.
- **`n_{23}`:** 76 digits, 23 steps strictly outside $F$, reaches $Q_{83}$ at $t = 23$ and the 83-digit palindrome $12^{81}1$ at $t = 24$.
