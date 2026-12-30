# Temporal rank of an endpoint relation

[Transport lemma](INFORMATION_TRANSPORT.md) · [Control rules](../extensions/control/notes.md) · [Benchmarks](ATLAS.md)

## 1. Which rank is being measured?

Pair the low-first input and output synchronously, padding the shorter on the right by a separate blank. Include controls in one initial column when present. The empty word encodes zero. The series $S_t$ accepts the canonical convolution of $(x,F^t x)$ and is zero on every other word. Full means continuing according to the specified map, with empty storage absorbing for the stack examples. Killed means omitting pairs which hit the terminal set at any time from 0 through $t$. These conventions differ from testing only the first $t$ input rows in some folded computations. Use a fixed field $K$ and put

$$r_t=\operatorname{rank}_K(S_t(uv))_{u,v\in\Gamma^*}.$$

Equivalently this is the dimension spanned by all rows of continuations. Reading one more column acts linearly on that span, since any zero combination of rows remains zero upon restricting the continuations to a common initial column. The empty row and evaluation at the empty continuation give initial and final vectors. Conversely a linear representation of dimension $d$ factors that matrix through $K^d$. This proves the minimal-dimension assertion used below. See [Sakarovitch on weighted automata](https://perso.telecom-paristech.fr/jsaka/ENSG/MPRI/Files/Lectures/FLAT-cplt-190123.pdf).

**Padding and composition.** Write $R_t$ for the rank when arbitrary trailing double blanks are accepted on every accepted pair. Then $r_t\le R_t\le r_t+1$. For the first inequality zero the double-blank transition. For the second append a state entered on the first double blank with weight equal to the current final evaluation, looping only there on further double blanks.

Suppose the one-step graph is synchronized, functional, and the output length exceeds the input length by at most $c$. The same applies to its restriction avoiding a regular target. Then

$$R_{t+s}\le R_t R_s.$$

At each outer column $(a,b)$ take $\sum_z M_{a,z}\otimes N_{z,b}$ over possible middle digits including blank. Beyond the displayed word multiply the final vector by the double-blank matrix to power $ct$ (increase the fixed bound if the encoding needs it). The middle word after the first $t$ steps fits and has exactly one padding to that length. Each factor enforces its own syntax. The deterministic intermediate is unique, so the sum is the desired indicator over every field. A killed path is the concatenation of two killed segments. The proof also works with unique intermediates or for path counts with multiplicities under the same length bound. It does not give ordinary field rank submultiplicativity for arbitrary existential composition.

Consequently, unless some power is empty, the subadditive limit
$$h=\lim_{t\to\infty}t^{-1}\log r_t=\inf_{t\ge1}t^{-1}\log R_t$$
exists. Indeed split a long time into blocks of fixed size and a bounded remainder. For eventual emptiness set $h=-\infty$. Each graph is regular by the same finite-track construction. In particular a deterministic synchronized graph has at most exponential rank. A finite linear representation of a binary-valued series also implies regularity since evaluation on finitely many basis columns distinguishes all rows.

**Changes of representation.** A bijective synchronous regular change of codes with bounded length change in both directions preserves $h$. Compose with its graph and inverse for a constant factor in each direction. Fixed-size grouping into radix powers also preserves $h$. A reader on small columns induces a reader on grouped columns by multiplying the fixed strings, with a finite check of the two final partial groups. Conversely buffer at most one group on each track and flush at the end. The factors depend only on the grouping. Arbitrary computable bijections need not have these properties. A finite-control change costing $k$ actual steps per step scales time, as $h(F^k)=kh(F)$ for the full family. Killed powers must test all internal times for the same formula.

For independent products on equal-width tracks the tensor construction gives the sum of the two exponents as an upper bound. It gives equality when full-rate independent minors can be aligned at common lengths and cuts, for example two full shifts. For commuting maps the same upper bound follows from $(FG)^t=F^tG^t$ and the composition estimate, when both maps meet its hypotheses. There is no reverse inequality even for commuting permutations on padded words. A cyclic left rotation on arbitrary widths and its inverse each have positive exponent by the cut test on widths $2t$, whereas the composite is identity. Extension of fields preserves rank by minors, and for indicators reduction to characteristic $p$ cannot increase it relative to characteristic zero. The all-field formulas below follow from integral constructions and identity minors. A greater difference between fields for the general exponent is left open.

## 2. Exact exponent for deterministic controlled replacement

Use the [controlled rules](../extensions/control/notes.md) with empty word as the only target, a deterministic table, ordinary unchanged suffixes and all entry controls included. The result holds for full and killed graphs. It includes tables in which some heads never return.

For a nonempty suffix type $z$ write $L_z$ for its language of canonical words and let $b_z(n)$ count distinct length-$n$ prefixes extendible to words in $L_z$. Put

$$s_z=\lim_{n\to\infty}\frac{\log(1+b_z(n))}{n},\qquad s_0=0.$$

Here and below a nonempty type means a type of a nonempty word. The limit equals the log of the largest spectral radius of a live component of a trimmed deterministic reader, floored at zero. Indeed the prefix counts count all length-$n$ paths starting at the initial state of this reader. Matrix powers give a polynomial times the largest growth rate as upper bound. A fixed path to a maximizing component followed by arbitrary internal paths gives the matching lower bound via a positive Perron vector, without a residue restriction on length. Finite languages give zero. Factors of length at most $n$ occurring anywhere in $L_z$ have the same polynomial-times-exponential upper bound by allowing any reachable state as start. If $x=\delta_d(z)$ then $dL_z\subseteq L_x$ for nonempty $z$, hence $s_x\ge s_z$.

**Return graph on original letters.** Its vertices are $(p,x)$ with $x\ne0$. For a digit $d$ over nonempty type $z$ with $x=\delta_d(z)$, draw
$$(p,x)\longrightarrow(r,z)$$
when the digit and its descendants finish in control $r$. Charge its exact positive duration $c$. There are finitely many durations because a deterministic finite return depends only on the head. Along a cycle the $s$ values are equal. Define
$$H_-=\max_C s_C\,\frac{|C|}{\sum_{e\in C}c_e}.$$

**Unfinished heads.** At a head which never returns, take the first child which never returns. Its earlier siblings have unique finite returns. This gives a functional graph, with edge charge one plus their durations and retained length $g_e$ equal to the number of later siblings if the old suffix is nonempty, zero otherwise. On a circuit the old suffix types have equal entropy, since the new suffix prepends a fixed word or both types are empty. Define
$$H_+=\max_C s_C\,\frac{\sum_{e\in C}g_e}{\sum_{e\in C}c_e}.$$
Empty maxima are zero. All data are finite and effective.

**Theorem 2.** For every field the two exponents coincide and satisfy
$$\boxed{h=\max(H_-,H_+).}$$

### Proof

Repeat a return cycle $j$ times. From a fixed prefix of length $m=j|C|$ above any $Z$ of the cycle type, the output is precisely $Z$ at time $j\sum c_e$. The prefix is valid by the type equalities read backwards. Choose extensions of distinct length-$m$ prefixes of $Z$ and cut after $m$ digit columns. The input on the left is fixed and the output on the left distinguishes all choices. The right side supplies the corresponding input. Crossed pairs fail by determinism, giving an identity minor of size $b_z(m)$. None of these computations hit empty.

For an unfinished circuit start at $dZ$ and finish a lap at $dVZ$ in the same control. Repeat $j$ times. A cut after $1+j|V|$ digits reads a fixed output prefix and $j|V|$ variable input digits following $d$. They reappear on the output side of the cut, yielding the analogous minor. Finite types or empty suffixes give no positive rate. Trivial rank at least one holds at every time by taking long inputs, since a step can remove at most one original digit. Existence of the limit makes the subsequence bounds sufficient.

For the upper bound partition a surviving trajectory by the original letters already completely removed and the first one remaining under processing. It has the form
$$ (U d Z,\ B Z). $$
The processed prefix $U$ returns in a prescribed control after a prescribed time $a\le t$. Its length is at most $t$. The fixed data are the entry and current controls, $a,|U|,d$, the type $z$ of $Z$ and elapsed time $t-a$ on $d$. Require that the latter is strictly less than the complete return time, allowing infinity. Then $B$ and the final control are fixed by these data. Trim any high padding when $Z$ is empty. There are polynomially many cases. If a return finishes exactly at the cut in time, take elapsed time zero on the next letter. Full trajectories already at empty have a separate finite reader counting total return cost up to $t$ and checking the final control. Its size is polynomial in $t$.

Here are details that matter for the rank upper bound.

1. Reading $U$ guesses consecutive types, checks $x=\delta_d(z)$ letter by letter and adds the corresponding finite return costs in a counter bounded by $t$. The type at the right boundary is checked against $dZ$. The complete annotation is unique. Controls of finite returns are deterministic. This gives a polynomial-size unambiguous reader. Empty higher suffix on the last letter is handled by the separate head cost, including trimming.
2. In each case check the fixed $B$, the prescribed prefix lengths and the type of $Z$. Comparing the two copies of $Z$ requires a queue of at most $D=\big||B|-|U|-1\big|$ digits. Admit only buffers which are factors of words of $L_z$, since every successful comparison has this property. During filling and draining keep the actual length and reject invalid padding. For empty $Z$ no buffer is needed. The number of states is bounded by a fixed polynomial in $1+t$ times $\exp(s_zD)$, by the factor estimate. The disjoint union is unambiguous on whole words by uniqueness of the decomposition. Its path-count representation bounds field rank.
3. For net deletion, discard cycles from the walk reading $U$. The remaining simple walk has bounded length. Every discarded cycle has entropy at least $s_z$ by monotonicity towards the tail. Thus $s_z(|U|+1)\le H_-a+O(1)$. For net expansion a returning head has bounded intermediate width. A nonreturning head follows a finite preperiod and a circuit of unfinished heads. The fixed sibling computations on each edge have bounded intermediate sizes. When the old suffix is nonempty its entropy can only increase as retained letters are prepended. Hence $s_z |B|\le H_+(t-a)+O(1)$. The empty case contributes zero. Only the larger of the two lengths is needed to bound $D$.

Combining the estimates gives $r_t\le\operatorname{poly}(1+t)\exp(t\max(H_-,H_+))$, proving the theorem. In particular zero entropy in this class implies a polynomial bound. The formula excludes a regular early stopping test unless it has been separately accounted for. Arbitrary transition choices can also destroy uniqueness.

### Consequences

Every universally terminating deterministic table of this form has **positive** exponent. To see this, some nonempty type has entropy $\log q$ since the type languages cover all canonical words. Take arbitrarily many digits in front of it. All return, and their types also have entropy $\log q$. The finite return graph must contain a cycle of this entropy. If $C_*$ is the largest finite digit cost then $h\ge(\log q)/C_*$. Yet first passage has a max-plus reader of dimension at most $PS+1$ independent of time. This proves a separation for the entire class.

For context-independent digit rules with zero popping, a live zero returns in one step above every nonempty suffix. With the single nonempty type this gives $H_-=\log q$. A rule emitting at most $k$ digits gives $H_+\le(k-1)_+\log q$. The table $1\mapsto1^k$ with all other digits popping attains $h=\max(1,k-1)\log q$ for $k\ge1$. For $k=1$ it has fixed avoiding words. At $k=2$ it has escape instead with the same exponent. For a pure deletion table $h=\log q$. More precisely $q^t\le r_t\le O(q^t)$ by a queue of length at most $t$ comparing each input digit after the first $t$ with the corresponding earlier output. Handle inputs of length at most $t$ by counting to $t$. This works with either stopping convention.

If every live digit, including zero, simply rewrites to itself, the rank stays bounded. A polynomial example on a regular domain is deletion on unary words, which has $r_t=\Theta(t+1)$. The output matches the input until the final $t$ input digits with blank output. Counting this terminal segment costs $O(t+1)$ states. Cutting between the two parts of a split terminal run of exactly $t$ blanks gives a permutation minor of size $t+1$, using a fixed initial matched letter for the killed convention.

For a nondeterministic fixed rule table, the one-step graph is still synchronized. Counting paths gives the tensor bound over a field, counting existence gives it over the Boolean semiring. Converting an ambiguous path-count reader to an ordinary indicator over a field is an extra operation. I leave a general exponent formula for that indicator open.

**Cost of obtaining the deterministic exponent.** With the higher-word reader and the rules supplied explicitly, there are $Pq(S+1)$ heads. Return saturation needs at most $P$ insertions per head and each sweep uses Boolean products along the listed rule words. Deterministic finite durations have polynomial bit length by the bounded-depth tree estimate in the [control proof](../extensions/control/notes.md). To compute $s_z$ one may reverse the high-first language for $z$, intersect with canonical syntax, determinize and trim. The subset step can be exponential. Take the Perron roots of the accessible live components and enumerate simple cycles of the two weighted graphs. These are finite computations with integer matrices. Ratios of times and lengths are rational, so comparing two candidate multiples of logarithms reduces after clearing denominators to comparing integer powers of real algebraic numbers. This is an exact algorithm without a claim of polynomial running time.

## 3. Affine maps in every integer radix

Let $F(n)=an+b$ on nonnegative integers with integral $a\ge1,b\ge0$, and take empty word for zero. Write $A=a^t$, $B=b\sum_{j<t}a^j$. After a paired prefix of length $\ell$ whose input value is $u$, the words must agree on the low output digits of $Au+B$. The remaining carry is $\lfloor(Au+B)/q^\ell\rfloor$. A fixed finite syntax check handles ended tracks, treating blanks as numerical zeros and accepting a final carry of zero.

For $a\ge2$ the carry is $O_{a,b}(A)$ and all $A$ consecutive values from 0 to $A-1$ occur at sufficiently large $\ell$, since $B/q^\ell$ is small and the step $A/q^\ell$ is smaller than one. Attach a common positive high input and distinct corresponding outputs. This gives an identity minor. Thus $r_t=\Theta(a^t)$ and $h=\log a$, including ordinary multiplication. For addition $a=1,b>0$ only two possible carries occur per cut until $\ell$ exceeds the length of $bt$, and thereafter only 0 and 1 occur. At least the distinct quotients $\lfloor bt/q^\ell\rfloor$ occur by using zero low inputs, again with a common large high input. Hence $r_t=\Theta(1+\log(1+t))$. Identity has constant rank, and a constant map has bounded rank after time one. These affine bounds for $a\ge1$ persist with a fixed finite terminal set. Large inputs used in the minors avoid it by monotonicity, and excluding hits on finitely many small initial inputs subtracts finitely many word indicators of length $O(1+t)$ for $a>1$ or $O(1+\log(1+t))$ for addition.

The [shortcut calculation](COLLATZ_CLASSIFICATION.md) treats changing affine branches. [Reverse-and-add](REVERSE_ADD_CLASSIFICATION.md) requires a different spatial encoding. A single column containing an arbitrary surplus output word is a different rank convention from serializing those digits. The comparisons here use the encoding specified in each proof.

## 4. Full and killed need separate analysis

On the binary deletion system choose the regular target of words containing a zero together with the empty word. Full deletion has exponent $\log 2$, whereas killing leaves unary deletion with exponent zero. Killing every word of length below two on the identity still leaves bounded positive rank. If every input hits within a fixed number of steps the killed graph eventually vanishes. Conversely universal termination need not give a uniform bound over widths. For an arbitrary regular target the survivor restriction is a time-dependent intersection and field rank has no general monotonicity under zeroing entries. No general ordering of the two exponents is assumed here.

[Checks](check.py) construct minors with canonical tracks, compare direct affine and stack iterations, and test a case where a fast cycle can see only a zero-entropy language. They do not establish the limits by numerical extrapolation.
