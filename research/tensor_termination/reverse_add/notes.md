# Palindrome preimages and the limits of a one-step test

For a positive seed in base $b\ge2$, I test the canonical word at time zero and after every addition. When I count preimages I apply the arithmetic map once even to a palindromic input. This distinction matters for $1$ in base two, which is already a palindrome and becomes $10_2$ after addition.

## The local calculation

Write $d=(d_0,\ldots,d_{L-1})$ from the units digit upward, with $d_{L-1}>0$. A trailing zero in the usual written integer stays in place during addition, so $120+021=141$. For the reversal $J_L$ put $P_\pm=(I\pm J_L)/2$. At fixed width the raw sum is $s=2P_+d$. The column tensor and the two ends satisfy

$$
C^{y,c'}_{a,z,c}=[a+z+c=y+bc'],\qquad c_0=0,\qquad c_L=e\in\{0,1\}.
$$

Here $a,z,y$ are digits and the carries are bits. I append $y_L=1$ exactly when $e=1$. A column resets the outgoing carry to zero for $s_i<b-1$, copies the incoming carry at $b-1$, and sets it to one for $s_i\ge b$.

At the pair $i<j=L-1-i$, use the same two input digits for both columns. The Boolean transfer from $(u,v)=(c_i,c_{j+1})$ to $(r,h)=(c_{i+1},c_j)$ is

$$
T^{r,h}_{u,v}=C^{y_i,r}_{d_i,d_j,u}\ C^{y_j,v}_{d_j,d_i,h}.
$$

    low end   u ──► [ C at i ] ──► r    toward center
                      d_i, d_j
    high end  v ◄── [ C at j ] ◄── h    toward center

Contract the four possible carry pairs from $(0,e)$ inward. Even width closes on $u=v$. An odd center $d_m$ closes on $2d_m+u=y_m+bv$. Unfolding this product gives each column equation once with every carry shared by its two neighbors. Conversely ordinary division with remainder from the low end determines the unique path and output. This proves equivalence at every width. The bound four is for these folded bonds with the output specified.

For $N=L+e$ the diagonal predicate is $D_{\rm pal}(y)=\prod_{i<N/2}[y_i=y_{N-1-i}]$ and the complementary predicate is $1-D_{\rm pal}$. For $e=0$,

$$
P_-y=P_-(c_{\rm in}-bc_{\rm out}).
$$

The raw sum commutes with $J_L$ and annihilates its odd sector. Normalization can break the symmetry, as $196\mapsto887$ shows. For overflow all comparisons use $J_{L+1}$. The symmetry of raw addition therefore gives neither an invariant palindrome set nor a ranking function.

## Exact one-step theorem

**Unchanged length, all bases.** The output is a palindrome precisely when all raw sums are below $b$. Indeed, subtracting paired equations for equal outputs yields

$$
c_i-c_{L-1-i}=b(c_{i+1}-c_{L-i}).
$$

The left side has absolute value at most one. Both differences must vanish, so $c_i=c_{L-1-i}$ and $c_{i+1}=c_{L-i}$. Starting at $c_0=c_L=0$ and using the two equalities inward forces every carry to vanish. Conversely zero carries give $y=s$. A one-digit input without overflow has only the two boundary carries and satisfies the same statement.

**Overflow for $b\ge3$.** A palindrome occurs precisely when all $s_i$ lie in $\{0,b+1\}$ and $s_0=b+1$. In the folded network keep the pending high digit $w=y_{L-i}$, initially $1$. At each pair impose

$$
s_i+u=w+br,\qquad w'=s_i+h-bv,\qquad 0\le w'<b.
$$

Initially $w=u+v$. Assuming this identity, the first equation gives $s_i=v+br$. If $(v,r)=(0,1)$ the high digit is at least $b$. If $(v,r)=(1,0)$ the high digit is at most $2-b<0$. Hence $v=r$, $s_i=(b+1)v$ and $w'=v+h=r+h$. Even width leaves one unmatched middle output digit and requires the carries to meet. At an odd center the condition $2d_m+u=w+bv$ gives $2d_m=(b+1)v$, which also covers length one. Conversely write $s_i=(b+1)a_i$ with symmetric bits $a_i$ and $a_0=1$. Zero-pad at both ends. Then $c_{i+1}=a_i$ and $y_i=a_{i-1}+a_i$ for $0\le i\le L$. Since $b\ge3$, these are digits and form a palindrome.

For instance $29+92=121$ overflows. For $b\ge3$, $L=2m+\epsilon$, $m\ge1$, $\epsilon\in\{0,1\}$, counting admissible outer pairs, inner pairs and centers gives

$$
N_{\rm same}=\frac{b(b-1)}2\left(\frac{b(b+1)}2\right)^{m-1}\lceil b/2\rceil^\epsilon,\qquad
N_{\rm grow}=(b-2)(b-1)^{m-1}\left(1+[b\text{ odd}]\right)^\epsilon.
$$

There are $b-2$ ordered pairs summing to $b+1$ and one summing to zero, excluded at the outside. A nonzero center in the overflow case must equal $(b+1)/2$. When $L=1$ the two counts are $\lfloor(b-1)/2\rfloor$ and $[b\text{ odd}]$.

**Binary exception.** At $b=2$, $(v,r,h)=(1,0,1)$ is possible with $s_i=1$, as in $110_2+011_2=1001_2$. Use the same equations with $(u,v,w)=(0,1,1)$ initially and choose $h\in\{0,1\}$ on each pair, retaining all valid triples $(r,h,w')$. The boundary tests $u=v$ or $2d_m+u=w+bv$ are exact because every output equality has then been imposed. This recurrence also gives a finite construction in any base.

## Minimal state counts and tensor dimensions

**Encoding.** I read outer-to-inner pair sums $P_s$ followed by a final test $Z$ for an even length or $O_d$ for a center digit $d$. A pair sum lies between zero and $2b-2$. Every positive initial sum is realizable with a nonzero leading digit. I reject an initial zero sum, the empty word followed by $Z$, and the empty word followed by $O_0$. The final test emits an answer and costs no extra state. The following dimensions apply to this encoding, including these invalid cases, with one transition per symbol reused across every length.

For $b\ge3$ use states $I,S,G,X$ for the initial position, the unchanged-length condition, the overflow condition and failure. From $I$, sums $1,\ldots,b-1$ enter $S$ and $b+1$ enters $G$. State $S$ loops on sums below $b$, and $G$ on zero or $b+1$. Other transitions lead to the absorbing $X$. At $Z$ accept $S,G$. At $O_d$ apply the respective sum test to $2d$, with a separate one-digit test at $I$.

In binary call the six reachable overflow triples $A=011$, $B=010$, $C=100$, $D=111$, $E=101$, $F=000$. The local equations give the transitions $A\xrightarrow{1}B$, $B,D\xrightarrow{2}\{C,D\}$, $C\xrightarrow{1}E$, $E,F\xrightarrow{0}\{A,F\}$, with all other choices impossible. Combining these sets with the no-carry state $S$ gives the table. The initial row rejects an initial zero sum.

| State | $P_0$ | $P_1$ | $P_2$ | Accepting tests |
|:---|:---|:---|:---|:---|
| I | X | SB | X | none |
| S | S | S | X | $Z,O_0$ |
| SB | S | S | CD | $Z,O_0,O_1$ |
| CD | X | E | CD | $Z,O_1$ |
| E | AF | X | X | $O_0$ |
| AF | AF | B | X | $Z,O_0$ |
| B | X | X | CD | $O_1$ |
| X | X | X | X | none |

**Proof of minimality.** Take a row for each reachable prefix, evaluated on a list of suffixes. Distinct rows require distinct deterministic states because the same continuation must give the same answer at a shared state. A stationary rational representation $\lambda M_{s_1}\cdots M_{s_m}\rho_{\rm end}$ of dimension $r$ factors this matrix at the prefix cut and therefore has $r$ at least its rank.

* For $b\ge3$ the suffixes $Z,P_1 Z,P_{b+1}Z$ distinguish all four states. The rows $I,S,G$ form a minor of determinant $-2$. Dropping the zero row $X$ realizes dimension three.
* For $b=2$ use $Z,O_0,O_1,P_1 Z,P_1 O_0,P_1 O_1$. In table order the rows are 000111, 110110, 111110, 101010, 010000, 110001, 001000 and 000000. All are distinct. The rows $I,S,CD,E,AF,B$ form a minor of determinant $2$. Replace $SB$ by the sum $S+B$ and $X$ by zero. Every transition and every final test respects these two equalities, giving a six-dimensional representation for all lengths.

Thus the deterministic counts are **four and eight** respectively and the rational dimensions **three and six**. They concern the one-step predicate. They give no bound on iterated reachability. The script stores reachable prefixes, suffix tests and minors, and exhausts the product of this deterministic machine with the independent folded carry recurrence for bases two through sixteen.

## A binary orbit that avoids every palindrome

Write binary words here in usual reading order and use powers on symbols for repetition. The first four additions give

$$
10110\to100011\to1010100\to1101001\to10110100.
$$

The first four words fail direct reversal tests. For $k\ge1$ and $t=2^k$ the word at time $4k$ is $A_k$. To verify this, evaluate a run of $j$ ones as $2^j-1$ and use $[uv]_2=2^{|v|}[u]_2+[v]_2$. This gives the following integer identities, where a reversed word may start with zeros.

| Phase | Word | Value | Reversal |
|:---|:---|:---|:---|
| $A_k$ | $10\,1^{k+1}\,01\,0^{k+1}$ | $48t^2-6t$ | $24t-3$ |
| $B_k$ | $11\,0^{k-1}\,1000\,1^{k-1}\,01$ | $48t^2+18t-3$ | $48t^2-30t+3$ |
| $C_k$ | $A_k0$ | $96t^2-12t$ | $24t-3$ |
| $D_k$ | $11\,0^{k+1}\,10\,1^k\,01$ | $96t^2+12t-3$ | $96t^2-24t+3$ |

The last two columns add to the next value in each row, ending at $192t^2-12t=A_{k+1}$. The entry word is $A_1$. Both $A_k$ and $C_k$ end in zero, while $B_k$ and $D_k$ begin with 11 and end with 01. Each of the four phases therefore avoids palindromes for every $k$. This is an induction on growing words, with no cycle of positive integers. The finite scan below verifies that all positive seeds smaller than 22 hit in base two.

## Reproduced checks and a failed candidate for 196

From this folder, run `python main.py --check` with assertions enabled to verify [results.json](results.json) or `python main.py` to rebuild it. The script compares integer reversal, column arithmetic, the folded input-output relation and the one-step test. It also changes the low digit of every proposed output to check rejection. The primary grid uses $1\le n\le\min(20\,000,b^5-1)$ per base for $2\le b\le12$.

| Output width | Inputs | Palindromic outputs |
|:---|---:|---:|
| Same | 71,657 | 32,176 |
| Increased by one | 57,344 | 730 |
| Total | 129,001 | 32,906 |

Additional checks cover every binary input up to 16 digits, ternary input up to 9 digits and input in bases 13 through 16 up to 3 digits. For bases 2 through 16, the first seed among 1 through 3,000 without a hit by step 300 was respectively

$$
22,\ 103,\ 290,\ 708,\ 1079,\ 2656,\ 1021,\ 593,\ 196,\ 1011,\ 237,\ 2701,\ 361,\ 447,\ 413.
$$

The list agrees with [OEIS A066450](https://oeis.org/A066450) over this range. Only binary 22 receives an infinite-time certificate here. Decimal seeds $1,19,29,89,194$ first hit at $0,2,1,24,3$. The [delayed control](../../196_CLOSURE_REVIEW.md) $1000206827388999999095750$ first hits at 293, so a cap of 292 would leave it unresolved.

The decimal trajectory starts $196,887,1675,7436,13783,52514,94039,187088$, in agreement with [OEIS A006960](https://oeis.org/A006960). At step 2,115 I reproduced the [local checkpoint](../../196_CLOSURE_REVIEW.md) of 882 digits with outer sums $(12,11,9,2)$. Of 2,115 outputs, 1,236 kept their width and had between 1 and 244 unequal mirror pairs. The 879 that grew had between 2 and 400. These are finite observations.

**Obstruction.** A set determined by width, complete outgoing carry word, final machine state before the center, center digit and number of unequal output pairs cannot be both forward invariant and palindrome-free while containing 196. Indeed 194 and 196 agree on all five quantities, with values $(3,010,S,9,1)$. Closure would also include $194\to685\to1271\to2992$. This rules out the proposed summary even if it retains the entire carry word. It leaves open the behavior of 196 under finer constraints.

## Prior work and scope

[Ando's manuscript](https://github.com/nkc-daiki/196-carry-asymmetry/blob/main/paper.tex) gives the two alternatives for $b\ge3$. The [existing Lean development](../../../formal/Continuum/Criterion.lean) covers the decimal criterion and the [local analysis](../../ARITHMETIC_DYNAMICS.md) treats the projection before normalization. [Vaughn Suite's note](https://p196.org/html/papers5.html) records the decimal counts. Its no-carry threshold should allow 9, as $18+81=99$ shows. [John Walker's report](https://www.fourmilab.ch/documents/threeyears/threeyears.html) gives the historical 196 computation, but the unqualified claim that carries prevent palindromes fails for 29.

For binary 22 I compared [OEIS A058042](https://oeis.org/A058042), the [reprint of Roland Sprague's argument on printed page 23](https://www.qedcat.com/function/07.5.pdf#page=25), [Trigg's 1973 paper](https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf) and the [workspace analysis of the binary carries](../../BINARY_RELAY.md). Walker's footnote gives the first name Ronald, while the reprint credits Roland. The formula for $B_k$ also works at $k=1$ with empty runs, giving $11100001$. I could verify the link to [Brockhaus's text](https://oeis.org/A058042/a058042.txt) in the OEIS entry but could not retrieve that text for comparison. [Seal's other-base examples](https://www.mathpages.com/home/dseal.htm) concern specific word families, which do not certify the first missed seeds in the scan. I make no claim of priority for the state counts or the rank calculation.
