# How much of a carry row does reversal preserve?

I keep the width and add a positive base $b$ integer to its reversal, reading each row from the units end. The even component of the carries determines every individual carry. Observing this component for $O(\log b)$ consecutive additions recovers all the original opposite digit sums, uniformly in the width. The odd component behaves differently. Even if I also give the observer the exact next row of opposite sums, there can be exponentially many possibilities for the current one. I compute the maximum below, including bases two and three.

## Which states count as different

Write $J_n$ for reversal on $n$ entries and $d$ for the canonical digit row. Define

$$
P=(I+J_n)d,\qquad c_{-1}=0,\qquad
c_i=[P_i+c_{i-1}\ge b],\qquad
y_i=P_i+c_{i-1}-bc_i .
$$

Here $0\le i<n$. Append the extra digit $1$ to $y$ precisely when $g=c_{n-1}=1$. I call this case growth and $g=0$ a stay. The normalized integer is $F(d)$ and the next fold is $Q=(I+J_{n+g})y$. I count **distinct folds** $P$. They are precisely the symmetric rows with entries from $0$ to $2b-2$, positive outside entry and even central entry if there is a singleton center. Indeed each pair splits independently into two digits, with a positive high digit at the outside.

At a given width the fold is exactly the quotient for equality of the entire sequence of positive-time integers. One direction follows by normalization. Conversely, the integer $\sum P_i b^i$ determines $P$. At width $n\ge2$, division by $b^{n-1}$ gives a value in $[P_0,P_0+2)$ by the geometric sum bound. Its residue before division modulo $b$ fixes $P_0$ uniquely in that interval of possibilities. Subtract $P_0(1+b^{n-1})$ and divide by $b$ to continue at width $n-2$, allowing zeros on both ends. A singleton is read directly. This argument permits a fixed width of the input even if the output grows.

For instance 196 and 295 both give 887. Redistribution within a pair can preserve its sum without being a swap of entries. The quotient also forgets initial palindromicity, since 11 and 20 both give 22. For stopping at time zero I retain the initial palindrome bit separately. All carry histories here use the unrestricted iteration.

## The even observation

Consider $E=(I+J_n)c$ and $A=(I-J_n)c$, twice the projections on the two reversal sectors. From $E$ alone, read the pairs from the outside inward. A sum of zero or two gives both bits. A sum of one forces $P_i=b-1$, since all other sums force equal outgoing bits at the two positions. The low outgoing bit then copies the preceding low bit, already known. This also recovers the high bit, and the center has sum zero or two.

There is a local minimality statement. Suppose a fixed symbol function of the ordered bit pair is used at all paired positions, with the width, growth bit and singleton bit supplied separately. Exact recovery of the whole carry row at every width is possible if and only if that function separates the three members of each of

$$
\{00,01,11\},\qquad \{00,10,11\}.
$$

These are the options when the incoming low bit is zero or one respectively. To see necessity, take width eight, put $b$ on the outside pair, and use the second pair to set the desired incoming low bit by choosing $0$ or $b$. Use the fourth pair to set the opposite incoming bit by the same rule. The third pair can now realize any member of the chosen triple by taking $0,b-1,b$ respectively in the displayed order. Every other output pair stays fixed. Thus three symbols suffice and are necessary, and at three symbols the assignment is the pair sum up to renaming.

### Number of rows needed

Let $T_b$ denote the least uniform number of consecutive complete even observations determining the initial fold. Put $s=\lceil\log_2 b\rceil$. Then

$$
s+1\le T_b\le
\begin{cases}
4 & b=2,\\
4s+1 & b=3,4,\\
2s+3 & b\ge5 .
\end{cases}
$$

For the lower bound compare the folds $(1,0,0,1)$ and $(1,1,1,1)$. Both have zero carries for $s$ rows as their entries double.

For the upper bound compare two histories coinciding in the observations. Write their fold difference as a polynomial $D(z)$ in ascending digit order. The carry contributions to the two normalized rows cancel. On a stay the new difference is $2D$, and on growth it is $(1+z)D$, since padding a symmetric row with one high zero shifts its reversal by one. The first nonzero coefficient therefore doubles on stays and is preserved on growth. Whenever the outgoing carry words agree, all difference coefficients have magnitude at most $b-1$ because they are also differences of normalized digits. Thus $s$ stays followed by one further observation suffice.

For $b\ge5$ the outside sum $x=P_0$ alone bounds the number of stays. Its successor on a stay is $2x+a$ with $a\in\{0,1\}$ the carry entering the high position. Growth sends $b-1$ to $b$ and $x\ge b$ to $x+1-b$. Assign the following integer $V$ to the outside sum.

$$
\begin{array}{c|cccccc}
x & 1 & 2,\ldots,b-2 & b-1 & b & b+1,\ldots,2b-3 & 2b-2\\
V & 0 & 1 & 2 & 1 & 2 & 3
\end{array}
$$

Growth decreases $V$ by one. A stay increases it by at most one, since $1$ goes to $2$ or $3$, and $x\le b-2$ cannot reach $2b-2$. The remaining possible stay starts at $b-1$. Over $2s+2$ transitions the growth count exceeds the stay count by at most three, giving at least $s$ stays by parity. In bases three and four at most three consecutive growths are possible, with the longest chain starting at $2b-2$ and continuing through $b-1,b,1$. In base two, if all first three transitions grow, the coefficient just after the first nonzero one changes from $v$ to $v+3u$ where $|v|\le1$ and $|u|=1$, taking absent coefficients as zero. The fourth observation precludes this difference.

These bounds give the order in the base. For decimal the sharper threshold nine for complete carries is recorded in the [existing P196 results](https://github.com/taco-jpg/p196-algorithm/blob/8973771e889a4de97d7e02fb1ef434a02c649ba4/RESULTS.md#agent10ninecarrysharp), alongside the width and prefix refinements. The row decoder transfers every complete-row threshold directly to the even projection.

## What the odd observation loses

Fix $(n,g,A,Q)$, so the observer even knows the entire future of the folded process from the next state. Let two possible inputs have differences $D=P-P'$ and $e=c-c'$ in polynomial notation. Equality of $A$ makes $e$ symmetric, and $e_{n-1}=e_0=0$. The normalized digit difference is $D+(z-b)e$. Reversing at the **output width** and adding gives an exact test for equality of $Q$.

* On a stay, $2D=(2b-z-z^{-1})e$. Reduction modulo two gives $e_{i-1}\equiv e_{i+1}$ with missing entries zero. Starting from $e_{-1}=e_0=0$ every entry is even, hence zero because $|e_i|\le1$. Thus every attainable observation has exactly one fold.
* On growth, $(1+z)D=(b-1)(1+z)e$. Cancellation gives $D=(b-1)e$. Equivalently the row $H=P-(b-1)c$ is fixed throughout the fiber. Conversely any candidate with this $H$, the prescribed odd part and growth, valid digit sums and consistent carry recursion has the same $Q$.

This characterizes the entire ambiguity. In particular the high digit appended on growth changes the equation for the invisible carry difference. The fixed reversal decomposition alone does not specify that equation.

### Sharp maximum on growth

Put $m=\lfloor n/2\rfloor$ and $F_1=F_2=1$, $F_{j+2}=F_{j+1}+F_j$ in this formula. At width one the maximum is one. For $m\ge1$ it is

$$
M_b(n)=
\begin{cases}
F_{m+1} & b=2,\\
2^{m-1} & b\ge3\text{ and }(n\text{ even or }b\text{ even}),\\
3\cdot 2^{m-2} & b=3,\ n\text{ odd},\ m\ge2,\\
2^m & \text{otherwise}.
\end{cases}
$$

Indeed $c_0$ is fixed by $g$ and $A$. Each remaining pair with zero odd part has at most one free bit, and nonzero odd part fixes both bits. A singleton can vary only for odd $b$ because $P$ there is even and the change is $b-1$.

For $b\ge3$ take outside sum $b$ and choose each interior pair independently from $1,b$. These values force zero and one respectively, with $H_i=1$ in both cases. When $b$ is even use singleton zero if needed. For odd $b\ge5$ the two singleton choices $2,b+1$ force the corresponding bits and have the same $H$. These constructions have $A=0$. In base three, a variable singleton uses either $0,2$ or $2,4$. Sum two propagates and therefore requires one specified neighboring bit. If the nearest pair is variable, at most three combinations survive. If it is fixed there are at most two. The upper bound is attained using $0,2$ with the pairs just described, since $2$ works exactly when the neighbor has carry one. At $m=1$ the outside carry already supplies this one.

For binary, write the bits along the low half from outside inward. At a pair with $A_i=0$ the common value $H_i$ is zero or one. The choice $c_i=H_i$ gives the forcing sum $0$ or $2$. The other choice gives sum one and requires both adjacent carry inputs to agree with the chosen bit. Consequently consecutive equal $H$ values on such pairs force equal bits. Collapse each maximal constant run among consecutive interior pairs with $A_i=0$. Across two neighboring runs of different values, the two propagating choices cannot coexist. Selecting propagating runs gives an independent set on a path of at most $m-1$ positions, leaving an unused separator at every pair with nonzero odd part. This is an injection, since the remaining bits are fixed, including the singleton by parity. There are $F_{m+1}$ independent sets on a path of $m-1$ vertices by splitting on the last vertex.

To realize all of them take outside sum two, alternate $H=0,1,0,1,\ldots$ inward on the remaining pairs, and set both bits to $H$ except at the selected vertices where they are $1-H$. Take $P=H+c$ on these pairs. A propagating pair sees the required bit from its neighbors since neither is selected. The first such vertex has outside carry one. The innermost pair at even width sees its own low bit on the return side. At odd width force the center bit to the complement of the last interior $H$ using sum zero or two, choosing zero if there is no interior pair. This proves attainment.

At even widths and $b\ge3$, prescribing the total carry count as well still leaves at least $\binom{m-1}{\lfloor(m-1)/2\rfloor}$ distinct folds in one class by fixing the number of interior choices equal to $b$. All of them have different next integers by fixed-width injectivity. They agree from the second integer onward, so additional odd observations at any future times leave this ambiguity unchanged.

## The orbit beginning with 196

With $t=0$ at 196, the first ambiguity occurs at $t=3$. The two sums

$$
7436+6347=13783,\qquad 7796+6977=14773
$$

have carries $(1,0,0,1)$ and $(1,1,1,1)$, both with odd part zero. Their common next fold is $(4,11,14,11,4)$ and both next additions give 52514. There are exactly two compatible input folds, although there are several digit splittings of each.

Of the first 512 additions, 293 stay and 219 grow. Exactly 218 growths admit a second fold with the same odd observation and next fold. The largest count in this sample is $383692276733158673612800000$ at time 449, width 197. These are counts of possible inputs at that instant without requiring them to have arisen from any earlier iterate. In particular, agreement from two additions onward gives no information about whether the common orbit ever meets a palindrome.

For the count at a given growth I start with the actual outer carry pair and sum. Given the last pair $(l,r,s)$, try each next pair $(a,d,t)$ allowed by $H,A$, retaining it precisely when

$$
[t+l\ge b]=a,\qquad [s+d\ge b]=r.
$$

The first condition checks the new low carry, the second closes the previous high carry. Add path counts on identical states. At even width close the last pair by $[s+l\ge b]=r$. At odd width use the same two tests with $a=d$ and even $t$. Each path specifies exactly one fold because the carries are deterministic and $H$ fixes the sums given the bits.

The comparison with [Takemura's alternating moments](https://arxiv.org/abs/2601.06131) concerns which information a symmetry projection retains. His sign is that of permutations of a square, while here the involution reverses a digit row. The calculation that distinguishes a stay from growth requires the carry equations and the change of output width. Neither is supplied by a static sign projection. The [earlier magic matrix analysis](../../magic/notes.md) treats the two actions separately. I make no priority claim.

Run **python -B check.py** in this directory to compare the computed data with [results.json](results.json). The [script](check.py) groups 243714 folds in 70 base and width cases directly by normalized next fold, odd observation and growth bit. It checks every group against the counting procedure, verifies the maxima and even decoder, and independently checks the decimal iterates by integer addition. The finite checks supplement the arguments above.
