# Shortcut maps, suffix actions and temporal rank

For positive odd $a,b$ and positive $n$ I use $T(n)=n/2$ on even inputs and $T(n)=(an+b)/2$ on odd ones. The target for the classification is 1. The rank theorem allows any fixed finite target $H$, including the empty set. Killing discards a pair as soon as some $T^i(n)$ lies in $H$ for $0\le i\le t$. The raw graph always iterates through target visits.

**Result.** In every fixed radix $q\ge2$, with digits read from the low end, the full and killed endpoint graphs have the same temporal exponent $\log\max(2,a)$ over every field. This includes $\log 2$ for a universally terminating finite-control pop system. I give the leading constants, then show how an alternative padding convention gives the smaller exponent $\log 2$ for classical Collatz.

## 1. The affine description

Use the two matrices
$$
B_0=\begin{pmatrix}1/2&0\\0&1\end{pmatrix},
\qquad
B_1=\begin{pmatrix}a/2&b/2\\0&1\end{pmatrix}
$$
on $(n,1)^T$, multiplying each new decision on the left. A word of $t$ decisions, with odd steps at zero-based times $i_1<\dots<i_h$, gives
$$
T^t(n)=\frac{A n+B}{D},\quad
D=2^t,\quad A=a^h,\quad B=b\sum_{j=1}^h 2^{i_j}a^{h-j}.
$$
The integrality condition $D\mid An+B$ is sufficient as well as necessary. Working backwards, the final numerator is an odd multiplier times the preceding numerator plus a multiple of $2^{t-1}$. Integrality therefore propagates back through every prefix. At each step the prescribed branch is the unique one giving an integer. Thus each word is realized by one class modulo $D$, every positive input realizes exactly one word, and distinct words give distinct pairs $(A,B)$. This is the finite parity property underlying [Bernstein and Lagarias's conjugacy](https://websites.umich.edu/lagarias/doc/bernstein.pdf). All divisibility tests here are over the integers, even for rank over a field of positive characteristic.

For an input prefix $0\le r<D$ and arbitrary high part $z$ the formula becomes
$$T^t(Dz+r)=A z+C,\qquad C=(Ar+B)/D.$$
I extend the raw arithmetic to $T(0)=0$ for this formula only. For $a\ge3$, maximizing each $i_j$ gives
$$
0\le B\le b\,2^{t-h}\frac{a^h-2^h}{a-2}.
$$
For $a=1$ the possible $B$ are exactly $bj$ for $0\le j<D$.

## 2. Rank of the canonical endpoint graph

Let $r(t)$ be the rank of the Hankel matrix of the characteristic series of the graph. A row is indexed by a prefix of paired digits and a column by a continuation. Both integers have canonical low-first expansions. The shorter track is padded only after its last digit with a separate symbol. Neither track is empty, and a pair of two padding symbols is illegal. The empty continuation can complete a valid graph word.

**Theorem.** For either convention on killing, as $t\to\infty$ with parameters fixed,
$$
\begin{aligned}
a=1:\quad r(t)&=(1+1/q)2^t+O_{b,q,H}(t+1),\\
a\ge3:\quad r(t)&=\frac{a^{t+1}}{a-1}+O_{a,b,q,H}\!\left((t+1)\max(2,a/2)^t\right).
\end{aligned}
$$

### Interior rows and an identity minor

Cut after $\ell$ symbols, let $N=q^\ell$, and let $u,v$ be the values of the low prefixes, counting padding as zero for arithmetic. The high parts are $X,Y$ with an absent track represented by zero. A branch contributes the line
$$D Y=A X+d,\qquad d=(A u+B-D v)/N$$
only when $d$ is integral. On $X,Y>0$ a prefix with no padding therefore gives a sum of distinct line indicators. These indicators are independent over any field. Each has infinitely many positive solutions because $\gcd(A,D)=1$, and any other distinct line meets it in at most one point. This argument also gives independence in the presence of any fixed finite list of singleton columns. A prefix already containing padding cannot use both positive tails.

For each distinct slope $A$ and each integer $-D<d<A$, I can isolate the line in a single row. Fix one branch $(A,B)$. Choose a large $N=q^\ell$ and take $0\le u<N$ satisfying
$$
Au+B\equiv Nd\pmod D,\qquad
0\le v=(Au+B-Nd)/D<N.
$$
There are arbitrarily many choices as $\ell$ increases. The limiting allowed interval for $u/N$ is the intersection of $(0,1)$ with $(d/A,(D+d)/A)$, which has positive length, and $u$ lies in one class modulo $D$. Every competing branch requires
$$N\mid(A'-A)u+B'-B.$$
For $A'\ne A$ this removes at most $|A'-A|$ choices. For $A'=A$ and $B'\ne B$ it removes none once $N>|B'-B|$. Only finitely many branches occur for fixed $t$. With $u$ chosen outside all these exceptions, write both prefixes using exactly $\ell$ digits, including any internal zeroes.

Choose for each line a private positive continuation avoiding the other lines and large enough to survive. Indeed $T^i(n)\ge n/2^i$, so $n>D\max(H\cup\{0\})$ suffices. The resulting minor is an identity matrix of size
$$R=\sum_{A\ \mathrm{distinct}}(A+D-1).$$
This argument works also when $q$ is odd, since it never assumes $N$ is a multiple of $D$.

### Upper bound when $a\ge3$

For the raw graph all offsets satisfy $d>-D$. Charge the interior lines $d<A$ to $R$. The offsets $d=A$ add at most $t+1$ dimensions. For $d>A$ one needs $N\le B$, so there are only $O(t+1)$ possible cuts. At each cut and fixed $h$ one has
$$A(N-u)+D v\le B,\qquad N-u=O(2^{t-h}),\qquad v=O((a/2)^h).$$
Consequently the number of unpadded prefix pairs contributing such lines is at most a constant times $2^t(a/4)^h$. Count one vector per such row for the sum of its excess lines. Summing the geometric progression over $h$ gives $O(\max(2,a/2)^t)$ per cut, since $a$ is odd.

For columns with $Y=0$ the line equation gives $X<D$. For columns with $X=0$ it gives $Y\le (A+B)/D=O((a/2)^t)$. These axes include the empty continuation and bound every extra dimension from canonical endings or padding. Killing deletes at most $|H|\sum_{i=0}^t 2^i$ raw pairs since each point has at most two predecessors. Each pair has length $O(t+1)$, as its input is at most $D\max H$ and its endpoint is at most exponential in $t$. A singleton word has rank at most its length plus one by listing its prefixes. This proves the upper bound, since $R=\sum_{h=0}^t(a^h+D-1)$.

### The boundary term when $a=1$

Now $R=D$. The additional columns $Y=0$ with $1\le X<D/q$ each have a singleton row. For each such $X$ choose $N$ large and
$$0\le u<N,\quad u+NX\equiv0\pmod D,\quad 0<v=(u+NX)/D<N/q.$$
The strict upper bound leaves an interval of length proportional to $N$. Use exactly $\ell$ input digits for $u$, but the canonical digits of $v$ followed by padding on the output track. Only the all-even branch $B=0$ can occur once $N>bD$. Padding forces $Y=0$, and the only accepted continuation is $X$. Large $N$ ensures survival. These rows vanish on the positive continuation columns used above and add $\lfloor(D-1)/q\rfloor$ independent rows.

For the upper bound, first consider cuts with $N$ larger than a fixed constant, in particular larger than $q\max(H\cup\{b,1\})$. A killed raw pair has input at most $D\max H$ and endpoint at most $\max(H\cup\{b\})$, so its correction is confined to $Y=0$, $X<D/q$. Count these columns and the origin separately. Columns $X=0$ have $Y\le b+1$, costing only a constant.

For $Y=0$ and $X\ge D/q$, the required low output $v=(u+NX+B)/D$ satisfies $v\ge N/q$. Its top digit is nonzero, ruling out earlier padding. The input also cannot be padded. Thus one may extend each interior line $d=-X$ by its matching point on this part of the axis at no extra cost.

It remains to count the interior contributions $d>0$. These require $D v<u+b(D-1)$ and $Nd=u+bj-Dv$ for $0\le j<D$. Since $u<N$ and $d\ge1$, necessarily $v<b$ and $d\le\lfloor(u+b(D-1)-Dv)/N\rfloor$. The positive solutions run through one progression modulo $b/\gcd(b,N)$ up to this bound, because $Nd-u+Dv>0$ already enforces the lower limit on $j$. For each fixed $v$ at most two upper bounds occur as $u$ varies. This gives $O_b(1)$ possible excess row vectors per cut. When $N>bD$, one still has to allow the offset $d=1$ if $u$ is near $N$, but $d>1$ is impossible. Count $d=1$ once. The remaining cuts cost $O_b(t+1)$ in total. The excluded bounded values of $N$ have only a constant number of prefixes. This completes the proof.

## 3. Alignment can change the exponent

For $a\ge3$ and $b<a$ there is another exact presentation, related to [Caucal and Rispal's division transducer for powers of shortcut maps](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf). Use radix $a$ with the high end first. On input $n$ of length $L$, write the quotient $\lfloor n/D\rfloor$ in **exactly** $L$ digits, allowing leading zeroes, then append $C$ in exactly $h$ digits. The input receives $h$ trailing padding symbols. This is a separate representation of the same endpoint. Its output value is $a^h\lfloor n/D\rfloor+C$.

To justify the width, maintain $A=a^h$ and $0\le C<A$, initially $(1,0)$. For the next low binary input digit $d$, form $w=A d+C$. The remaining value is $2A z+w$ for some $z$. On even $w$ set $C'=w/2$ and $A'=A$. On odd $w$ set $C'=(aw+b)/2$ and $A'=aA$. The inequality $w\le2A-1$ with $b<a$ preserves $C'<A'$. Thus the append operation is legal, including the empty append for $h=0$.

Long division by $D$ reads high digits with $D$ possible remainders. Each final remainder fixes one append word of length at most $t$, giving a graph recognizer with $O((t+1)D)$ states. For a matching exponential lower bound choose a large multiple $u_0$ of $D$ so all $u_0+r$ for $0\le r<D$ have the same length. Use these as input prefixes, paired with their common padded quotient. Append $k$ input zeroes with $a^k\ge D$. The next $k$ quotient digits represent $\lfloor a^k r/D\rfloor$, all distinct. Each complete continuation is private to its row, including the required final append. Choosing $u_0$ large makes every pair survive, and killing costs $O((t+1)D)$ by the singleton bound. Thus this presentation has exponent $\log2$ for both relations.

For $T_{3,1}$ the two calculations give $\log3$ and $\log2$ even in the same radix 3. The second convention moves the alignment by a time-dependent amount and allows leading zeroes. Reversing a whole paired word alone transposes the Hankel matrix up to permutations and cannot cause this change.

## 4. Where a finite return construction stops

**The finite case.** For $a=1$ store a carry $0\le c\le b$ in the control, initially zero. The unprocessed binary word has value $2z+d$, and its actual value is $2z+d+c$. Pop $d$ and store $c'=T_{1,b}(d+c)$. This yields $z+c'$, with $c'\le b$ since $d+c\le b+1$ and $b$ is odd. On exhaustion use the finite core $[1,b]$. The test for 1 on the stack and carry is regular. A carry state with unprocessed word is a different encoding from the raw canonical output of a completed step.

**The unbounded case.** For every $a>1$ the two binary head actions on the untouched high tail are the identity and
$$z\mapsto az+(a+b)/2.$$
They generate a commuting monoid with a single nonidentity generator of infinite order. After $k$ digits, every multiplier $1,a,\ldots,a^k$ occurs in $T^k(2^k z+r)$. The recursion of Section 3 applies also when $b\ge a$, with a bounded extra carry $\lfloor C/A\rfloor\le b$ since $C/A=r/2^k+B/(2^k A)<1+b$. Thus a power of one multiplier, a block of $h$ base-$a$ digits and a bounded carry suffice.

**Sharp obstruction for a specified summary.** Suppose for each low block $r$ a summary may give finitely many alternatives
$$T^k(2^k z+r)=2^j G(z)+c,$$
with $G$ drawn from one common library, $j$ any integer, and $c$ any constant. Even arbitrary tests on $z$ may select an alternative. At least $k+1$ library functions are necessary when $a>1$. Choose one block for each odd count. On an infinite subset of positive $z$, the choices for all $k+1$ blocks are simultaneously fixed. Reuse of the same $G$ at different counts forces a nontrivial power of the odd integer $a$ to equal a power of two, by subtraction at two distinct $z$. Conversely the $k+1$ multiplications $G_h(z)=a^h z$ suffice, since the additive constants are free. Finite killing only removes finitely many $z$ at each fixed $k$.

A second obstruction concerns **a single isolated step** with canonical binary stack contents required at both boundaries. Consider a finite-control machine that rewrites a bounded prefix and may test regular properties of the suffix, with no other storage. It must realize a functional relation at the output boundary. The inputs $2^L+1$ have outputs $a2^{L-1}+(a+b)/2$. For large $L$ their common high binary prefix has bounded length since the odd number $a>1$ has a second 1 at a fixed distance from its leading 1. Hence the low-first stack can retain only boundedly many untouched bottom symbols. On a successful computation it must pass through bounded height, since at most a bounded prefix is ever modified in a step. Two distinct inputs would share an intermediate configuration and hence an available final output, contradicting functionality and the distinct outputs. This obstruction allows an arbitrary number of internal steps. It does not apply to a representation storing an unbounded pending conversion elsewhere.

**Classical mixed radix.** For $T_{3,1}$ one deletes a last binary zero or changes a last binary one to a ternary two, writing digits high first. Moving the ternary digit $e$ past a binary digit $d$ replaces the value $3d+e$ by $2e'+d'$ with $e'=\lfloor(3d+e)/2\rfloor$ and $d'=(3d+e)\bmod2$. A leading 1 absorbs a remaining ternary digit by converting $3+e$ back to binary. This gives a single finite-state pass, potentially through the entire old word, after an odd step. The [existing checker](../arithmetic/rewriting.py) implements the rule system of [Yolcu, Aaronson and Heule, Theorem 3.17](https://arxiv.org/pdf/2105.14697). The current argument needs only the normalized schedule. Their equivalence for arbitrary rewrite paths also uses a termination argument for the auxiliary rules and a reduction to well-typed words.

The commuting head actions give a precise subclass of sequential suffix transformations. At $a=3$ the $h$-digit block in Section 3 is ternary and the next parity depends on the whole block. The finite return criterion for an unchanged suffix cannot assume that an earlier digit will see its original continuation on return. The multiplier bound rules out repairing that assumption with a fixed library of the displayed type. It does not imply undecidability or exclude a finite proof of termination by another method.

## 5. What can be certified

Here the target is 1. An avoiding set is nonempty, excludes 1 and is forward invariant.

| Parameters | Established status | Certificate or obstruction | Canonical exponent |
| --- | --- | --- | --- |
| $(1,1)$ | All starts reach 1 | One additive digit cost | $\log2$ |
| $(1,b)$ with $b>1$ | All enter $[1,b]$. The fixed point $b$ avoids 1 | A cyclic permutation on each orbit of residues under inverse doubling | $\log2$ |
| $(5,1)$ | Some starts avoid 1 | $13\to33\to83\to208\to104\to52\to26\to13$. No infinite eventually periodic avoidance set | $\log5$ |
| $(21,1)$ | Hit or avoidance decidable for each seed | Period 63 suffices for a nonempty certificate. Some seeds require an approach to it | $\log21$ |
| $(3,1)$ | Universal termination unresolved | No infinite eventually periodic avoidance set. No general ranking established here | $\log3$ |

**Ranking.** For $(1,1)$ charge 1 for a binary zero and 2 for a binary one. Even steps discard a zero. For an odd number with a zero preceding its last run of ones, rounding up after halving reduces length by one without increasing the number of ones. An all-ones word of length at least two becomes a power of two of the same width, reducing the number of ones. This is a one-state additive ranking, or a one-dimensional natural matrix ranking using factors 2 and 4. For $a=1$ and any odd $b$ the value $n$ itself strictly decreases above $b$, and the two homogeneous coordinates compute it from digits by the matrices with top rows $(2,d)$ read high first. On $[1,b]$ each residue modulo $b$ occurs once and the map acts by inverse doubling. Thus a seed hits 1 precisely when it is congruent to a power of two modulo $b$. A nonterminal cycle or invariant rules out every global strict well-founded ranking to 1.

**Periodic and nonperiodic certificates.** The [period classification](../collatz/notes.md) gives an infinite eventually periodic avoidance set for $b=1,a>1$ precisely when
$$\gcd\left(a,(2^{\operatorname{ord}_a(2)}-1)/a\right)>1.$$
The sufficient implication for avoidance is the [Franco and Pomerance obstruction](https://math.dartmouth.edu/~carlp/PDF/paper101.pdf). In these cases write the start as $2^j u$ with $u$ odd. A hit occurs exactly for $u=1$ or $au+1$ a power of two, since a second odd step places the orbit in a certified sector. For $a=21$ one sector is the units modulo 63 outside the powers of two. Adjoining the chain $7\cdot2^j$ gives a binary regular, nonperiodic certificate, since $T(7)=74$ belongs to the sector and the intersection with multiples of seven is precisely the chain.

For every $b>1$ one has $T_{a,b}(bn)=bT_{a,1}(n)$. Thus multiples of $b$ certify avoidance. There is also a nonperiodic binary regular certificate. When $a=1$ take $b\cdot2^j$ for all $j\ge0$. For $a>1$ delete the chain $ba\cdot2^j$ from the multiples of $b$. In scaled coordinates an odd input cannot map to a multiple of $a$, so only the chain itself could enter that deleted set. These elementary constructions do not classify every seed for $a>1,b>1$.

For $(5,1)$ take all repeated doublings of the three odd cycle terms or allow a fixed further number of inverse odd steps. The [automatic certificate theorem](../extensions/automatic/notes.md) applies to both 3 and 5. Any binary automatic avoiding set reaches finitely many cycles within a uniformly bounded number of odd steps. [An earlier online manuscript, Section 6](https://rstation.ai/problems/collatz/papers/66/v2) reports the corresponding density obstruction for 5. A binary regular certificate through a given seed therefore exists exactly for an avoiding seed eventually entering a cycle, since the finite path and cycle suffice in the converse direction. This equivalence does not decide existence for an arbitrary input.

**Escape.** No unbounded orbit of an odd-parameter shortcut map has eventually periodic parity. If it did, the values a period apart after entry would share every finite parity prefix, hence coincide modulo all powers of two. In particular no fixed list of phases with blocks repeated at nonnegative integer affine rates in the phase count can prove escape. In an even radix eventual parity is determined by the last nonempty block, and in an odd radix the sum of the digits modulo two is eventually periodic. The [word analysis](../extensions/languages/notes.md) treats more general bounded languages. No noncyclic escaping positive orbit is established here for the shortcut controls. For the related residue map halving even inputs and tripling odd ones, an odd start $n>1$ gives the explicit escaping orbit $3^j n$. This map lies outside the stipulated positive odd shortcut parameters.

## 6. Exact verification and scope

Run the following from the classification directory. The default compares the computed table with [results.json](collatz/results.json) without writing.

~~~text
python -B collatz/check.py
~~~

[The verifier](collatz/check.py) explores all residuals at each sampled parameter choice. Its state stores both canonical ending flags, the surviving lines and the finite list of forbidden pairs as remaining high parts. A new digit pair $x,y$ replaces $d$ by $(Ax+d-Dy)/q$ if integral. Padding has arithmetic value zero and remains compulsory once started. Both tracks padding at one position is rejected. The possible offsets stay bounded because division by $q$ contracts the previous offset and the added digits are bounded. Thus the exploration is finite.

For exact elimination each residual uses independent coordinates for interior lines, singleton axis points and finitely many deleted interior points. Independence follows from private positive solutions outside any finite collection of points. Vectors with no coordinates have no accepting continuations. The program compares the rank over the rationals with the rank over the field of two elements and verifies the lower minor size. The ranks agree across those two fields in all 93 parameter rows. This observation concerns the sample. The exponent proof applies in every characteristic.

| $(a,b)$ | Time | Binary full rank | Binary killed rank |
| --- | ---: | ---: | ---: |
| $(1,1)$ | 7 | 205 | 206 |
| $(1,3)$ | 5 | 73 | 73 |
| $(3,1)$ | 5 | 575 | 576 |
| $(5,1)$ | 4 | 884 | 887 |
| $(21,1)$ | 2 | 529 | 532 |
| $(3,11)$ | 2 | 45 | 44 |

Removing graph entries can raise or lower rank. At $(1,1)$ and time seven the full rank changes from 205 to 180 to 146 for radices 2, 3 and 10. The table also includes 512 low blocks at width nine for each of seven parameter choices, with four high-tail evaluations per block. The alternative high-first representation was checked for 2,048 inputs each at multipliers 3, 5 and 21.

[Prior work on powers](https://monge.univ-eiffel.fr/~rispal/sujet.eng.html) supplies the direct division construction. [Stérin and Woods](https://mural.maynoothuniversity.ie/id/eprint/15714/1/DW_the%20collatz.pdf) study finite transducers and conversion between bases in the classical map. The rank computation here concerns the characteristic series of a paired graph with explicit alignment, a different quantity from a sequential machine's state count with a final output function. I have not established priority for the rank constants or the tail-library bound.
