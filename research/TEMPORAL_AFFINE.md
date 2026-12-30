# C. Endpoint ranks for residue-dependent affine iterations

[Decimal encoding](TEMPORAL_RANK.md) · [Rank bounds for reverse and add](TEMPORAL_BOUNDS.md) · [Short exact calculation](temporal_affine.py)

I obtain an exponential rank law for the full and killed endpoint graphs of the shortcut Collatz map
\[
 T(n)=\begin{cases} n/2 & n\text{ even},\\ (3n+1)/2 & n\text{ odd}.\end{cases}
\]
The two ranks are **equal for every \(t\ge4\)** in the encoding below. Both satisfy
\[
 r_t=\frac{3^{t+1}-1}{2}+(t+1)(2^t-1)+O(t\,3^{t/2}).
\]
The exponential rate changes from **3 to 2** if each odd multiplication and the ensuing division by two count as separate steps. This dependence on the clock is relevant when comparing arithmetic systems.

The proofs use the affine terms of the triangular matrix products as well as their diagonal entries. In particular, even one fixed slope can require exponentially many independent continuations. The results concern the rank across digit positions for an entire endpoint relation, leaving the fate of any specified trajectory open.

## 1. Encoding and a common rank argument

For radix \(q\ge2\), read the digits of the input and output together from the units end. I reserve the leading nonzero digit on each side as its end marker, as the central digit is reserved in the folded decimal representation. If one side ends first, the terminal column includes all surplus digits on the other side. Thus a terminal is a pair of positive integers \(U,V\) with \(\min(U,V)<q\), written in canonical radix \(q\). Either side may be shorter, since the affine maps can decrease width. The use of units-first digits follows from the divisions by \(q\), which determine each new branch from the low end.

At a cut after \(m\) ordinary letters let \(x,y\in[0,q^m)\) be the integers given by the two prefixes. The continuation, including its terminal, represents an arbitrary pair \(u,v\ge1\). The complete integers are
\[
                   n=x+q^m u,\qquad z=y+q^m v.
\]
Every pair of positive integers has exactly one encoding, since one can strip successive low digits until the shorter side has just its leading digit. For each fixed \(t\), only finitely many terminals are used. Indeed the one-step ratio of output to input is bounded above and bounded away from zero on the positive integers for all maps considered below. Allowing every other terminal just appends zero columns.

A row of the Hankel matrix is indexed by \((m,x,y)\) and a column by \((u,v)\). The full entry is \([z=T^t(n)]\). The killed entry also requires \(T^i(n)\notin H\) at \(0\le i<t\), for a fixed finite set \(H\) of positive integers. I take \(H=\{1\}\) for the Collatz calculation. The final integer is still visible even if it is a target. Ranks are over \(\mathbb Q\).

### Affine lines as independent suffix functions

A branch word gives an equation \(D z=A n+B\) with \(A,D>0\), \(\gcd(A,D)=1\) and \(B\ge0\). Substitution yields the suffix function
\[
       f_{A,D,d}(u,v)=[Dv=Au+d],\qquad
       d=(Ax+B-Dy)/q^m .
\]
Nonintegral offsets contribute nothing. Distinct triples give distinct lines since the slopes are in lowest terms. Every line contains infinitely many positive integer pairs, by choosing \(u\) in a fixed residue class modulo \(D\). Two distinct lines meet at most once. Consequently **every finite set of these functions is independent even after arbitrary changes at finitely many points**. For each line choose a point on it outside all the intersections and altered points. These columns form an identity minor. In particular the span of the unaltered line functions has zero intersection with the space of functions of finite support.

For each attainable slope, the following offsets supply the main term:
\[
                   1-D\le d\le A-1.                                    \tag{1}
\]
Here and below I show that an entire prefix row can equal one of these lines. Merely locating the line within a union would give no such lower bound.

Suppose \(D=q^h\) and the chosen branch word holds on a progression \(r+Rj\), with \(0\le r<R\), \(R\) a power of \(q\) divisible by \(D\), and output \(b+(AR/D)j\) there. The formula at \(j=0\) can be evaluated algebraically even if \(r=0\). Choose \(q^m\) a sufficiently large multiple of \(R\) and set \(x=r+Rj\) for \(0\le j<q^m/R\). Every continuation of \(x\) has this same branch word. Write \(L=q^m/D\). The output at \(x\) is \(b+(AR/D)j\). Dividing by \(L\) and taking the integer part attains every value from 0 to \(A-1\) because the initial quotient is zero, the final real quotient tends to \(A\), and successive real quotients differ by less than one for large \(m\). More precisely the last quotient is \(A+(b-AR/D)/L\), so its floor is at least \(A-1\).

Write that output as \(c+Lw\) with \(0\le c<L\). Choosing \(y=c+Lp\) for \(0\le p<D\) gives \(d=w-p\). This realizes all of (1). Choosing \(m\) still larger makes every possible input through this cut exceed \(q^{t-1}\max H\) for nonempty \(H\). Since a step decreases the integer by at most a factor \(q\), no such input can be killed. Thus for either graph
\[
                    r_t\ \ge\ L_t:=\sum_{(A,D)}(A+D-1),                \tag{2}
\]
where each distinct attainable slope is counted once.

### A uniform upper estimate

Assume there are at most \(P(t)\) distinct slopes, that \(B\le C\rho^t\) with \(\rho\ge q\), and that for every nonempty prefix each branch condition is enforced by its affine equation together with any check fixed by the prefix. I verify these hypotheses separately for each map. The deterministic branch words then give a sum of line indicators, since their accepted continuations are disjoint.

For \(m\ge\lceil t/3\rceil\) every line satisfies
\[
                 -D<d<A+C\rho^t/q^{t/3}.
\]
The number of extra integer offsets above (1) is at most \(1+C\rho^t/q^{t/3}\) per slope. The number of shorter prefix rows is \(O(q^{2t/3})\), including the empty prefix. This bounds the rank of the full matrix by counting line functions and then adding the remaining rows.

For the killed matrix, the deleted entries have \(n\le q^{t-1}\max H\). Their final integers belong to the at most \(t|H|\) values \(T^j(h)\), \(h\in H,\ 1\le j\le t\). At each depth \(m\ge\lceil t/3\rceil\), at most \(q^{t-1-m}\max H\) positive input tails \(u\) and \(t|H|\) output tails \(v\) can occur in this difference. Summing the geometric bound over these depths costs \(O(tq^{2t/3})\) columns. Shorter prefixes have already been counted.

Combining with (2) gives for both graphs
\[
      L_t\ \le\ r_t\ \le\ L_t+
      O\!\left((P(t)+t)(\rho/q^{1/3})^t\right).                         \tag{3}
\]
All constants can depend on the fixed map, radix and target set. The lower and upper arguments concern every width.

## 2. A radix-\(q\) family

Choose positive integers \(a_i\) coprime to \(q\) and nonnegative \(c_i\) with \(a_i i+c_i\equiv0\pmod q\), for \(0\le i<q\). Set
\[
                 T(n)=(a_i n+c_i)/q,\qquad i=n\bmod q .
\]
Let \(M=\max_i a_i\), \(C_0=\max_i c_i\), and \(\mathcal P_t\) be the set of **distinct** products of \(t\) multipliers. Then
\[
 \begin{aligned}
 L_t&=|\mathcal P_t|(q^t-1)+\sum_{A\in\mathcal P_t} A,\\
 \lim_{t\to\infty}(r_t^{\rm full})^{1/t}
 &=\lim_{t\to\infty}(r_t^{\rm killed})^{1/t}=\max(q,M).
 \end{aligned}
\]

Indeed a branch multiplies the homogeneous coordinates by
\[
                    q^{-1}\begin{pmatrix}a_i&c_i\\0&q\end{pmatrix}.
\]
A word \(i_0,\ldots,i_{t-1}\) gives \(D=q^t\), \(A=\prod_j a_{i_j}\) and
\[
                  B=\sum_{j=0}^{t-1}q^j c_{i_j}\prod_{k>j}a_{i_k}.
\]
The affine equation is sufficient. Reducing it modulo \(q\) forces the first residue to be \(i_0\), since the product of the later multipliers and \(a_{i_0}\) are units modulo \(q\). Substituting the resulting first iterate and dividing by \(q\) repeats the argument. Thus each branch word holds exactly on a residue class modulo \(q^t\), which exists by coprimality. This proves the required progression property with \(R=D\).

Coprimality excludes \(M=q\), so \(B\le C_0(M^t-q^t)/(M-q)\). There are at most \((t+1)^q\) distinct products, and \(L_t\) lies between \(\max(q,M)^t\) and \(2(t+1)^q\max(q,M)^t\). Applying (3) with \(\rho=\max(q,M)\) proves the limits and the stronger equivalence \(r_t/L_t\to1\).

For the shortcut \(T_{a,b}\) with even branch \(n/2\), odd branch \((an+b)/2\) and fixed positive odd \(a,b\), \(a\ge3\), the products are \(1,a,\ldots,a^t\). Both ranks therefore satisfy
\[
                         r_t\sim\frac{a^{t+1}}{a-1}.
\]
The additive term can change individual ranks even though it leaves this leading asymptotic unchanged.

## 3. Counting the multiplication separately

Take the raw rule \(C(n)=n/q\) on multiples of \(q\) and \(C(n)=an+c_i\) on other residues \(i\). Here \(a\ge1\) is coprime to \(q\), and \(c_i\ge0\) satisfies \(ai+c_i\equiv0\pmod q\). Every multiplication is followed by a division if the word continues. Put \(k_*=\lceil t/2\rceil\). In this clock
\[
       L_t=\sum_{k=0}^{k_*}(q^{t-k}+a^k-1),\qquad
       \lim_{t\to\infty}r_t^{1/t}=\max(q,\sqrt a).
\]
For the ordinary Collatz rule \(q=2,\ a=3,\ c_1=1\), this gives \(r_t\sim 2^{t+1}\) on both graphs.

To prove the formula, group each multiplication followed by division into one shortcut branch. Treat each remaining division as the zero branch of the shortcut. There can also be a final multiplication without its division. Thus \(k\) multiplications give \(A=a^k,\ D=q^{t-k}\). All \(k\) in the displayed range occur, by using \(k\) multiplication-division pairs and extra divisions whenever \(2k\le t\), or finishing with a multiplication when \(2k=t+1\). Every grouped word has a residue progression with \(R=D\) when complete and \(R=qD\) when a final division is missing. In the latter case the original affine equation together with \(z\equiv0\bmod q\) is sufficient, since dividing the output by \(q\) recovers the complete shortcut equation. This extra condition is fixed by every nonempty output prefix.

For the additive term, each of the \(k\) contributions with \(j\) multiplications still to follow has at most \(t-k-j\) preceding divisions. Hence
\[
       B\le C_0 q^{t-k}\sum_{j=0}^{k-1}(a/q)^j,\qquad C_0=\max_{i>0} c_i.
\]
If \(a<q\) this is \(O(q^t)\). If \(a>q\) it is \(O(q^t(a/q^2)^k)\), bounded by \(O(\max(q,\sqrt a)^t)\). The same coprimality excludes equality \(a=q\). Applying (3) to these \(k_*+1\) slopes proves the claim.

The clock affects how much of the input the endpoint must remember. The all-division branch alone requires \(q^t\) continuations, while at most \(\lceil t/2\rceil\) multiplications fit in the raw clock. The shortcut permits \(t\) multiplications.

## 4. Exact comparison for the shortcut \(3n+1\)

Return to \(q=2,\ a=3,\ b=1\) with target 1. For \(0\le x<2^m\), let \(k\) be its number of odd steps through time \(m\) and \(c=T^m(x)\), using \(T(0)=0\) for prefixes. Then \(0\le c<3^k\). Inductively, adding one high bit \(h\) to the prefix changes the value at time \(m\) to \(c+3^k h\le 2\cdot3^k-1\). The next step sends an even value below \(3^k\) and an odd one below \(3^{k+1}\).

For \(m\ge t\), write \(x=r+2^t j\), \(0\le r<2^t\). The preceding bound at time \(t\) gives \(T^t(x)<3^k2^{m-t}\), where now \(k\) counts the first \(t\) odd steps. Thus every nonzero row at these depths is a single line in (1). Together they span exactly
\[
                 L_t=(t+1)(2^t-1)+(3^{t+1}-1)/2
\]
dimensions for either graph.

### The extra dimensions from short prefixes

For \(m<t\), let \(\ell=t-m\). After the first \(m\) steps the value is \(3^k u+c\). A remaining word \(\tau\) of \(\ell\) steps with \(j\) odd positions \(0\le h_1<\cdots<h_j<\ell\) gives a line with
\[
 \begin{aligned}
 A&=3^{k+j},\quad D=2^t,\\
 B_\tau&=\sum_{i=1}^j 3^{j-i}2^{h_i},\\
 d&=3^j c+B_\tau-2^\ell y.
 \end{aligned}                                                        \tag{4}
\]
Only coordinates \(d\ge A\) can add to the rank. For each \(\ell,j\),
\[
 B_\tau\le 2^{\ell-j}(3^j-2^j)\le3^\ell-2^\ell
\]
by moving the odd positions as late as possible. In particular \(d\ge A\) requires \(y<(3/2)^\ell\).

For \(m\le t/2\) there are at most \(2^m\lceil(3/2)^\ell\rceil\) such prefix rows at depth \(m\), which is \(O(3^{t/2})\). For \(m>t/2\), all extra offsets for a fixed slope lie in \([A,A+3^{t/2})\). Counting those offsets once per slope gives the sharper error \(O(t\,3^{t/2})\) claimed at the start.

### Why killing leaves the rank unchanged after three steps

If a trajectory has visited 1, its endpoint is either 1 or 2. The shorter word has at most one digit below the leading marker. Consequently only three prefix rows can change, the empty row and the two rows of length one with \(y=0\). Each change has finite support since the starting integer is bounded by \(2^{t-1}\).

For \(t\ge4\) none of those rows participates with nonzero coefficient in any dependence of the full Hankel matrix. This follows by testing the three extra line coordinates below in order. All have denominator \(2^t\).

| Prefix row | \(A\) | \(d\) |
| :--- | ---: | ---: |
| Empty | 3 | \(2^{t-1}\) |
| \(m=1,\ x=0,\ y=0\) | 3 | \(2^{t-2}\) |
| \(m=1,\ x=1,\ y=0\) | 9 | \(6+2^{t-2}\) |

Each entry is supplied by putting the sole remaining odd step at the last position. At slope numerator 3, formula (4) either gives \(d\le2\) from an odd step already taken or gives \(d=2^h-2^\ell y\) with \(h<\ell\). This isolates the first row, then the second once the first coefficient is zero.

For the last coordinate disregard those two rows. If \(m=1\) and \(y=1\), the largest possible offset is at most \(2^{t-3}\) for \(x=0\), or \(6-2^{t-2}\) for \(x=1\). For \(m\ge2\), two odd steps already taken give \(d\le8\) and one gives \(d\le6+2^{t-3}\). With neither taken, the only possible value greater than \(2^{t-2}\) at numerator 9 comes from \(m=2,\ y=0\) and the final two positions both odd. Indeed the two terms have the form \(3\cdot2^i+2^j\) with \(i<j\le t-3\), and lowering either of the two maximal positions brings the sum below the threshold. That maximal value is \(5\cdot2^{t-4}\), which cannot equal \(6+2^{t-2}\) since \(2^{t-4}\ne6\). This isolates the third row.

A dependence of the killed rows would make the same combination of full rows a finitely supported function. The line argument in section 1 forces that combination to vanish. Conversely every dependence of full rows avoids the three affected rows, so it persists after killing. Hence the ranks agree exactly for \(t\ge4\).

### First values

| \(t\) | Contribution \(L_t\) | Full | Killed |
| :--- | ---: | ---: | ---: |
| 1 | 6 | 6 | 7 |
| 2 | 22 | 22 | 24 |
| 3 | 68 | 69 | 70 |
| 4 | 196 | 199 | 199 |

For \(\ell\le2\), \(B_\tau<3^j\) precludes an extra line. At \(\ell=3\) an extra line requires \(y=0\). This leaves only the empty row at \(t=3\) and the three rows of the table above at \(t=4\), all independent by their extra coordinates. For \(t=1,2,3\) the deleted inputs are respectively \(\{1\},\{1,2\},\{1,2,4\}\). At \(t=1\) the empty prefix gains a point correction. At \(t=2\) both the empty prefix and the prefix \((0,0)\) do, independently since only the former correction includes the suffix \((2,2)\). At \(t=3\) the empty prefix already contributes an extra line and the prefix \((0,0)\) gains a point correction. The [checker](temporal_affine.py) reconstructs these short rows by (4) and keeps the finite point coordinates separate. Run `python -B -m research.temporal_affine` from the project root. The all-time assertions follow from the proofs above, independently of this check.

## 5. Dependence on the encoding

If every digit including the leading one is paired until the shorter number ends, the old matrix is a submatrix up to relabeling. Restrict to continuations with at least one ordinary pair remaining, which again encode exactly \(u,v>0\). The omitted columns have \(u=0\) or \(v=0\). For the shortcut \(3n+1\) map, \(v=0\) implies \(u<2^t\) by the bound on contraction. If \(u=0\), then \(v<2(3/2)^t\) since \(T^t(n)+1\le(3/2)^t(n+1)\) and \(n+1\le2^m\) at such a cut. These columns add at most \(O(2^t)\) dimensions. Thus the rate 3 and leading coefficient are unchanged. The exact equalities between ranks and the short values above use the leading-marker convention.

The argument uses labels for the input and final output and eliminates the itinerary. A system that records the branch word, keeps a time-dependent delay between the two digit streams, or computes a single observable may have different ranks. In particular the exponential lower bound does not obstruct a small certificate of survival or of termination.
