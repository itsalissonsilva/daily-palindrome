# Binary automatic certificates for the shortcut map

Let $p$ be an odd prime for which 2 generates the units modulo $p^2$. This includes 3 and 5. I use
$$T(n)=n/2\quad(n\text{ even}),\qquad T(n)=(pn+1)/2\quad(n\text{ odd})$$
on positive integers. A certificate is a nonempty set $S$ with $T(S)\subseteq S$ and $1\notin S$. Binary automatic means that a finite automaton decides membership from the canonical binary expansion. Either reading direction gives the same class by reversal of regular languages.

**Theorem.** Every binary automatic certificate has natural density zero. There is a bound depending only on the certificate and $p$ on the number of odd steps before any of its members enters a cycle. In particular a seed admits a binary automatic certificate exactly when it eventually enters a cycle avoiding 1 along a path that also avoids 1.

The converse uses the finite path and cycle. The theorem does not decide which seeds reach a cycle or whether any escape. The [earlier period test](../../collatz/notes.md) rules out infinite eventually periodic certificates for these primes. Here the sets can be automatic without any eventual period.

## Proof

I call an integer a unit when $p$ does not divide it. All images of units are units. Write $f$ for the indicator of the units in $S$, assigning value zero at 0. It is binary automatic since testing divisibility by $p$ takes finitely many states. For all $n>0$,
$$f(n)\le f(T(n)).$$

### 1. Logarithmic means stabilize on prime power lifts

For a bounded sequence $g$, write
$$L(g)=\lim_{X\to\infty}\frac{1}{\log X}\sum_{1\le n\le X}\frac{g(n)}n$$
whenever this exists. For $s\ge1$ put $m=p^s$ and
$$F_s(r)=mL(f(n)\mathbf1_{n\equiv r\bmod m}).$$
I will prove these limits exist and $F_{s+1}(r+jm)=F_s(r)$ for all sufficiently large $s$ and every lift $0\le j<p$.

Take a deterministic automaton for $f$ reading from the high end. Pair its state with a residue modulo $m$. A fair random bit $e$ updates the second coordinate by $x\mapsto2x+e$. Restrict to states reachable after reading a canonical nonempty word. Every closed strongly connected component of this product projects onto a closed strongly connected component of the original automaton.

For each state $q$ in a closed component of the original automaton, choose two words of the same positive length $h$ returning $q$ to itself. Take either first bit, return to $q$ along a path in the component and repeat each loop to reach a common length. The words have distinct values $u,v$ because their first bits differ. They act on residues by $x\mapsto2^h x+u$ and $x\mapsto2^h x+v$. These are permutations at every level, so a forward power realizes the inverse of the second permutation while returning to $q$. Following that inverse by the first word realizes translation by $u-v$.

Choose $s$ greater than all the finitely many valuations $v_p(u-v)$. For any vertex $(q,x)$ in a closed component $C$ at level $s$, take one reachable lift at level $s+1$. Powers of the translation above realize every multiple of $p^s$ modulo $p^{s+1}$. Hence all $p$ lifts of this vertex are reachable and communicate with each other. Paths downstairs lift from every starting lift. Thus the full preimage of $C$ is one closed strongly connected component. Every closed component upstairs projects onto such a $C$.

Each bit permutes the fibre over its source onto the fibre over its destination because multiplication by 2 is invertible modulo $p$. Splitting each stationary mass on $C$ into $p$ equal shares therefore gives the unique stationary distribution on its preimage. Starting from any fixed binary prefix, the probabilities of absorption into these paired components agree by projection.

For clarity about the averaging, a number of length $\ell$ has weight $1/n=2^{-\ell}/(n/2^\ell)$. On the interval $[1/2,1]$ approximate the reciprocal uniformly by constants on intervals determined by a fixed number of leading bits. Conditional on such a prefix the remaining bits are fair, so averaging the resulting finite Markov chain over lengths gives its mixture of stationary distributions with the absorption probabilities just described. This Cesàro convergence holds also for periodic components. A partial final length contributes a bounded sum before normalization. Taking the uniform approximation error to zero proves existence of the logarithmic means and the stated lift identity, since the factor $p$ in $F_{s+1}$ cancels the $p$ equal shares.

The same argument gives a useful consequence for any binary automatic set. If its logarithmic density is zero, no reachable closed component can have an accepting state, since such a component contributes positively to the average over lengths. The probability of remaining outside the closed components tends to zero. Hence the accepted fraction among words of each length tends to zero, which also gives natural density zero by summing lengths.

### 2. Forward closure gives equality almost everywhere on units

Fix $s$ after stabilization. Within the class $n\equiv r\bmod m$ the even inputs give exactly the outputs in the class $r/2\bmod m$, apart from finite endpoints. The odd inputs give exactly one class modulo $pm$, represented by $(pr+1)/2$ using the modular inverse of 2 modulo $pm$. Indeed odd inputs vary by $2m$ and their images vary by $pm$. In the harmonic sum each branch contributes half its conditional output mean. On the odd branch $1/n=p/(2T(n)-1)$ differs from $p/(2T(n))$ by a summable error, and a fixed scaling of the cutoff has no effect. The lift identity now gives
$$F_s(r)\le\tfrac12 F_s(r/2)+\tfrac12 F_s((pr+1)/2).$$

Both arguments are units when $r$ is. At a maximizing unit residue both successors must attain the same maximum. The even successor alone visits all units since 2 generates the units modulo every $p^s$. Indeed its order modulo $p$ is $p-1$ and $v_p(2^{p-1}-1)=1$ by the hypothesis modulo $p^2$. The binomial expansion increases the latter valuation by one at each raising to $p$. Thus $F_s$ is constant on units and the inequality is an equality there.

The nonnegative difference $f(T(n))-f(n)$ restricted to units has logarithmic mean zero. It is binary automatic, since multiplication by a fixed integer with addition uses a finite carry read from the low end, and division by two discards the low bit. By the preceding observation the difference vanishes outside a set of natural density zero. I write $\simeq$ for equality up to this exception. This relation survives restriction to any fixed positive-slope integer arithmetic progression.

### 3. Descent in the second radix

The $p$-kernel consists of sequences $f(p^k n+r)$ for $0\le r<p^k$. I show that only finitely many occur up to $\simeq$. For $k\ge1$, offsets divisible by $p$ give the zero sequence. For a unit offset and $k\ge2$, put $Y=p^k n+r$. Choose $1\le t\le 2(p-1)$ with
$$2^t r\equiv1\pmod p,\qquad 2^t r\not\equiv1\pmod{p^2}.$$
Take the first positive solution modulo $p$ or add $p-1$ if necessary. Both cannot give 1 modulo $p^2$. Then $Z=(2^tY-1)/p$ is a positive odd unit. Its first step gives $2^{t-1}Y$ and the next $t-1$ halvings give $Y$. All these inputs are units and each is an affine progression in $n$, so $f(Y)\simeq f(Z)$.

Repeat $k-1$ times. At the intermediate stage $Y=p^j 2^E n+R$ the constant satisfies $0<R<p^j 2^E$ and remains a unit. The same choice applies while $j\ge2$. The result has the form
$$f(p^k n+r)\simeq f(p(2^E n+d)+u),\qquad 0\le d<2^E,\quad 1\le u<p.$$
These sequences lie in the finite binary kernels of the $p-1$ fixed binary automatic sequences $n\mapsto f(pn+u)$. Finiteness follows directly by appending a binary suffix to a high-end automaton and recording its induced output function on the finite state set. Include the initial sequence for $k=0$. This proves asymptotic $p$-automaticity.

I now use [Konieczny, Theorem B](https://arxiv.org/pdf/2209.09588). A sequence automatic in one base and asymptotically automatic in a multiplicatively independent base agrees outside a set of natural density zero with a periodic sequence. Thus $f\simeq g$ for a periodic binary-valued $g$.

### 4. A periodic representative cannot contain any unit

Take a period of $g$ divisible by $p$. We have $g=0$ on multiples of $p$ and $g(n)=g(T(n))$ on units. These equalities first hold almost everywhere by the preceding steps, then everywhere on the indicated domains since any violation repeats with twice the period. In particular $g(2n)=g(n)$ for all positive $n$, so the odd part $m$ of its period is again a period by doubling both arguments enough times.

If $g$ is nonzero, its accepting residues contain **all** units. To see this, write $m=p^s c$ with $p\nmid c$. On odd moduli both branches are available on each class by taking representatives of either parity. Modulo $c$, the even and odd branches generate a transitive group of permutations. Indeed doubling is the inverse of the even branch, and doubling after the odd branch gives $x\mapsto px+1$. Conjugating this by doubling gives $x\mapsto px+2$, and composing with the inverse of the first gives translation by one. Each inverse is a forward power. Modulo $p^s$, applying the odd branch $s$ times erases the input and gives a fixed unit, since the initial coefficient is $(p/2)^s$. Follow by enough even steps to reach any prescribed unit modulo $p^s$. This fixed suffix is a permutation modulo $c$, so first use a prefix steering the $c$ component to the desired preimage. All intermediate residues remain units.

To exclude this possibility, start at $y=1$ and repeatedly choose a large positive $t$ with $2^t y\equiv1\bmod p$ and $2^t y\not\equiv1\bmod p^2$. Such choices repeat modulo $p(p-1)$. Replace $y$ by $(2^t y-1)/p$, choosing it larger than $y$. Every term is a unit reaching 1. Modulo one, the logarithms to base 2 move by $-\log_2 p$ plus an error tending to zero. They visit every open interval. Indeed for an irrational rotation a sufficiently long finite segment forms an arbitrarily fine net of the circle, uniformly in the starting point by translation. The errors on any fixed number of consecutive late steps sum to arbitrarily little. Thus every canonical binary prefix extends to a unit reaching 1.

A binary regular set meeting every canonical prefix has positive lower density. From each reachable state one can complete to acceptance in at most the number of states, say $D$. The $2^{k-1}$ length-$k$ prefixes give distinct completions below $2^{k+D}$, bounding the lower density away from zero by comparison with adjacent powers of two. Apply this to the regular set of units outside $S$. The inverse sequence lies in it, whereas $f\simeq g$ with $g=1$ on all units would give density zero. This contradiction forces $g=0$.

Hence the units in $S$ have density zero. Every positive start has an odd step after stripping its initial factors of two, and that step lands on a unit. For each fixed number of initial halvings the preimage of a density-zero set under this affine branch has density zero. Starts with at least $j$ initial halvings have density $2^{-j}$. Letting $j$ grow proves that $S$ itself has density zero.

### 5. A uniform bound on odd steps

The prefix argument gives a binary prefix with no extensions in $S$. Its interior corresponds to an open interval of logarithms modulo one. Consecutive odd inputs $x,x'$ satisfy $x'=(px+1)/2^t$, so their logarithms advance by $\log_2 p+\log_2(1+1/(px))$ modulo one. Choose a finite rotation segment fine enough to enter the middle of the missing interval from every starting point. Then choose a threshold large enough that the accumulated errors over that segment stay below the margin whenever all its odd inputs exceed the threshold. Every segment in $S$ of that fixed length therefore contains a small odd input. Only finitely many such inputs exist. A repetition occurs in a uniformly bounded number of segments, proving eventual cycling and the asserted bound. The number of even steps need not be bounded.

This proof uses exact binary automaticity in applying Theorem B. It does not exclude all finite-state descriptions in other encodings or all languages with unbounded memory. I make no priority claim.

## Certificates with arbitrarily many odd predecessors

For $p=5$, let $o(n)$ remove all factors of two, $U(x)=o(5x+1)$ on odd inputs, and $C=\{13,33,83\}$. The odd steps permute $C$ cyclically. Put
$$S_D=\{n>0:U^D(o(n))\in C\},\qquad D=0,1,2,\dots.$$
Since $U(C)=C$, the sets are nested. Halving preserves the odd part, and an odd step sends a member of $S_D$ into $S_{D-1}$ for $D>0$, or back into $S_0$ when $D=0$. The odd orbit of 1 alternates between 1 and 3, so all these sets avoid 1. Each contains infinitely many elements and the earlier period test excludes eventual periodicity. Even $S_1$ contains infinitely many odd inputs, for instance $(13\cdot2^{4j+1}-1)/5$ for $j\ge0$.

A low-end binary automaton can strip the first zeroes and stream the remaining word through multiplication by 5 with initial carry 1. The emitted bit and new carry are the remainder and quotient of $5e+c$ by 2. Each stage ignores zeroes before its first 1 and then has carry at most 4. After $D$ stages, strip initial zeroes once more and test the remaining word against the three reversed binary words of $C$. At the end of input each stage needs at most three additional zero bits after its predecessor finishes, so at most $3D$ flush bits suffice. This construction proves automaticity for every fixed $D$.

**Count.** Put $L=\log_2 N$. For $D\ge1$,
$$
|S_D\cap[1,N]|=\frac{3 L^{D+1}}{4\cdot5^{D-1}(D+1)!}+O_D(L^D).
$$
For $D=0$ the count is $3L+O(1)$.

To prove this, take $x_0\in C$ and choose inverse steps $x_i=(2^{t_i}x_{i-1}-1)/5$ for $1\le i\le D$, with $t_i\ge1$. Require integrality throughout and $5\nmid x_i$ for $i<D$. Each resulting $n=2^u x_D$, $u\ge0$, occurs once, since the forward odd orbit fixes all exponents and the final target at depth $D$. For a given unit parent, admissible exponents for an intermediate inverse have fraction $1/5$ in a full period of length 20. There are five solutions to the integrality congruence and one of them makes the result divisible by 5. At the last step the fraction is $1/4$.

The whole test is periodic in each $t_i$ with common period $4\cdot5^{D-1}$, since 2 raised to this exponent is 1 modulo $5^D$ and each inverse consumes one factor of 5 of precision. Among complete residue vectors the resulting fraction is $1/(4\cdot5^{D-1})$ by successively counting choices. Also $\log_2 n=u+\sum_i t_i+O_D(1)$, since at each inverse the relative correction from subtracting 1 is between $1/2$ and 1. The integer simplex $u+\sum_i t_i\le L$ contains $L^{D+1}/(D+1)!+O_D(L^D)$ points. Restricting the $t_i$ to any fixed residue vector divides the leading coefficient by the period to power $D$, by tiling with boxes of this fixed side length and bounding the boundary by $O_D(L^D)$ boxes. A bounded shift of $L$ has the same error order. Summing over the three targets gives the formula.

**Consequence for arbitrary binary certificates.** The proof in Section 5 bounds the number of visited cycles as well as the number $D$ of odd steps to reach them, because each visited cycle meets the finite set of small odd inputs. The same inverse description, with $p$ in place of 5 and finitely many possible odd targets, gives $O_S((1+\log N)^{D+1})$ members up to $N$. Thus these examples attain every positive integral exponent of logarithmic growth. There can be no single binary automatic certificate containing all $S_D$.

## Exact checks and sources

[The program](main.py) tests $S_D\subseteq S_{D+1}$ on all odd words by searching the finite product of the two streaming automata. It fixes the low bit to 1 and tests acceptance on each transition ending with a 1, including transitions to previously visited states. This handles canonical endings without imposing a length ceiling. Initial zeroes leave each machine at its start state. The separate direct arithmetic check uses starts 1 through 8,192. [The saved output](results.json) records the full counts and the new odd starts at each depth.

| Depth | Reachable pairs | Transitions checked | Accepted through 8,192 | Leading coefficient |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 79 | 159 | 25 | 3 |
| 1 | 385 | 771 | 51 | 3/8 |
| 2 | 1,929 | 3,859 | 62 | 1/40 |
| 3 | 9,649 | 19,299 | 72 | 1/800 |

Removing 83 from the control cycle produces the expected failure at 33. The exponent check enumerates 10,000 admissible vectors per target at depth three in the full period box. The independent kernel test checks all unit offsets through $k=4$ for $p=3,5$, replaying the affine descent at four inputs per offset. These tests do not verify the limiting arguments. Run the following from this directory to compare all stored bytes.

~~~text
python -B main.py --check
~~~

**Prior work.** [Stérin's thesis](https://mural.maynoothuniversity.ie/id/eprint/19476/1/Tristan%20Sterin%20thesis.pdf) discusses regular expressions for ancestors at a fixed number of odd steps in the classical map. Two online manuscripts substantially overlap the obstruction above. [Paper 64, version 2](https://rstation.ai/problems/collatz/papers/64/v2) treats sets closed in both directions for the same prime condition in Theorem 13, the leading-digit argument in Proposition 14 and binary forward invariants for the classical multipliers in Corollary 21. [Paper 66, version 2, Section 6](https://rstation.ai/problems/collatz/papers/66/v2) reports a computer-assisted proof for $5x+1$ that every binary automatic set of positive upper density meets the basin of 1. This implies the density-zero conclusion here for $p=5$. I have not independently verified that manuscript's computation. My proof assumes forward closure, uses the stationary distributions and [Konieczny's asymptotic theorem](https://arxiv.org/abs/2209.09588), and gives a uniform bound on the odd steps for each certificate. I make no claim of novelty.
