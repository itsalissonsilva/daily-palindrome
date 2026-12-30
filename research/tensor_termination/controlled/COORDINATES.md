# When a cyclic action admits a finite-state coordinate

[Classification](REPORT.md) · [Fixed-width scans](SCANS.md) · [Checks](verify.py)

Let $g$ be a finite-state automorphism of the rooted tree of words on $q$ letters. A level is a fixed word length $L$, with the first letter nearest the root. I want to decide termination for regular guards and moves $x\mapsto g^c(x)$ with finitely many signed constants $c$. The total exponent can be arbitrarily large. If I can number each cycle of $g$ in a way readable by finite automata, the controller becomes a bounded translation on that numbering.

## 1. An effective sufficient condition on arbitrary levels

Write $h|_u$ for the section defined by $h(uy)=h(u)(h|_u)(y)$. Products act right to left. For any word $u$ let $\ell(u)$ be its period under $g$. Form
$$
\mathcal P(g)=\left\{\left((g^s)|_u,(g^{\ell(u)})|_u\right):0\le s<\ell(u)\right\},
$$
taking the union over all $u$, including the empty word. The second projection is the orbit-signalizer of [Bondarenko, Bondarenko, Sidki and Zapata](https://arxiv.org/abs/1011.2227). The first projection remembers what happens before the return.

**Theorem 1.** If $\mathcal P(g)$ is finite, reachability, labeled returns, weak and strong termination are synchronized at fixed width, uniformly over all widths. A finite closed table of these pairs is an effective certificate. The conclusion allows any regular set of inputs and immutable equal-width parameters. It holds even when the level consists of many cycles of different sizes.

**Construction.** Start with $(A,H)=(1,g)$. At the next letter $d$ of the input let $b$ be the period of $d$ under the root permutation of $H$. Provide an exponent digit $z$ with $0\le z<b$. Output the letter $(AH^z)(d)$ and move to
$$
A'=(AH^z)|_d,\qquad H'=(H^b)|_d .
$$
Indeed $\ell(ud)=\ell(u)b$. If the exponent so far is $s$ modulo $\ell(u)$, the unread action for exponent $s+\ell(u)v$ is $AH^v$. Writing $v=z+bv'$ gives exactly the transition and new pair. This also proves that starting at the initial pair and closing under all these rules enumerates precisely $\mathcal P(g)$. Equality of the finite-state actions is decidable by comparing outputs on the reachable product states. Thus a terminating enumeration supplies the certificate. No general halting guarantee for the enumeration is assumed.

The exponent is written in mixed radix, low digit first. The sequence of bases $b$ depends on the input word alone since $H'$ is independent of $z$. Its product equals the length of that word's orbit. The construction gives an effective synchronous graph for every power from zero up to one less than the orbit length. Projecting out the exponent gives orbit equivalence. Choose the lexicographically first representative of each orbit by excluding words with a smaller equivalent word. This is a regular test by projection and complementation.

Now each physical word has a unique representation by a representative, its base sequence and an exponent word. Guards pull back regularly. The first two tracks never change, and every move adds a constant cyclically to the mixed-radix position. To apply the [scan proof](SCANS.md), replace the two ordered children of a level by the $b$ ordered children $0,\ldots,b-1$ prescribed at that level. The base is an immutable track, so it is common to all children, even if $b=1$. The same finite table computes the ordered product and a fixed jump still uses a constant number of cyclic successors or predecessors. Projecting the coordinates back gives the claimed relations.

**Finite extensions.** Suppose every allowed action $f$ has a supplied table
$$
f h_i=h_j g^{c(f,i)}
$$
for finitely many synchronous invertible $h_i$ including $h_0=1$. This is the usual finite coset calculation when the cyclic subgroup has finite index. Keep $i$ in the control and represent the physical word as $h_i(x)$ starting at $i=0$. A step changes $i$ to $j$ and acts on $x$ by the displayed bounded power. Translate the guards by $h_i$. Every physical run lifts step by step, and projection gives a real run even if representations are redundant. Relations for finite endpoints project regularly. This proves the same decision result under this checkable hypothesis.

## 2. What contraction has to control

The following are separate sufficient tests.

* If the number of nonidentity sections of $g$ on each level is bounded by $B$, a partial power up to a period multiplies at most $B$ nonidentity sections. It visits distinct level words. The factors come from a finite set, proving finiteness of the pair table.
* Suppose a proper subadditive length on a section-closed monoid containing $g$ satisfies $\|h|_d\|\le\alpha\|h\|+C$ with $0\le\alpha<1$. If $q\alpha\le1$, a level-$j$ section of any power from zero to $q^j$ has length at most $\|g\|+C/(1-\alpha)$, using $\|1\|=0$. Thus the table closes.
* For any $\alpha<1$ in that inequality it suffices that the second projection be finite. Indeed $\|A'\|\le\alpha\|A\|+\alpha(q-1)\max_H\|H\|+C$ by the transition rule. This bounds every partial return as well. Properness means finite balls. Closure of the table itself is verifiable without trusting a proposed length inequality.

For a level-transitive $g$, the second test can be sharpened to a characterization of the **coordinate**, independent of the particular length used.

**Theorem 2.** Assume $g$ acts transitively on every level. Then the following are equivalent.

1. $\mathcal P(g)$ is finite.
2. The relation $y=g^t(x)$ on equal-length words, with $t$ read in base $q$ low digit first, is synchronized uniformly in $L$.
3. The single coordinate $\phi_L(t)=g^t(0^L)$ has a synchronized graph uniformly in $L$.

Here every base in the construction is $q$. This proves $1\Rightarrow2\Rightarrow3$. For $3\Rightarrow2$ use the inverse of the bijection $\phi_L$, addition modulo $q^L$, and $\phi_L$ again. For $2\Rightarrow1$ take the continuation language of the synchronized graph after reading $u$, the low exponent $s$ and the forced output prefix $g^s(u)$. That language is the graph of $(y,v)\mapsto AH^v(y)$ on all equal remaining lengths. Exponent zero recovers $A$ and exponent one recovers $AH$ on every positive length, hence $H$ by invertibility. Distinct pairs therefore give distinct continuations. A finite automaton has only finitely many.

The equivalence is consistent with the finite-state conjugacy results for contracting actions with finite orbit-signalizer in the [published conjugacy paper](https://ems.press/journals/ggd/articles/11967). Here the explicit coordinate is used to transfer a guarded controller to a scan.

## 3. A family with an exact threshold

Suppose the root permutation is a $q$-cycle and $g|_d=g^{s_d}$ for integers $s_d$. Put $S=\sum_d s_d$. These recursions can also be defined level by level, since the actions used on the right are on shorter words. For background on cyclic and abelian state-closed groups see [Brunner and Sidki](https://arxiv.org/abs/0906.3450).

One complete lap gives $(g^q)|_d=g^S$. Transitivity at every level holds exactly when $\gcd(S,q)=1$. At level two we need a full cycle of $g^S$ on the next letter. Conversely if $g$ has a single cycle of length $q^j$ on level $j$, so does $g^S$ when $S$ is coprime to $q$, proving the induction.

Under this coprimality assumption the group is infinite cyclic. At depth $j$ every full return has section $H=g^{S^j}$. Hence a synchronized coordinate exists **exactly when $|S|=1$**. Necessity follows from Theorem 2. For sufficiency divide an arbitrary signed exponent $m$ by $q$ with remainder in $[0,q)$. The section exponent is $S\lfloor m/q\rfloor$ plus a bounded sum from the remaining partial lap, so the contraction factor for exponent length is $|S|/q$ with an additive constant. Equivalently the action is finite-state in this case and the pair table closes.

The same estimate gives ordinary contraction of this cyclic group for $|S|<q$. If $|S|>q$, a section after $j$ letters of $g^m$ has exponent $(S/q)^j m$ up to error at most $C\sum_{i<j}(|S|/q)^i$. Choose $|m|>C/(|S|/q-1)$ to force growth at every depth. Equality $|S|=q$ is excluded by coprimality.

For example in radix three take root addition by one, with sections $1,1,g^2$. The cyclic group contracts and has linear word growth. The full returns $g^{2^j}$ exclude a synchronized power coordinate. This leaves decidability of arbitrary guarded scans for that generator open here. In radix two, in this transitive cyclic-section family, contraction already forces $S=1$ or $-1$.

The [replay](verify.py) checks positive and negative carries, the mixed-radix construction on an action with multiple orbits and the growing return exponents in the ternary example. Finite samples do not establish the equivalences above.
