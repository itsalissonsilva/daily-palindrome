# A. An exact dual certificate for the masked additive score

[Earlier formulation](SINGULAR_196.md#5-a-correction-that-can-be-tested-at-every-width) · [Decimal verifier](masked_certificate.py) · [Composed automaton](masked_flow.py) · [Lean proof](../formal/Continuum/MaskedScore.lean)

**The unrestricted potential inequalities are infeasible.** I obtain a dual with twelve inputs of unit weight, and its vector sum is exactly twice the anchor. The proof uses the full event at each position, including the growth event on 7436 that was absent from the earlier dictionary.

## The score and the mask

Write \(Tn=n+\operatorname{rev}_{10}n\), \(p_i=d_i+d_{w-1-i}\) for digits numbered from the units position, and \(F(p(n))=p(Tn)\). A free row has all sums below ten, including the doubled center. Put \(\tau(n)=\inf\{j\ge0:p(T^jn)\text{ is free}\}\) and \(S_j=\{n:\tau(n)\ge j\}\). I write the score as a function of a positive integer because the decimal checks are simpler in this notation. It depends only on its row.

Let \(p_i+c_i=y_i+10c_{i+1}\), \(c_0=0\), \(g=c_w\). When \(g=1\), put \(y_w=1\). For each \(0\le i<\lfloor w/2\rfloor\), the event is
\[
 ([i=0],g,c_i,c_{w-i},h_i,p_i,c_{w-1-i}),\qquad
 h_i=\begin{cases}y_{w-i}&g=1,\\0&g=0.\end{cases}
\]
At \(i=\lfloor w/2\rfloor\) replace the last two fields by \((19,2)\) at even width or \((20+d_i,2)\) at odd width. Write \(\phi(n)\) for the event count vector and \(H(n)=v\cdot\phi(n)\) for a common signed weight table.

The proposed correction requires \(H(196)>0\), which can be normalized to one, and
\[
  H(n)\le0\quad(\tau(n)=3),\qquad
  H(n)\le H(Tn)\quad(n\in S_4).
  \tag{1}
\]
There is no constraint on \(\tau=0,1,2\). On the domain \(S_3\) define \(d(n)=\phi(n)-[n\in S_4]\phi(Tn)\). Then (1) requires \(v\cdot d(n)\le0\).

## The integer identity

Take
\[
\begin{aligned}
 C={}&\{196,887,1675,7436,\ 4983,8877,\ 14940,\ 16851,32712,54435\},\\
 D={}&\{16665,28772\}.
\end{aligned}
\]
Every member of \(C\) is in \(S_4\), and both members of \(D\) have \(\tau=3\). The certificate is
\[
 \boxed{\displaystyle\sum_{n\in C}\big(\phi(n)-\phi(Tn)\big)
         +\sum_{n\in D}\phi(n)=2\phi(196).}                 \tag{2}
\]
It follows that \(2H(196)\le0\). No closure or limit of cycles is needed. In particular the projection in the earlier note has distance zero and its residual weight vector is zero.

To check the masks, follow these chains. Every arrow before the indicated last entry in the first four rows is one of the ten comparisons. The last row has no comparison.

| Chain | Status at the last entry |
| :--- | :--- |
| \(196\to887\to1675\to7436\to13783\) | In \(S_3\) |
| \(4983\to8877\to16665\) | First free after three additions |
| \(14940\to19881\) | First free after three additions |
| \(16851\to32712\to54435\to107880\) | First free after four additions |
| \(28772\) | First free after three additions |

For example \(16665\to73326\to135663\to502194\) and \(28772\to56554\to102119\to1013320\). The first three rows of each of these two triples of additions have high sums, and the last is free. The sign constraints used in (2) are only those at 16665 and 28772.

After telescoping, (2) is equivalent to
\[
 \phi(4983)+\phi(14940)+\phi(16851)+\phi(28772)
 =\phi(196)+\phi(13783)+\phi(19881)+\phi(107880).             \tag{3}
\]
Here is a short verification of all seven fields. For these eight particular integers every addition is a stay. Suppress the two constant zeros \(g,h\), so an event is recorded as \(([i=0],c_i,c_{w-i},s,e)\). Use the following abbreviations only for this table.
\[
\begin{array}{lll}
 A_s=(1,0,0,s,1), & B=(1,0,0,1,0), & C'=(0,0,0,8,1),\\
 D_s=(0,0,1,s,1), & E_s=(0,1,1,s,2), & J=(0,0,1,29,2).
\end{array}
\]

| Left input | Its events | Right input | Its events |
| ---: | :--- | ---: | :--- |
| 4983 | \(A_7,D_{17},E_{19}\) | 196 | \(A_7,J\) |
| 14940 | \(B,C',J\) | 13783 | \(A_4,D_{11},E_{27}\) |
| 16851 | \(A_2,D_{11},E_{28}\) | 19881 | \(A_2,D_{17},E_{28}\) |
| 28772 | \(A_4,D_{15},E_{27}\) | 107880 | \(B,C',D_{15},E_{19}\) |

Each of the twelve displayed events occurs once on either side. Restoring the canceled comparisons in (2) gives 34 input events in 29 distinct coordinates. In particular \((1,1,0,1,1,13,0)\) occurs in the comparison chain through 7436. An arbitrary choice of weights at every other coordinate has no effect on (2).

## A weaker hypothesis already fails

I can replace the comparison in (1) by just
\[
 n\in S_4,\quad H(Tn)\le0\quad\Longrightarrow\quad H(n)\le H(Tn).
 \tag{4}
\]
The two additional finite computations are
\[
\begin{aligned}
 19881&\to38772\to66555\to122121,\\
 107880&\to196581\to382272\to654555\to1210011.
\end{aligned}
\]
The last entry in each chain is its first free row. Thus \(H(19881),H(196581)\le0\), and (4) gives \(H(107880)\le0\). Propagating backwards where the successor is nonpositive gives
\[
 H(4983)\le0,\quad H(28772)\le0,\quad
 H(14940)\le H(19881),\quad H(16851)\le H(107880).
\]
Equation (3) now gives \(H(196)+H(13783)\le0\). If \(H(196)>0\), (4) forces strict positivity through 13783, a contradiction.

In particular, for **any** choice \(0<\lambda(n)\le1\), the signed inequality \(H(Tn)\ge\lambda(n)H(n)\) on \(S_4\) implies (4). At a nonpositive successor divide by \(\lambda(n)\) to obtain \(H(n)\le H(Tn)/\lambda(n)\le H(Tn)\). The argument also covers masks of depth \(j=0,1,2\) with the analogous sign rule at \(\tau=j\) and conditional comparison on \(S_{j+1}\), since backward propagation gives the sign at \(\tau=3\).

Condition (4) still compares two negative scores. A rule that propagates only strict positivity need not compare them. The separate [event exchange](EVENT_HISTOGRAM.md) excludes even this weaker rule when positivity depends only on counts on \(S_{12}\). The identity here concerns the proposed signed correction class. It gives no palindrome or survival proof for 196.

## The full automaton and potentials

I composed three copies of the [folded arithmetic relation](SINGULAR_MODULES.md). Each copy starts by selecting a stay or growth, computes the low digit deterministically and guesses the high incoming bit subject to the high outgoing bit. At the end the two scans join, leaving exactly the ordinary carry sequence. The state of a noninitial copy is \((g,a,b,h)\) with the fields used in the event. There is no quotient of these states by an observable basis.

A graph vertex stores all three states, four flags indicating whether a high sum has occurred on each of \(p,Fp,F^2p,F^3p\), and the chosen final case, either \(\tau=3\) or \(\tau\ge4\). A high ordinary sum is at least 10. An odd center has the same property precisely when its digit is at least 5. Each input pair passes through the three copies. At the center each emitted tail, including all surplus pairs, is read in order by the next layer. The fourth flag is read from the last output. This gives the following acceptance conditions in chronological order.

| Flags | Edge coordinate vector \(d_e\) |
| :--- | :--- |
| \(1110\) | One unit for the first event |
| \(1111\) | One unit for the first event minus a unit for each second-layer event |

The physical end of the first layer can generate two events in the second layer. Their contributions are both included. All accepted ends return to the common start vertex \(o\). A first return to \(o\) is one accepted word. Removing vertices from which no such end is reachable leaves the following graph, counting parallel edges separately.

| Stage | Vertices | Edges |
| :--- | ---: | ---: |
| Reachable | 103,102 | 1,791,401 |
| Reachable and able to finish | 81,019 | 1,495,777 |

There are 1,114 distinct event coordinates in the edge weights. Any event outside this union makes zero contribution to every inequality and the anchor. The program generates the alphabet from the transition rules for all legal symbols. It has no orbit or previous dictionary filter.

Put \(a=\phi(196)\). With \(h(o)=0\) the potential problem is
\[
           v\cdot a=1,\qquad
           v\cdot d_e+h(i)-h(j)\le0\quad(e:i\to j).
\]
Summing around a return gives (1). Conversely, if all return walks have nonpositive weight then so does every cycle, since it can be repeated arbitrarily many times inside a return. Maximum path weights from \(o\) therefore provide finite potentials at every retained vertex. This proves equivalence at all widths.

Form a matrix \(B\) with one column per edge, containing its source minus destination incidence with the root omitted, followed by \(d_e\). Its 82,132 rows consist of 81,018 conservation coordinates and 1,114 event coordinates. The integral solution is
\[
      x\ge0,\qquad Bx=(0,2a).
\]
To reconstruct \(x\), read the unique accepting walk of each of the twelve inputs in (2) and add one to the multiplicity of every traversed edge. Exactly 32 edges have positive multiplicity. Summing the potential inequalities with these multiplicities cancels every potential and gives \(2\le0\). The solution places zero on every other edge of the full graph.

For discovery I tried a direct numerical optimization on the entire matrix. It reached its time limit. A faster way to find a sparse dual was to start with edges on short accepted words. Write \(f(i)\) and \(b(i)\) for the directed distances from and to \(o\). I prioritized edges by \(f(i)+1+b(j)\) and solved \(Bx=(0,Ma)\) with nonnegative integer multiplicities, \(M\ge1\), minimizing \(M+\sum_e x_e\) within the current set. A bound of three on that distance sufficed. This does not limit the length of a walk assembled from those edges. The program then verified the zero extension on the full matrix. A negative search result on a smaller support would have been inconclusive. The exact positive identity on the full system settles feasibility, with no need for an optimality claim.

## Verification

From the repository root run the following commands.

~~~text
python -B -m research.masked_certificate
python -B -m research.masked_flow
python -B -m research.masked_flow --find
~~~

The first uses the standard library and ordinary decimal addition. The second rebuilds the composed graph and checks every equation with integral arithmetic. The last also asks SciPy to rediscover a dual and checks the resulting multiplicities, so the solver can return a different valid witness. Graph construction and discovery require NumPy and SciPy.

From the `formal` directory run `lake build Continuum`. The [Lean proof](../formal/Continuum/MaskedScore.lean) checks (3) by permutation of the computed events, passes to arbitrary additive scores and proves the obstruction under (4) in a linearly ordered additive group. It computes the required decimal masks directly from the project's definitions. Its proof does not depend on the graph counts, the solver or Python.
