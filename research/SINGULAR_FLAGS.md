# Singular subspaces and a four-level candidate for 196

[Previous investigations](FIVE_INVESTIGATIONS.md) · [Candidate and exact replay](singular_flags.py) · [Products of commutators](double_commutators.py)

I constructed a nonnegative matrix score with singular letter matrices that imposes the joint insertions, distinguishes the time-19 and time-30 exchanges and separates the first two order-two representatives at time 40. It is positive at 196 and through the first sixty additions. **The implication from time 60 to time 61 fails.** There is an obstruction to the entire class of products used here, even with arbitrary dimensions inside the four levels. It leaves open the survival of 196.

The time of this failure can be identified without computing a long string of unmodified inputs looking for a palindrome. The proof uses different rows which would have to contribute the same positive terms in the matrix product. I give separate algebraic restrictions for representations that allow cancellation.

## What must propagate

Write \(w=(s_1,\ldots,s_m,e)\) for the sums of opposite decimal digits, from outside to inside. The end \(e\) is 19 at even width or \(20+d\) for a central digit \(d\). The first sum is positive when there is a pair, and a lone end must represent a positive digit. Put \(F(w)\) equal to the folded row after reverse and add. A row is free when the pair sums and any doubled central digit are all below ten. I write \(\tau\) for its first free input time, and \(S_h=\{\tau\ge h\}\).

For \(H(w)=\ell M_{s_1}\cdots M_{s_m}b_e\) I seek the implication
\[
 H(w)>0\quad\Longrightarrow\quad w\in S_1,\qquad H(Fw)>0
\]
with \(H(7,29)>0\). Induction requires positivity on every actual iterate and nonpositivity on every eventually free input. In the nonvanishing version the two tests are \(H\ne0\) and \(H=0\), respectively. These versions coincide for my nonnegative candidate. The [decimal criterion](../formal/Continuum/Settlement.lean) explains why propagation would prove avoidance of positive-time palindromes.

## Two invariant subspaces imposed by the arithmetic

I use the column convention for the insertion calculation. At time 13 take
\[
 A=M_2,\quad B=M_1,\quad u=\ell A,\quad v=M_6M_{14}b_{28},\quad x=Av,
 \qquad \Gamma=\{A,BA,B^2A\}.
\]
The true word has \(ux\ne0\). The [binary carry formula](MONOID_INSERTIONS.md) gives \(\tau=6\) after every nonempty concatenation of these three blocks between the first two sums. Deleting the second 2 also gives \(\tau=6\). Thus a nonvanishing witness must have
\[
 uv=0,\qquad H_0=\operatorname{span}\{R x:R\in\Gamma^+\}\subseteq\ker u,
 \qquad K=H_0+\langle x\rangle .
\]
Every block carries \(K\) into \(H_0\). For \(D=AK\), put \(D_j=\sum_{a=0}^j B^a D\) and \(r_j=\dim D_j-\dim D_{j-1}\) for \(j\ge1\). Removing the first block gives \(H_0=D_2\), hence
\[
                  \dim(K\cap\ker A)=1+r_1+r_2 .
\]
The increments are nonincreasing because \(B\) maps one successive quotient onto the next. If \(\dim\ker A\le2\), then \(r_3=0\) and \(H_0\) is invariant under both **individual** letters. The induced action on the corresponding quotient satisfies \(\bar A^2\bar v=0\) and \(\bar A\bar v\ne0\). The [insertion module proof](INSERTION_MODULE.md) gives a sharp five-dimensional local example in which joint invariance fails at nullity three. A compressed model must respect this distinction.

For the other constraint I use row vectors. Put \(r(s)=s-9[s\ge10]\) and let \(U_j\) be spanned by prefix rows starting with a high sum, with adjacent reduced sums adding to at most nine, and ending at reduced value at most \(j\). Then
\[
 U_j M_s\subseteq U_{r(s)}\quad(j+r(s)\le9).
\]
In particular \(U_0\) is invariant under every \(M_sM_0\). The [proof using separated inputs](BASIN_SUBSPACES.md) gives
\[
           \dim U_0\ge2,\qquad
           \dim(\operatorname{row} M_0/U_0)\ge2
\]
for nonvanishing support, with the second bound rising to five for equality under killed pullback. Thus zero is a reset in the carry calculation but its matrix must have rank at least four, or seven under equality. These are spatial constraints. Neither quotient alone implies propagation under \(F\).

## Commutators in the actual contexts

Two exchanges at times 30 and 95 need care. The second row is reached only by changing representatives three times. For any matrix score I can require a strict preference at time 30 and then allow either a reversal at time 95 or a strict separation at a substitution which prevents the argument from reaching 95. In fact a change from \(AB\,T\,BA\) to \(BA\,T\,AB\), with prefix and suffix products \(P,Q\), has difference
\[
                 P\big([A,B]\,TBA-BA\,T[A,B]\big)Q.
\]
This identity holds for raw sums and for the corresponding legal event products. The [transport criterion](COMMUTATOR_TRANSPORT.md) gives the exact finite disjunction and two possible realizations. I impose the first separation at time 40. I do not assume that the substitute itself eventually becomes free.

There is also a restriction on a product of **two** commutators requiring no change of representatives. At time 10 the folded word is \((2,15,3,2,19)\). Interchanging the final two letters, the first two, or both gives first free times 3, 1 and 1. Consequently for a raw nonvanishing witness
\[
     \ell [M_2,M_{15}][M_3,M_2]b_{19}
                 =H(2,15,3,2,19)\ne0 .
\]
The same \(M_2\) constrained by the insertion calculation occurs in both factors.

Let \(\mathcal C\) be the two-sided commutator ideal of the unital algebra on the ordinary sums acting on column space \(V\). Put \(N=\{v:\mathcal C v=0\}\). Both \(N\) and \(\mathcal C V\) are invariant. I get the stronger condition
\[
        \boxed{\dim\big(\mathcal C V/(\mathcal C V\cap N)\big)\ge3.}
\]
To see this, read the following three lines in order, interpreting each word as its matrix product. For the right columns absorb the end into the boundary vector.

| Time | Left word | Left alternative | Right word with end | Right alternative with end |
| :--- | :--- | :--- | :--- | :--- |
| 19 | 6,10,4 | 6,4,10 | 4,6,22 | 6,4,22 |
| 11 | 5,10 | 10,5 | 7,4,19 | 4,7,19 |
| 29 | 13,9,10,2 | 10,2,13,9 | 4,14,14,25 | 14,4,14,25 |

Take \(p_i\) to be the difference of the two left products with boundary \(\ell\) and \(q_j\) the difference of the right columns. Each left difference belongs to \(\ell\mathcal C\) and each right difference to \(\mathcal C V\). In the matrix \(p_i q_j\) every term strictly above the diagonal is zero. On the diagonal the true word is the only nonzero term. The [integer verifier](double_commutators.py) checks all 21 required zero terms by direct addition, with latest free time 31. Thus the \(q_j\) are independent even modulo \(N\). In particular \(\mathcal C^2\ne0\), regardless of whether the entries have signs. This argument requires zero values on the terminating controls.

## Construction with a flag of invariant subspaces

To let two commutators contribute, I first allowed two changes of level and then three. At level \(j\) a coordinate records \(j\) individual marked sums separated by \(j+1\) gaps. Each gap stores the counts of the nineteen letters clipped at four. I chose four so that the run lengths through three are exact and the next count has its own absorbing value. A gap is initially empty. For each incoming letter \(s\) the matrix \(M_s\) adds two possible transitions, each of weight one.

* Stay at this level and increment the clipped count of \(s\) in the current gap.
* If the budget permits it, mark \(s\), freeze the gap and start an empty one at the next level.

The initial row selects the empty gap at level zero. The row spaces supported on levels \(j,j+1,\ldots,k\) are invariant, for \(k\) allowed marks. The diagonal actions commute on each level since they increment counts. Each letter matrix is singular, since on the last level counts three and four of that letter have the same image. A commutator raises the level at least once. For example, marking \(s\) before counting \(t\) is distinguishable from counting \(t\) before marking \(s\). Thus a prefix can select where an exchange is visible and a suffix can decide its contribution.

For the end \(e\) let \(R_k(w)\) consist of the records produced by every choice of at most \(k\) marks, including the end. The product counts the ways of producing each record. I use a diagonal projection on the final coordinates. Set
\[
  B=\{w:\tau(w)<26\}\cup\{\widetilde w_{40}\},\qquad
  Z_k=\bigcup_{v\in B} R_k(v).
\]
Here \(\widetilde w_{40}=(4,6,12,4,8,6,9,9,6,3,19)\) is the first substituted row. The choice of 26 includes the finite controls through delay 25. It is a choice of boundary conditions. The matrix obstruction below is independent of this choice. The end column is zero on \(Z_k\) and one elsewhere. The candidate accepts precisely when
\[
                       R_k(w)\setminus Z_k\ne\varnothing .
\]
For these transition tables this retains every coordinate allowed by the imposed zeros under a nonnegative readout. A nonnegative coordinate used by a rejected word must have zero weight. The rule includes **all** joint insertions by the carry proof, including arbitrarily long blocks. For \(k=3\) the actual time-19 and time-30 words have positive scores, and their respective exchanges score zero. The time-40 word is positive and its substitute scores zero. Thus the three differences appear with strict signs in their actual contexts.

This is a finite matrix construction. For a record without saturation, the complete set of representatives is obtained by permuting each gap. For a saturated count the corresponding letter can occur any number of times at least four. To decide whether such a record has a representative first free before input 26, one may check for a free input at each \(0\le j<26\). Compose \(j\) folded scans, require every emitted sum of the last row to be low, and intersect with the automaton of the record. In this intersection a gap counter records the remaining required occurrences and allows further copies only for saturated letters. Reachability is finite. The [code](singular_flags.py) supplies this construction on demand. I did not materialize the full matrix tables. The positive paths and the obstruction below need only small unsaturated records or explicit controls.

More generally one can solve for the largest invariant among nonnegative readouts of these tables by repeatedly enlarging \(Z\). Start with the records of the free words, together with any additional required zeros. Add all the records of each \(w\) with \(R_k(Fw)\subseteq Z\). At every stage any valid readout must vanish on the added coordinates. The finite increasing chain stabilizes and its complement obeys the implication by construction. If all the seed records disappear there is no certificate in the class. The short argument below proves this outcome without constructing that full chain.

## Why four levels fail

The following argument works for **any** block upper triangular real representation with \(k+1\) levels, whose diagonal letter actions commute separately on each level. Assume that the contributions from the individual level paths are nonnegative. Entrywise nonnegative matrices with nonnegative boundaries suffice. The diagonal blocks may be arbitrarily large, and I do not require clipping or a particular table.

On a positive word choose a strictly positive term in the expansion over level paths. There are at most \(k\) positions at which the level increases. Mark those positions. Throughout each intervening gap the term uses only the diagonal matrices on one level. Consequently **every legal permutation inside these gaps retains the positive term**, and the remaining terms cannot cancel it. A positive word must admit some choice of marks for which every such permutation avoids the free basin.

To refute the required choice, take a control \(v\) with the same histogram and end as \(w\). A position can be marked if the two letters there agree and the histograms strictly before the position agree. Any set of such positions works simultaneously, by subtracting the prefix histograms to recover each gap. It suffices to cover the sets of exactly \(k\) marks, since a smaller set can be extended.

| Orbit time | Pairs | Marks | Sets of marks | Terminating controls | First free times |
| :--- | ---: | ---: | ---: | ---: | :--- |
| 38 | 9 | 2 | 36 | 5 | 2 to 9 |
| 61 | 15 | 3 | 455 | 35 | 5 to 25 |
| 79 | 19 | 3 | 969 | 93 | 10 to 25 |

The [replay](singular_flags.py) checks the five short words and the two control lists at [time 61](flag_controls_61.txt) and [time 79](flag_controls_79.txt). In each data line the first integer is the free time. The remaining integers are the folded sums and the end. The verified covers include every choice of marks. Because the time-79 controls all lie in \(S_{10}\), even a preliminary test of ten nonfree inputs leaves the four-level obstruction intact. The result also allows different tables chosen by time, length, end and raw histogram, since all comparisons within a cover agree on these data.

For the explicit three-level candidate the first failure is \(37\to38\). The fourth level removes that failure. For this four-level candidate the replay gives a positive record for every actual input from 0 through 60, checking all its gap permutations. The 35 controls then force **every** record at time 61 to vanish. This proves a failure of forward propagation, regardless of the actual future of the time-61 integer.

## What a signed representation would have to do

For a scalar expansion with signed level contributions let \(P(w)\) and \(N(w)\) be the sums of their positive parts and negative magnitudes, respectively. A cover by \(v_1,\ldots,v_m\) retains each positive term in at least one control with the identical sequence of levels. Hence
\[
        \sum_i N(v_i)\ \ge\ \sum_i P(v_i)\ \ge\ P(w)\ \ge\ H(w)>0
\]
whenever each control has nonpositive total score. In particular at time 79 at least one of the 93 controls must have negative mass at least \(H(w)/93\) in any signed four-level solution of this form. This gives a quantitative condition on cancellation. It permits signed solutions and also leaves open representations with noncommuting diagonal actions or more levels.

Run the following from the repository root with assertions enabled.

~~~text
python -B -m research.insertion_module
python -B -m research.basin_subspaces
python -B -m research.commutator_transport
python -B -m research.double_commutators
python -B -m research.singular_flags
python -B -m unittest discover -s tests -p "test_singular_flags.py"
~~~

The optional [Rust search](flag_cover.rs) reconstructs the larger control lists. I selected a still uncovered triple with the smallest number of distinct gap permutations and searched those permutations for a terminating row. A single control can cover several triples, which are then removed. The search has finite budgets, so the certificate consists of the actual controls and the independent Python coverage proof. A search failure would give no lower bound. To regenerate the lists on Windows, run the following from the repository root.

~~~text
rustc -O --edition 2021 research/flag_cover.rs -o flag_cover.exe
.\flag_cover.exe 61
.\flag_cover.exe 79
~~~

These are mathematical arguments with executable finite checks. I have not formalized them in Lean.
