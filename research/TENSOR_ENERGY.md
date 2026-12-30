# Exact rank of the one-step asymmetry tensor

[Integer checker](tensor_energy.py) · [Growth code for mirror sums](LYC_051_054.md) · [Two-ended induction](TWO_ENDED_196.md)

I used the sum of squared differences of opposite output digits to measure how much asymmetry survives decimal normalization. Across every interior cut with at least three input pairs on either side, its exact matrix rank is **12** for even input widths. Keeping only stays gives rank **6**, and keeping only growths gives rank **10**. At odd input widths the corresponding ranks are **11**, **5** and **9**, since the doubled central digit always resets the carry. These ranks concern one addition and one scalar observable. They give no bound uniform in the number of additions.

## The two carry laws

Let \(x\) have width \(L\), with digits numbered from the units end. Write \(p_i\) for the sum of opposite input digits, \(c_i\) for the carry entering position \(i\), and \(y_i\) for the digits of \(T(x)=x+\operatorname{rev}_{10}(x)\). Thus \(c_0=0\), \(y_i=p_i+c_i-10c_{i+1}\) for \(0\le i<L\), and \(g=c_L\) determines whether the width grows. Set \(D_i=y_i-y_{L+g-1-i}\). The energy in the note is \(A(y)=\sum_i D_i^2/4\), where the sum includes both ends.

On a stay, \(g=0\), and

\[
D_i^2=[c_i\ne c_{L-1-i}]+80[c_{i+1}\ne c_{L-i}].
\]

If the outgoing bits agree, only the incoming difference remains. If the outgoing bits differ, \(p_i=9\) and the two incoming bits also differ. The output digits are 0 and 9, giving \(81=1+80\).

On a growth, \(g=1\), put

\[
U_i=p_i-10c_{i+1}-c_{L-i},\qquad
V_i=p_i-c_{i+1}-10c_{L-i},\qquad V_{-1}=U_L=0.
\]

Then for every \(0\le i\le L\),

\[
D_i=U_i-V_{i-1}.
\]

Subtracting the column equations and using \(p_{L-i}=p_{i-1}\) gives the interior identity. At the ends the extra digit \(y_L=1\) supplies the term from \(c_L\). This accounts for the change of reflection axis on a growth.

The pairs \((U_i,V_i)\) have a simple interpretation as directed edges. Equal outgoing bits give a loop at an integer from \(-2\) to \(9\). Different bits require \(p_i=9\), giving either \((-1,8)\) or \((8,-1)\). Consecutive edges meet precisely when the corresponding output digits match. A palindrome therefore requires a walk starting at zero, where the only edge is a loop. This recovers the [known overflow condition](../formal/Continuum/Criterion.lean) that all sums are 0 or 11. Conversely those sums produce zero loops everywhere. On a partially matched interval the only component allowing any change of vertex is \(\{-1,8\}\).

## An exact cut rank

Take \(L=2m\) and encode a row by the half-word \(w=uv\), so \(p=w\,\operatorname{rev}(w)\). Each letter lies in \(0,\ldots,18\), and the first letter is positive. These conditions suffice for a decimal realization, since each sum splits into two digits with a positive leading digit at the outer pair. Fix both lengths and set

\[
M[u,v]=2A(y)=\sum_{i=0}^{m-1}D_i^2.
\]

The center digit after growth contributes zero. Define \(M_S\) by setting growth entries to zero and \(M_G\) by setting stay entries to zero. The ranks below are over the rationals, equivalently over the reals. This matrix places the exterior on the row axis and the interior on the column axis. Any linear tensor contraction across this cut factors through a space of dimension at least the rank, and an exact matrix factorization attains it at this cut.

### Upper bounds

Unless \(u\) consists entirely of 9s, its first letter different from 9 determines \(g\), and its last letter different from 9 determines the low carry \(a\) entering \(v\). Indeed a sum below 9 resets the carry to zero, a sum above 9 resets it to one, and a 9 copies it.

Let \(r(v)\) be one if the first letter different from 9 is high, meaning at least 10, and zero otherwise. Let \(h(v)\) indicate that the entire word consists of 9s. The high carry returning to \(u\) from the reflected interior is

\[
b_a(v)=r(v)+a h(v).
\]

For fixed \(u\) the exterior contribution to the energy depends only on that bit, so all such contributions lie in the span of \(1,r,h\).

For a stay the interior cost depends just on \(v\) and \(a\), giving two functions \(S_0,S_1\). For a growth let \(G_a(v)\) be the interior cost computed with the previous \(V\) set to zero. At \(k=|u|\) the missing correction is

\[
V_{k-1}^2-2V_{k-1}U_k.
\]

For fixed \(u\), \(V_{k-1}\) depends only on \(b_a(v)\). Its square is covered by \(1,r,h\), and its product with \(U_k\) requires at most four more functions, \(U_k(a,v)\) and \(b_a(v)U_k(a,v)\) for the two choices of \(a\). The all-9 prefix is one extra row. Counting gives

\[
\operatorname{rank} M\le3+2+2+4+1=12,\quad
\operatorname{rank} M_S\le3+2+1=6,\quad
\operatorname{rank} M_G\le3+2+4+1=10.
\]

At odd width \(2m+1\), put the doubled central digit \(z\in\{0,2,\ldots,18\}\) on the interior side of the cut, so the columns are indexed by \((v,z)\). In the sum for \(M\) include \(D_m^2\) on growth, since this is now an additional pair. Its contribution is part of the interior cost. Define \(r\) by inspecting \(v\) followed by \(z\). Since \(z\ne9\), the returning bit is always \(r\) and the function \(h\) disappears. This reduces each upper bound by one.

### Matching lower bounds

The [checker](tensor_energy.py) lists the row and column words of six minors at \(|u|=|v|=3\), taking \(z=4\) for all odd-width witnesses. It uses ordinary decimal addition on the full row and computes the determinants by exact integer elimination.

\[
\begin{array}{c|r|r|r|r}
\text{Matrix}&\text{Even size}&\text{Determinant}&\text{Odd size}&\text{Determinant}\\
\hline
M&12&-680244480000&11&-8162933760000\\
M_S&6&-172186884&5&86093442\\
M_G&10&143360000&9&-1720320000
\end{array}
\]

To reach arbitrary larger cuts, prepend \(j\) copies of the first letter of \(u\) and append \(\ell\) copies of the last letter of \(v\) before reflection. Both extensions preserve \(g\). At the center both outgoing bits of the last pair agree, and each new copy has those same bits. For even width this follows by reflection of the two adjacent copies of the last letter. For odd width all the chosen last letters are 0 or 1, so they reset to zero just as \(z=4\) does. Each new copy therefore adds zero by either law, leaving the contribution at the center unchanged.

At the exterior the first pair keeps its original outgoing bits \(f=c_1,b=c_L\), since a repeated reset fixes its output and repeated 9s pass the same bit. Each extra copy there contributes \(81[f\ne b]\), by the stay formula or by \((U_0-V_0)^2\) on growth. The original contribution at the outer boundary is counted once.

Each entry of each minor is therefore affine in \(j\) and independent of \(\ell\), so its determinant is a polynomial in \(j\) of degree at most the minor size. The checker verifies the same nonzero determinant at every integer from zero through that size. This proves all three lower bounds for all \(|u|,|v|\ge3\).

## Reproduction and scope

Run `python -B research/tensor_energy.py` from the project root. In addition to the minors the checker compares the two carry laws against direct decimal normalization for all 123,462 legal half-words of length four. The general argument uses exact arithmetic and has not been formalized in Lean.

The energy loses information about the next step because the future depends on the ordered sums of the output digits. For example, 12 and 14 both give energy zero, yet the next additions give 66 and 110 respectively. A multistep tensor calculation must retain enough information to distinguish these futures.
