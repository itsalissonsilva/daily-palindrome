# A width-independent boundary theory for the three-position interior

16 December 2026 · [Interior classification](SELF_SIMILAR_INTERIORS.md) · [Arithmetic](three_boundary.py) · [Tests](../tests/test_three_boundary.py)

**Open.** No finite seed has been proved to work. [Section 7](#7-reconstructing-the-decimal-boundary-from-the-signed-current) gives a reconstruction theorem and a finite verifier for proposed periodic witnesses. There is a driven 36-pair family with errors confined to one fixed mirror sum and its reflection, and an independent exact solution of the modular equations. Neither is a solution under decimal addition.

## 1. What has to be joined

Take a growth and the following stay as one pair. Measure position \(j\) from the units end of the full word of opposite digit sums. A strip of bounded width before the repeating interior eventually has a finite periodic boundary history, by [the compactness and reset argument](SELF_SIMILAR_INTERIORS.md). From then on we can use a time-periodic half-line, with the actual decimal edge at 0. Far enough right its sums are a translate of \(4,10,10\) or the complement \(14,8,8\). The pattern advances one place per pair. Conversely a periodic half-line solution gives a finite construction. Cut in the periodic region, insert a sufficiently long symmetric continuation and reflect the boundary at the other end. For initial tile phase \(a\) choose a middle length \(L\) with \(2a+L-1=0\bmod3\). Each pair increments both \(L\) and \(a\), preserving symmetry. The tile contains resets in both stages, so an extra whole period does not change the boundary computation. All raw tile sums are even. The outer 17 and the alternating clock then give decimal Lychrel existence by the [alternation theorem](DECIMAL_CONSTRUCTION.md).

Use these symbols at each pair time \(t\), suppressed in subscripts.

* \(p_j\) is the input sum. \(f_j,b_j\) are the outgoing growth carries from the low and high directions. Set \(D_j=b_j-f_j\). Opposite bits require a 9.
* \(u_j=p_j+f_j-10b_j,\ v_j=p_j+b_j-10f_j\). The growth output is \(q_j=u_{j-1}+v_j\), with \(u_{-1}=0\). This includes the leading 1 of the growth, since \(b_0=1\).
* \(F_j,H_j\) are the outgoing stay carries in the same directions. Then
\[
 p'_j=2q_j+F_{j-1}+H_{j+1}-10(F_j+H_j).
\]
Here \(F_{-1}=0,\ q_0=8,\ F_0=H_0=0\). A prime denotes the next pair.

## 2. The outer three sums are forced

**Theorem.** Any perpetual decimal GS orbit of width at least two eventually repeats the following three-column sequence at growth inputs, up to time rotation. No choice of the 20-column exterior or of a particular interior is required.

\[
 (17,13,14)\ \to\ (17,5,0)\ \to\
 (17,6,11)\ \to\ (17,8,17)\ \to\ (17,13,14).
\]

The outer sum 17 follows from the previous alternation proof. Work at sufficiently large width. Write \(x=v_1,\ v=v_2,\ b=H_2,\ h=H_3\). For an ordinary sum its code is the sum reduced by 9 if high. At a 9 the code is 9 or 10 after a low neighbor and \(-1\) or 0 after a high neighbor.

**Second column.** We need \(H_1=1\) to keep the outer 17. Since \(q_1=8+x\), \(x\le0\) fails. At \(x=1\) the stay at 9 is mixed and outputs 9, which fails at the next growth after 17. Thus \(p_1\ne9,\ x\ge2\) and
\[
 p'_1=2x-4+b.
\]
An initial 9 as a code drops to at most 6 after folding the output. The code 2 immediately fails and 7 gives code 1 or 2. In the remaining interval the formula gives \(3\to3,\ 4\to4\) or \(5,\ 5\to6,\ 6\to8,\ 8\to3\) or 4.

**Third column.** Now \(q_2=x+v\) with low incoming bit 1. If \(b=1\) the output at 2 is \(2q_2-19+h\). For \(b=0\) it is \(2q_2+1+h\) when \(q_2\le8\), and 9 at the mixed join \(q_2=9\).

A permanent 3 requires \(b=1\). Since \(v\le10\), the output is at most 8, then at most 4, making the required high carry impossible. A permanent 4 requires \(b=0\). After the first hold the second sum is a low 4, so \(v\ge0\). A mixed 9 or an output 9 would give code at least 9 and break the hold. Otherwise \(v'=2v+h\), strictly larger than \(v\) since \(v=h=0\) would give the excluded 9. Hence the excursion \(4,5,6,8,4\) must occur.

On that excursion, the first three values of \(b\) are \(1,0,0\). At 5 the third code \(w\) is nonnegative and at most 4. The next third code must be at most 3 at 6. But \(q_2=5+w\) gives either a mixed 9 or an output \(11+2w+h\). Only \(w=0\) works. Its parent at 4 must therefore have had \(q_2=9,\ v=5,\ h=1\), giving actual third sum 0 at 5. The third sum at 6 is 11 or 12, so at 8 it is either 17, 18 or a mixed 9. The corresponding third codes at 8 are at least 8. On returning to 4 the third sum is consequently between 13 and 18.

A sum above 14 forces another excursion with third code larger than 5, impossible by the preceding paragraph. A 13 forces a hold at 4 with \(q_2=8\), producing 17 or 18 and the same contradiction one step later. Thus the next third sum must be 14. This requires code 8 at the preceding 8, hence actual third sum 17 there and 11 at 6. The next excursion begins immediately. The second sum on return is 13. This proves the theorem.

[OuterTriple.lean](../formal/Continuum/OuterTriple.lean) checks the local implications for the second column, the start and end of an excursion and the strict increase during a hold. The infinite-time argument above uses those implications.

## 3. A ternary quantity with an exact clock

Define the signed quantity
\[
 K_j=F_j-H_{j+1}-2D_j,\qquad K_{-1}=0.
\]
In fact \(K_j\in\{-1,0,1\}\). If \(D_j=0\) this is immediate. In a run of 9s with \(D=1\), the low flank is low and the inner flank is high. The first growth join is at least 10, internal joins are 9, and the exit join is at most 8. Thus \(F_j=1,H_{j+1}=0\) throughout the run and \(K_j=-1\). Reverse the directions for \(D=-1\). The forced exterior in section 2 gives
\[
 K_0=-1,\qquad K_1=(0,1,1,0)^\infty,\qquad K_2=0.
\]

Let \(T\) shift a time sequence forward by one pair, and work modulo 9 with \(B=(T-2)/2=5T-1\). Column addition gives the conservation equation
\[
 2B p_j=2p_{j-1}+K_{j-1}-K_j,\qquad p_{-1}=0.
\]
Indeed \(u_j=p_j-D_j,\ v_j=p_j+D_j\bmod9\). For a cut at \(m\) set \(S_m=\sum_{j<m} B^j K_j\). Multiplying by \(B^j\) and summing gives the **finite cut identity**
\[
 (T-4)S_m=4B^{m+1}p_m+2B^m K_m. \tag{1}
\]
No tail assumption is needed for this equality at an interior cut.

In the periodic tail \(K_m=0\). The code is a translate of \(r=(4,1,1)^\infty\) or its negative, and \(B\) takes each reference column one position left. Choose the phase of \(r\) to be the formal tile extended to position \(-1\). Thus \(B^{m+1}p_m=r\). The finite sum \(S=S_m\) is independent of the cut once the cut is in the tile, and
\[
 S(t+1)=4S(t)+4r(t),\qquad
 S(t+3)=S(t)+6\varepsilon\pmod9,
 \quad \varepsilon=1\text{ or }-1. \tag{2}
\]
The second formula uses the three-term sum \(6\varepsilon\) and \(r(t)\equiv\varepsilon\bmod3\). The sequence visits every residue exactly once per nine pairs. This locates a period-nine signal in the carries themselves.

### At least two distinct columns must have periods divisible by nine

For any lag \(L\) divisible by 3 but not 9, at least two spatial columns must change somewhere under translation by \(L\). If at most one column \(j\) changes, subtract the two copies of (2) to obtain
\[
 B^j d=c,\qquad d(t)=K_j(t+L)-K_j(t),\qquad c=3\text{ or }-3\pmod9 .
\]
The operator fixes the constant \(c\). For \(E=d-c\) we have \(B^j E=0\).

Here is a useful kernel property. For some positive shift \(P\), \(E(t+P)=-E(t)\bmod9\). To see it, take a power of three \(N\ge\max(j,1)\). Modulo 3, \((T-2)^N=T^N+1\), so \(V=(T^N+1)E\) is divisible by 3. Also \(B^jV=0\). Apply the same argument to \(V/3\bmod3\) to get \((T^N+1)^2 E=0\bmod9\). Cubing and using \(3(T^N+1)E=0\bmod9\) gives \((T^{3N}+1)E=0\bmod9\).

Therefore \(d(t)+d(t+P)=2c\bmod9\). Both differences lie in \([-2,2]\). Their sum must be exactly 3 or exactly \(-3\), with a fixed sign for every \(t\). Then \(K_j(t+L)-K_j(t)\) is always strictly of that sign, impossible even for three consecutive translations.

Finally take the least common multiple of all individual column periods not divisible by nine, together with 12. It is divisible by 3 but not 9. The result applies to this lag. The two necessary columns both lie past the forced triples. [ThreeBoundary.lean](../formal/Continuum/ThreeBoundary.lean) verifies the three-pair drift calculation and the single-column impossibility for all \(j\) and lags. Its proof of the kernel property uses induction in place of the power-of-three bound.

## 4. A mixed growth carry is compulsory near the tile

Orient the tile low, complementing sums and carries if necessary. On the left of the physical units position one may continue by zeros, since \(q_0=8\) and \(H_0=0\). Complement this extension too when using the high tile. Let \(J\) be the last column ever sending a high forward stay carry. It exists because the far tile is low and the opposite end has a high carry. All \(H_j\) at \(j>J\) are zero as well, since the first non-9 inward is low.

Every column from \(J+2\) on has even raw sums and no mixed growth bit. There \(p'_j=2q_j\). Starting from the known tail, \(u_{j-1}=q_j-v_j\) propagates the tile code all the way to \(R=J+1\), since codes 1 and 4 are ordinary. In particular \(p_R\) may use either representation of its code. Put \(x=v_R\). We have \(p'_R=2(u_J+x)+F_J\). Thus if \(F_J=1\) the possible phases are sharply restricted.

* At \(x=4\) the next code is 1. The odd representative 1 would require \(u_J=-4\), impossible.
* At \(x=1\) followed by 1, the same calculation forces \(u_J=-1\), a mixed growth carry.
* At \(x=1\) followed by 4, the odd representative 13 forces \(u_J=5\).

Even the last possibility needs a nearby mixed growth carry. The [Lean strip implication](../formal/Continuum/ThreePulse.lean) proves this at **every width and period**. Center the high carry at time 8. Column \(R\) then has the code trajectory \(4,1,1,\ldots\) starting at time 0. Suppose no growth carries differ in columns \(R-10\) through \(R\) from time 0 through 16. Then \(q_j=x_{j-1}+x_j\) in the ten joins, with \(0\le x_j\le9\). Allow separate forward and reflected stay bits and leave the outside inputs free. The next sum at each join is the sum of the two emitted stay digits. It equals the next code plus 9 times its common growth bit. These are the constraints of *pair* in the Lean file. They contradict the high carry at \(J\). The implication uses native bit-vector verification with eleven six-bit lanes. It leaves the actual mixed case open.

## 5. A backward rule which handles 9 exactly

Let \(p'_j\) be known on the right and suppose the forward and reflected stay histories have been supplied. The preceding stay gives \(p_{j-1}\bmod2\), namely the parity of its two incoming bits. The current stay gives \(q_j\) by division by two. With \(p_j,b_j\) known,
\[
 f_{j-1}=(q_j-p_j-b_j-p_{j-1})\bmod2.
\]
Use it to compute \(f_j,\ v_j\), then \(u_{j-1}=q_j-v_j\). Given \(u\) and the raw parity, recover \(f=(u-p)\bmod2\). The reflected bit equals \(f\) except that \(u=-1\) forces \(b=1\) and \(u=10\) forces \(b=0\). Finally \(p=u-f+10b\). Check both directional carries and the digit bounds. This recovers a whole column in time before proceeding to the next one on the left.

For a finite row start with \(q_n=u_{n-1}\) at the high end after growth. [The inverse](three_boundary.py) checks by forward replay. The missing data for construction are compatible stay histories, not a choice of growth digits at each mixed 9.

### A consequence stated in terms of ordinary carries

At least one **individual** forward or reflected stay bit must have temporal period divisible by nine. Otherwise take the least common multiple of all stay periods and 12. The tail can be extended through this time translation since the lag is a multiple of 3. The backward rule recovers every column with the same time translation. This contradicts (2). There are finitely many nonconstant bit traces because the tile has uniform stay bits.

## 6. Two constructive tests and the missing equality

### Solving every residue equation

The [modular construction](three_boundary_mod9.py) connects the binary cut to the low three-position tile with a period of 36 pairs in the residue equations. Here we use the interior coordinates of [section 1 of the previous note](SELF_SIMILAR_INTERIORS.md) with fixed binary bit zero. Take no mixed growth carries and \(H=F\). The edge code is \(p_{-1}=(0,4,2,3)\bmod9\), the stay input is \(F_{-1}=(0,0,0,1)\) and \(F_0=(0,1,0,0)\). The external contribution \(2p_{-1}+K_{-1}\) is then \(M=(0,7,4,7)\bmod9\).

For \(A=\sum_{j\ge1}B^{j-1}F_j\), the aggregate is \(S=F_0+(B-1)A\). The source equations become
\[
 (T-4)S=4r-2M,\qquad (T-4)A=2(S-F_0).
\]
Choose \(r=(4,1,1)\) repeated and \(S(0)=A(0)=0\). The scalar recurrences return after 36 pairs. One can synthesize the necessary binary traces algebraically. Take \(F_1=(1,1,0,0)\), \(F_2=(1,0,0,0)\). Subtracting \(F_1+B F_2\) from \(A\) leaves the sum of two periodic words
\[
 (0,4,5,1)^\infty+(0,4,7,6,4,1,3,4,4)^\infty .
\]
The first has zero alternating component and is fixed by \(B^{24}\), the second by \(B^{27}\). These identities are checked by direct shift arithmetic. Split each word \(w\) into the binary words \([w\ge k]\) for \(1\le k\le\max w\), placing them at positions \(1+24k\) or \(1+27k\) respectively. For the first word \(B^{24}\) removes the alternating component and acts as the identity on the other components. This follows from \(B=5T-1\), with \(T=1,-1\) or \(T^2=-1\) on the respective components. Thus each positive power projects the same way, and the sum has the required value. All unspecified stay traces vanish.

Set the tile at position 191 and use the conservation equation in reverse to recover every residue. The code checks every forward equation independently. This construction fails to lift. At time zero the first two residues are 2 and 5, so the ordinary growth join is 7. The prescribed outgoing low carry there is 1 with incoming bit 0, an impossibility. Section 4 also explains why a construction without any mixed growth cannot work.

### A driven decimal family

The [explicit control words](three_driven.py) give 36 prefixes \(A_t\) of length ten. Put
\[
 P(t,k)=A_{t\bmod36}\;D(t,k)\; A_{t\bmod36}^{\rm rev},
 \qquad D(t,k)_j=(4,10,10)_{(j+t+2)\bmod3},
 \qquad |D|=3k+t .
\]
Use \(k\ge2\). This is a legal symmetric mirror-sum row. It satisfies \(P(36,k)=P(0,k+12)\). Applying a real growth and stay to \(P(t,k)\) reproduces \(P(t+1,k)\) except possibly at position **6** and its reflection. All the forced outer triples are present.

For the all-length assertion, each of the 36 phases can be checked with its shortest indicated middle. Inserting another period at the cut preserves both directional carry inputs across the insertion. The growth and stay rows of the bulk contain only resets. At the joins the same flanking letters, carries and pending digit occur. The additional three columns therefore have the shifted values of the same periodic word and leave the remaining output unchanged. The check with \(k=2\) includes at least six interior letters, enough to isolate the two joins. The test suite also compares longer examples directly.

These are externally corrected trajectories. The first pair gives 2 where 1 is required at the seventh position. The error recurs in 34 of 36 pairs. The positions are counted from zero. The driven family is not evidence of near-permanent alternation by a single number.

### Autonomous test

In a separate symbolic calculation the entire ten-column boundary is variable at every time. The only initial constraints were the outer 17, a tile of either orientation, and the 36-pair return. The simultaneous equations were unsatisfiable. The [reproducible version](three_autonomous.py) also imposes the forced triples, with the same result. Their time origin and the tile phase can be chosen simultaneously since 3 and 4 are coprime. Shorter boundaries are covered by padding into the tile. A separate calculation with the previous fixed exterior and a free join across a full exterior period timed out. It gives no conclusion.

The ten-column test is a solver diagnostic. The flux, mixed-growth requirement and exterior results do not depend on that width. They leave open an autonomous bridge of greater width or period. They also leave open other growth schedules and interiors.

### Why adding columns at the corrected site cannot repair this family

The [open-time calculation](three_extension.py) tests the two sides **separately**, retaining the indicated values of the driven family from pair time 0 through 36. It does not require a return of any unknown column. The variables at times 0 and 36 are independent.

* On the exterior side retain just the six outer sums of each \(A_t\). Follow them by nine arbitrary sums. Impose the decimal edge inputs, including the leading 1 at growth, and leave both reflected carry inputs at the other cut free. Require all fifteen outputs to update.
* On the tile side retain just the final three sums of each \(A_t\) followed by six letters of the specified low tile. Precede them by nine arbitrary sums. Allow arbitrary incoming forward carries and an arbitrary pending reflected digit at the left cut. The far tile resets both stages. Drop the last three output constraints so the choice of reflected input beyond the tile cannot affect the test.

These are necessary local conditions at any width with enough tile. If fewer than nine positions precede the retained tile side, extend to the left by zeros. A reflected growth carry from the outer 17 produces a single digit 1 at the last padding position, exactly the pending digit needed at the physical edge. The stay input sum at the physical edge is 8, so there is no reflected stay carry into the padding. The padding remains zero.

Both systems returned unsatisfiable, also with a cyclic return imposed first. Six-bit arithmetic suffices since each pre-subtraction sum is at most 19 and a negative digit would wrap to a value greater than 9. Thus even one pass of either prescribed history cannot be realized in this setting. A successful construction must change both histories. This does not exclude the forced three outer sums alone or the three-position tile alone. These two tests are solver results without a Lean certificate.

## 7. Reconstructing the decimal boundary from the signed current

**Reconstruction theorem.** Fix a periodic strip ending at a growth reset \(m\) where \(K_m=0\) and \(F_m=H_m=H_{m+1}\) is given. Supply the raw time trace at \(m\) and the ternary traces \(K_j\) for \(0\le j<m\). In a three-position tile the cut data are determined by phase and orientation. The following calculation determines the entire strip, with at most one auxiliary bit per qualifying pair of adjacent zero residues and one fewer bit in each interval that contains any such pair. It also gives necessary consistency checks. In particular, when every interval below contains at most one ambiguous position, **the current and cut data alone determine every raw sum**.

First recover all residues \(r_j=p_j\bmod9\) from right to left by
\[
 r_{j-1}=B r_j+5(K_j-K_{j-1})\pmod9 .
\]
Check \(r_0=8\). From here work in one row at a time. Put \(M_j=F_j\mathbin{\mathrm{xor}} H_j\), the mixed stay indicator. Then
\[
 H_j=F_{j-1}\mathbin{\mathrm{xor}} |K_{j-1}|,\qquad
 F_j=H_j\mathbin{\mathrm{xor}} M_j. \tag{3}
\]
The first equation follows from the definition of \(K\) modulo two.

### Locate every possible ambiguity

If \(M_j=1\), the stay sum is 9, the incoming carries are opposite, and \(p'_j=9\). In particular \(F_{j-1}=F_j\ne H_j=H_{j+1}\). Both \(K_{j-1}\) and \(K_j\) have absolute value one. They are equal. Indeed, if either growth pair at the join is mixed, one summand of \(q_j=u_{j-1}+v_j=9\) is \(-1\) or 10. The other must be the opposite extreme. Hence both growth pairs are mixed with the same \(D\). Otherwise both have \(D=0\).

Consequently \(M_j=0\) unless
\[
 K_{j-1}=K_j\ne0,\qquad r'_j=0 .
\]
Under these conditions \(r_{j-1}+r_j=0\bmod9\). If either residue is nonzero, both are nonzero, so both growth pairs are ordinary. The two equal nonzero signed differences then force \(F_j\ne H_j\). Thus \(M_j=1\). Only
\[
                    r_{j-1}=r_j=0,\qquad K_{j-1}=K_j\ne0
\]
remains ambiguous. At these sites a bit specifies whether the stay was mixed.

The forward stay bit is fixed at each endpoint and at every site with \(r_jK_j\ne0\), since there \(D_j=0\) and \(F_j=[K_j=1]\). Between consecutive fixed sites \(a,b\), (3) implies
\[
 \bigoplus_{a<j\le b} M_j
    = F_a\mathbin{\mathrm{xor}} F_b\mathbin{\mathrm{xor}}
       \bigoplus_{a\le j<b}|K_j|.
\]
This determines the last ambiguity in the interval or gives a consistency check when none is present. Recover the remaining bits by (3), then \(D_j=(F_j-H_{j+1}-K_j)/2\).

### Recover the integer sums

Use section 5 on the full time traces. At column \(j\) we know \(p_j\), hence \(p'_j\) by time shift. The stay equation gives \(q_j\). Starting with the ordinary code at the cut, subtract \(v_j\) to obtain \(u_{j-1}\). The previous stay gives the parity of \(p_{j-1}\). Inverting \(u_{j-1}\) gives both \(p_{j-1}\) and \(v_{j-1}\). This proves uniqueness by spatial induction, including the case of arbitrarily long runs of 9s.

For a single isolated step one can instead lift the output directly from its residue and the parity \(F_{j-1}+H_{j+1}\). The exceptional even zero residue means 0 or 18. If the common incoming bit differs from the common outgoing bit the output is 18 times the incoming bit. If all four bits agree, \(q_j\) is 0, 9 or 18. A 9 reverses the choice between 0 and 18. It is forced if either parent residue is nonzero, since then both are nonzero and their codes sum to 9. Otherwise the [single-step implementation](three_lift.py) uses a further bit at the flat zero pair. The periodic inverse needs no such bit.

### A finite test for a proposed witness

The [certificate verifier](three_certificate.py) takes a rectangular current history, tile phase, orientation and the auxiliary bits. It reconstructs all prefixes, then checks genuine decimal addition on a reflected row at every time, including the closing step into a longer tile. Only a successful replay would give seed digits. The insertion argument in section 1 promotes that replay to arbitrary repetitions. Conversely any periodic bounded bridge to this tile has such a description after moving the cut into the bulk. The period must be divisible by 36. The reduction imposes no upper bound on either width or period.

[ThreeLift.lean](../formal/Continuum/ThreeLift.lean) checks the implications for a mixed stay, equal nonzero ordinary differences, paired zero residues and inversion of a growth code. The spatial induction and the use of the verifier are mathematical arguments outside Lean.

In a positive control the decoder recovers **all 136 raw sums** in the first 34 columns over four pairs of the first known exterior. Its supplied cut at 34 has stay bits \(0,1,0,1\). Only three auxiliary bits are used. This is a periodic exterior with its own cut data. It does not have the required three-position interior. On the driven construction in section 6 the current fails the outer residue check before the bit choices can help. A separate open-time test of an unrestricted mixed pulse admitted a local patch with free exterior inputs. A larger such calculation timed out. Neither supplies a physical edge.

The remaining existence problem is to construct a current satisfying the cut and parity conditions **and** the exact carry inequalities in replay. The decoder proves uniqueness given its data. It gives no general existence theorem.

## Checks

~~~powershell
python -B -m research.three_boundary
python -B -m research.three_boundary_mod9
python -B -m research.three_driven
python -B -m unittest tests.test_three_boundary tests.test_self_similar_interior tests.test_regeneration_ancestry tests.test_binary_relay tests.test_alternating_center
python -B -c "import sys; sys.path.insert(0,'.tmp/lyc48solver'); from research.three_autonomous import captest; print(captest())"
python -B -c "import sys, runpy; sys.path.insert(0,'.tmp/lyc48solver'); runpy.run_module('research.three_extension',run_name='__main__')"
Set-Location formal
lake env lean Continuum/ThreeBoundary.lean
lake env lean Continuum/ThreePulse.lean
lake env lean Continuum/OuterTriple.lean
lake env lean Continuum/ThreeLift.lean
~~~

The optional solver diagnostics use the project's local Z3 installation. The native axiom printed by *ThreePulse* belongs to Lean's native bit-vector verification. The other three files report only standard axioms. The mathematical reductions to these lemmas and the infinite-time arguments in this note are hand proofs.
