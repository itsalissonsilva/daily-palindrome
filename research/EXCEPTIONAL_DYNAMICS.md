# Exceptional carries and a regenerating mixed center

16 December 2026 · [Boundary theory](THREE_BOUNDARY.md) · [Arithmetic](exceptional_dynamics.py) · [Center and prefix](mixed_seam.py) · [Signed inverse](seam_linear.py) · [Lean](../formal/Continuum/Exceptional.lean) · [Tests](../tests/test_exceptional_dynamics.py)

**Decimal existence remains open.** A 12-position wave reproduces with opposite carries at two moving cuts. Its symmetric five-position center closes in eight frames. The decimal edge requires a separate growing prefix. Section 5 gives its exact local conditions, and section 6 gives a sufficient finite return test. Neither a successful return nor an invariant proving all future prefix steps is known.

One pair means growth followed by stay. A frame means two pairs, hence four decimal additions. We use mirror sums, read from the units end. In compact words the symbols A through I represent 10 through 18. A bar replaces each letter \(x\) by \(18-x\). A cut occupied by a single mixed 9 will be called a seam.

## 1. Exact evolution at all widths

Use the [directional carry conventions](THREE_BOUNDARY.md#1-what-has-to-be-joined). For growth input \(p\), scan in each direction to get outgoing bits \(f,b\). A non-9 resets to \([p>9]\) and a 9 copies its incoming bit. Let
\[
 D=b-f,\qquad u=p+f-10b,\qquad v=p+b-10f.
\]
The growth row is \(q_j=u_{j-1}+v_j\) with zero missing terms at the two ends for the physical exterior 17. At an ordinary sum the two codes equal \(p-9[p>9]\). Inside 9s between low flanks they both equal 9, and between high flanks they both equal 0. Between low and high they are \((-1,10)\), with the order reversed between high and low.

The outgoing stay bits are \(F,H\). At a single stay site write \(a=F_{j-1}, b=H_{j+1}\) for the incoming bits. Here the local \(b\) denotes a stay input. Zero bits enter at the physical ends.

**Birth and transmission law.** For every site, even in arbitrarily long runs,
\[
                 p'_j=9 \quad\Longleftrightarrow\quad
             (a\oplus b)=1\quad\text{and}\quad q_j\equiv4\pmod5.
\]
Indeed the two decimal digits are the remainders of \(q_j+a,q_j+b\). Equal incoming bits give an even sum. Opposite bits give 9 exactly at \(q_j=4,9,14\). A run of stay 9s between opposite resets therefore persists in full. Equal low inputs turn it into 18s and equal high inputs turn it into zeros.

There is a Boolean description of where new 9s are born. Delete the 9s from the stay row and write \(s_i\) for the high bit of its \(i\)-th remaining symbol. Include the exterior bits as sentinels. If \(e_i=s_{i-1}\oplus s_i\), then the birth condition at a remaining symbol is
\[
        [q=4\text{ or }14]\,(e_i\oplus e_{i+1})=1.
\]
Thus an isolated high or low between two opposite-sign neighbors cannot create a 9 at that symbol. A run of deleted 9s in gap \(i\) survives exactly when \(e_i=1\).

**Length law.** Suppose a low letter \(x\) and a high letter \(y\) surround \(L\ge1\) growth 9s. The corresponding joins in \(q\) are
\[
            (x+10),\quad 9^{L-1},\quad (y-10).
\]
These two endpoints are high and low respectively. On the stay the interior \(L-1\) letters survive, and the endpoint outputs are \(2x+a\) and \(2y-19+b\), where the bits come from outside these joins. The length at the cut becomes \(L-1+\lambda+\rho\) where the two increments count consecutive births or transmissions adjoining the cut from each side. For \(L=1\) this counts the runs touching the empty gap. For an isolated physical run these counts terminate at the first non-9s or word ends. Complementation gives the opposite orientation. **The next growth is mixed there only if the new flanks are opposite.** This distinction is essential.

## 2. Signed current, threshold constraint and linear evolution

Set \(K_j=F_j-H_{j+1}-2D_j\) and \(r_j=p_j\bmod9\). The run calculation gives \(K_j\in\{-1,0,1\}\). When the three consecutive residues \(a,b,c\) around \(j\) are nonzero and neither neighbor sum is 9, the ordinary codes and the two reset bits give
\[
               K_j=[a+b\ge10]-[b+c\ge10].
\]
Thus in ordinary regions the current is already prescribed by threshold crossings. On the exceptional set use the run rules of section 1. With \(X\) shifting a spatial word one place right and \(A=2(1+X)\), the [cut identity's local equation](THREE_BOUNDARY.md#3-a-ternary-quantity-with-an-exact-clock) gives
\[
 R_{t+n}=A^nR_t+(X-1)\sum_{i=0}^{n-1} A^{n-1-i}K_{t+i}
 \quad\text{in }(\mathbb Z/9)[X].
\]
Use zero extension for finite words. On a ring take the corresponding periodic quotient. For \(n=3^s,\ s\ge1\), the unforced spatial polynomial satisfies
\[
 (1+X)^n=(1+X^{n/3})^3\pmod9.
\]
This follows by reducing the inner power modulo 3 and then cubing, which removes any multiple-of-three error modulo 9. The current terms still matter at every time.

For lifting back to decimal, the low bit of the next raw sum is \(a\oplus b\) with the stay inputs of section 1. It chooses the representative of the output residue uniquely except at an even zero residue. In that case the two emitted digits agree and are either both zero or both nine. This gives a closed update with no scan over configurations. The positions of exceptions by themselves are insufficient state information.

## 3. A new mixed wave

Start from the 12-periodic word
\[
           W=9\, C_0\,9\,\bar C_0,\qquad C_0=(11,14,12,14,11).
\]
One way to obtain this structure is to evolve a complementary pair of constant six-letter runs, six 1s followed by six 17s. At pair 40 the row is a rotation of the same orbit, one pair before the displayed phase. The proof below uses \(W\) directly.

Place a symmetric block \(C\) between two mixed 9s with complementary neighbors. The first growth produces a six-letter block \(Q\). Its ends are \(x+10\) for a low endpoint \(x\), or \(x-10\) for a high one. Its internal entries are adjacent code sums. Apply a stay with the opposite external bits to obtain \(B\). Complementary \(B\) blocks meet without a gap. The next growth recreates a 9 at their common cut because their endpoint codes add to 9. The five internal joins form \(Z\). The endpoint signs of adjacent \(Z\)'s are opposite, so that 9 is mixed. The stay preserves the seam and produces the next center with opposite external bits.

| Frame modulo 8 | \(C\) | \(Q\) | \(B\) | \(Z\) |
|---|---|---|---|---|
| 0 | BECEB | 178871 | 3EGGE3 | 8CEC8 |
| 1 | I5A5I | 8E66E8 | I8DD8I | HC8CH |
| 2 | F5I5F | 5BEEB5 | C3AA3C | 64246 |
| 3 | D848D | 3CCCC3 | 856658 | DBCBD |

Frames 4 through 7 are the complements of these rows. All entries of the four internal blocks in every frame are resets. The communication across the seams is exactly as described above. The last stay restores \(C_0\). The [Lean calculation](../formal/Continuum/Exceptional.lean) checks all the block updates, reflection and absence of internal 9s by reduction with no added axioms. It does not assume that a physical exterior already exists.

In fixed coordinates the seams move right by one per frame. Four frames complement the blocks and move them four places. Complementation itself is a six-place translation. Consequently **eight pairs translate the word left by two places**, 24 pairs complement it, and 48 pairs restore it. The returning five-position center has a shorter clock because its coordinates move.

### Inverting the linear equation on the moving wave

The second half of both \(R\) and \(K\) is the negative of the first modulo 9. Work in
\[
 \mathcal R=(\mathbb Z/9)[X]/(X^6+1),\qquad
 D=X^{-2}-A^8 .
\]
Translation gives
\[
 D R_0=(X-1)\sum_{i=0}^7 A^{7-i} K_i .
\]
In the quotient by \(3,X^2+1\), \(A^8=1\) and \(X^{-2}=-1\). Thus \(D=1\) there. For \(N=1-D\), reduction modulo 3 now gives \(N^3=0\) since \(X^6+1=(X^2+1)^3\) modulo 3. Hence \(N^6=0\) modulo 9, giving the explicit inverse
\[
                   D^{-1}=1+N+N^2+N^3+N^4+N^5.
\]
The [independent computation](seam_linear.py) uses the eight half-period currents, recovers \((0,2,5,3,5,2)\), and checks the shift by actual cyclic addition. The same proof works in \(X^{2\cdot3^s}+1\) for the same eight-pair translation, with nilpotence bound \(2\cdot3^s\). It asserts uniqueness of the residue lift for given forcing in that symmetry class. It does not assert decimal realizability for arbitrary forcing.

## 4. Exact interface with a physical number

Let the full word at frame \(t\) be
\[
       P_t=A_t\;9\;C_t\;9\; A_t^{\rm rev}.
\]
Here \(A_t\) starts at the units end and ends immediately before the seam. Let \(n=|A_t|\). The center is symmetric with even middle, and the outer sum 17 is realizable as digits 9 and 8. We require the outer 17 at each growth input throughout. These exterior conditions are separate from the local center conditions.

Write \(h=[C_t[0]<9]\), \(d=9-\operatorname{code}(B_t[0])\), \(w=[Z_t[0]<9]\) using the block table above. The center requires just the following at the end of the prefix.

1. The terminal letter of \(A_t\) is a reset of high bit \(h\). This gives the first mixed 9.
2. After the first pair the prefix has length \(n+1\). Its terminal \(u\)-code, using the reflected carry from \(B_t\), must be \(d\). The next growth then gives 9 at the cut.
3. At this second growth the last prefix join must send forward stay carry \(w\). The inward carry from \(Z_t\) is \(1-w\), so the 9 is transmitted, and both sides receive their required bits.

These are necessary and sufficient for this **mixed** mechanism, with the exterior checks maintained. The resulting \(A_{t+1}\) has length \(n+1\). The function *cap* in [mixed_seam.py](mixed_seam.py) computes it without constructing the reflected half. For the first four frames \((h,d,w)\) are \((0,6,1),(0,0,0),(0,6,1),(0,1,0)\). Complementation gives the next four by \((1-h,9-d,1-w)\).

For \(s_t=\sum A_t\bmod9\), the first pair gives prefix sum \(4s_t+1-2h\). The added growth join contributes \(+10\) or \(-1\) beyond twice the prefix sum modulo 9. The stay contributes the boundary difference \(2h-1\) after doubling. On the second pair, the missing final \(u\)-code subtracts \(d\) from the doubled prefix sum and the stay contributes \(1-2w\). Thus
\[
 s_{t+1}=16s_t+4(1-2h)+1-2(d+w)\pmod9 .
\]
Starting at phase zero this yields \(s_{t+8}=4s_t+3\) and \(s_{t+24}=s_t\). A pair of inserted complementary blocks with its seams has sum 108, consistent with the return sought below.

## 5. Endpoint rigidity and a two-bit test

For a prefix of length at least two, normalize frames 4 through 7 by complementing every sum and carry used at the cut. This sends a growth code \(u\) to \(9-u\). It does not complement the physical number. Work with phase \(j=t\bmod4\) and the following normalized quantities.

* \(X\) is the last prefix sum and \(U\) the \(u\)-code one place before it.
* \(\ell\) is the forward carry entering the penultimate join of the first stay, at index \(n-1\) in the length \(n+1\) prefix. It leaves index \(n-2\).
* \(m\) is the forward carry entering the last prefix join of the second stay, at index \(n\). It leaves index \(n-1\).

**Theorem.** Under continuous exterior checks, perpetual regeneration by these mixed seams requires and is implied by the following rule at every frame.

| \(j\) | Allowed endpoint data | \(m\) |
|---|---|---|
| 0 | \(X=3,\ell=0,U=3\) or \(X=7,U=9-5\ell\) | 0 |
| 1 | \(X=0,\ U-4\ell\in\{0,1\}\) | 0 |
| 2 | \(X=3,\ell=0,U=4\) or \(X=7,U=10-5\ell\) | 1 |
| 3 | \(X=5,\ell=0,U\in\{1,2\}\) | 0 |

This is an all-time condition. A successful isolated frame need not meet it because the proof uses the requirements of subsequent frames. In particular the test detects a failure before the current center update necessarily fails.

**Proof.** Denote the last two raw sums of the prefix after its first pair by \(Y,Z_*\). Let \(i\) be the forward carry leaving the first stay's penultimate join. As the exposed join is \(10+X\), we have \(Z_*=2X+i\). Its prescribed \(u\)-code \(d\) lies in \(0,\ldots,9\), so it is ordinary and its \(v\)-code is also \(d\). In particular an endpoint 9 here must have equal growth bits. Therefore \(Z_*\) is \(d\) or \(d+9\), subject to digit and carry requirements. The provisional possibilities for \(X\) are
\[
            \{3,7\},\quad \{0,4\},\quad \{3,7\},\quad \{0,5\}.
\]

Let \(L\) be the last prefix join at the second stay, and \(X^+\) the next endpoint measured in the *current* orientation. The second stay gives
\[
 X^+=2L+m+1-21w,\qquad u(Y)=L-d.
\]
Indeed both outgoing bits at \(L\) must coincide unless \(L=9\). A mixed 9 would produce \(X^+=9\), which cannot be a reset as required for the next frame. A nonmixed 9 also satisfies the displayed equation. At the transition from phase 3 to 4 the next endpoint is complemented, so its two provisional values are 11 and 15. Substitution gives the possible \(u(Y)\) in phases 0 through 3 respectively as
\[
                \{4,6\},\quad\{1,3\},\quad\{4,6\},\quad\{4,6\}.
\]
All are strictly between 0 and 9, so \(Y\) is an ordinary non-9. Its producing join \(U+X\) cannot be 9 since that would yield 0, 9 or 18. Both outgoing bits there agree, hence
\[
                 Y=2(U+X)+\ell+1-20i .
\]

At phase 1 an endpoint \(X=4\) forces \(Z_*=9,i=1\). The required code zero makes the preceding \(Y\) high. Thus \(Y=10\) or 12, requiring \(U=10,\ell=1\) or \(U>10\). But \(U=10\) means a mixed growth 9 with high left flank and low right flank. The forward stay bit at that site is zero, contradicting \(\ell=1\). This leaves \(X=0\) and \(U-4\ell\in\{0,1\}\).

At phase 3, \(X=0\) would require \(i=1\) and \(Y\le2\), impossible. Thus \(X=5\), \(i=0\). The formula forces \(Y=13\) or 15, \(\ell=0\) and \(U=1\) or 2.

Now phases 0 and 2 must lead to 0 and 5 respectively. The equation for \(X^+\) fixes \(m\) to 0 and 1 respectively, and \(u(Y)\) to 4 and 6. For the odd phases the same equation forces \(m=0\). In the even phases \(U\ge0\) since \(X\) is a low reset. Writing \(b=j/2\), we have \(Y\in\{4+2b,13+2b\}\). Substitution into the formula for \(Y\) gives exactly the two even rows of the table. These bounds are checked by the Lean lemmas *one*, *three* and *even_ports*.

Conversely the table gives \(X<9\), and \(U+X\) is a reset at each first penultimate join. Direct substitution gives the actual \(Z_*\) codes \(6,0,6,1\) and \(Y\) codes \(4,\{1,3\},6,\{4,6\}\) respectively. The terminal 9 ambiguity has disappeared. At the next growth the cut sum is 9, and the preceding \(L\) is \(10,\{1,3\},12,\{5,7\}\) respectively. These give exactly the required \(w\) and the displayed \(m\) produces one of the required next endpoints. Thus the frame succeeds. Iteration with the exterior checks proves the claim.

## 6. Insertion, a finite return criterion and real decimal seeds

Write \(I_t=9\,C_t\,9\,\bar C_t\) and \(T_t\) for the partial prefix map of section 4. If a frame succeeds, then
\[
                  T_t(A I_t^k)=T_t(A) I_{t+1}^k
                  \qquad (k\ge0).
\]
The first newly inserted center sees the same mixed boundary as the original one. Within the inserted word the complementary neighbors supply both directional reset bits in section 3. The last inserted block meets the original center with the same opposite signs. This proves the identity across both growths and stays including their cuts. The original exterior computation is unchanged.

**Sufficient certificate.** If some finite \(A\) survives \(24b\) frames from phase zero, \(b\ge1\), and returns as \(A I_0^{2b}\), then \(A\,9\,C_0\,9\,A^{\rm rev}\) yields a decimal Lychrel seed. Each period appends \(24b\) letters per side, exactly \(2b\) blocks. The insertion identity proves the return for any initial number of extra blocks. The [alternation theorem](DECIMAL_CONSTRUCTION.md) excludes palindromes. The function *renewal* checks this equality and repeats the test with one extra block. The second replay is a consistency check. No prefix satisfying the first equality has been established.

**Finite family.** Put the [third exterior](DECIMAL_CONSTRUCTION.md#2-a-family-with-a-uniform-proof-for-every-duration) \(D_k\) of length \(10+48k\) on each end, with reversed order at the far end. In between, place \(40k+3\) five-letter blocks alternating \(C_0\) and its complement with a single 9 between neighbors. Choose the center block to be \(C_0\). The width is \(37+336k\), with \(k\ge1\). Split each mirror sum between its ceiling and floor halves with the larger digit toward the leading end.

The exterior theorem gives \(80k\) alternating additions independently of the middle. At each frame discard the two outermost five-letter blocks from the guaranteed matching region, one on either side. Every remaining block has both neighbors at the start. Its first exposed joins are fixed. The adjacent block on either side has its two nearest \(B\)-letters fixed even if its far side is corrupted, since the adjacent \(Q\)-letters toward that cut are resets. Thus the next growth gives the shared 9 and the adjacent interior \(Z\)-join on both sides, which suffices for the stay. This proves the claim by induction. At least three blocks remain after \(20k\) frames. The central two seams and the center have therefore been reproduced on actual finite numbers for arbitrarily many prescribed frames.

For \(k=1\), direct integer addition agrees with the prefix and center through **86 frames, or 344 additions**. The normalized test at frame 85 reads \((0,2,1,1)\) and fails the phase-1 rule. Frame 86 starts with a terminal 4 where the exterior neighbor of the central 9 must be high. After addition 348 the central seven sums are \(8,4,10,14,10,4,8\) instead of \(9,5,10,14,10,5,9\). Loss of this center does not imply a palindrome. The prefix already fails the 24-frame insertion equality.

The 373-digit control is reproduced below. At the first proposed return both the observed and required prefixes have length 207. They differ at 72 positions, first at position 42 counting from zero. There the observed sum is 1 and the required sum is 2.

~~~text
9773722356924410396316884923331279621033201259257105385752423245676765423245676765423245676765423245676765423245676765423245676765423245676765423245676765423245676765423245676765423245676754323234576754323234576754323234576754323234576754323234576754323234576754323234576754323234576754323234576754323234576754323231565725016418411023301168721333184885025820144186531272768
~~~

Two separate exploratory symbolic calculations, a 48-pair strip rigidity implication and a physical twelve-column prefix with a 48-pair return, timed out. They give no exclusion or construction and are not used above.

**Outstanding step.** The center can reproduce indefinitely under specified boundary data. The finite family consumes surrounding copies. A proof for one seed still needs the exterior to regenerate those copies, or a direct invariant guaranteeing the four-row endpoint table and the outer 17 for all time. The linear inversion is confined to the complementary wave. It cannot be applied unchanged at the physical edge.

## Reproduction

~~~powershell
python -B -m research.mixed_seam
python -B -m research.seam_linear
python -B -m unittest tests.test_exceptional_dynamics tests.test_three_boundary tests.test_self_similar_interior tests.test_regeneration_ancestry tests.test_binary_relay tests.test_alternating_center
Set-Location formal
lake env lean Continuum/Exceptional.lean
~~~

The Lean file verifies the local birth and ordinary threshold laws, the reduced endpoint implications and the finite center table. The correspondence to the physical recurrence, the algebraic inverse, insertion argument and all-time reduction are hand proofs. No Lean theorem here asserts decimal existence.
