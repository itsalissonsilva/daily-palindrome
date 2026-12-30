# A common invariant subspace from the time-13 insertions

[Binary carry formula](MONOID_INSERTIONS.md#a-binary-language-with-a-six-step-formula) · [Exact examples](insertion_module.py)

The three blocks \(A,BA,B^2A\) in the time-13 insertion theorem give a common invariant subspace for the two individual letters whenever the matrix of \(A\) has nullity at most two. I obtain an exact criterion for this extension and a five-dimensional example showing where it first fails.

## The local problem

Consider a scalar product \(f(w)=\alpha M_w\beta\) over a field, with words multiplied in their written order. I use the same letters for events and their matrices. In the complete event word \(U A V\) of \(111589511\), the thirteenth iterate of 196, \(A\) is the zero-carry loop of sum 2, \(U\) the marked initial event and \(B\) the zero-carry loop of sum 1 used for insertions. Set
\[
 u=\alpha M_U,\qquad v=M_V\beta,\qquad x=Av,\qquad d=A^2v.
\]
If nonvanishing certifies survival on \(S_6\), the orbit, the deletion of \(A\) and the binary insertion formula require
\[
 ux\ne0,\qquad uv=0,\qquad
 uM_Wd=0\quad\text{for every binary word }W\text{ avoiding }BBB.
 \tag{1}
\]
Here \(S_6\) consists of rows with a high sum in each of the first six inputs. Every inserted word tested by (1) first becomes free at time six. The conclusions also apply to a vector tested for nonvanishing, by selecting a coordinate nonzero on the orbit word.

Let \(\Gamma=\{A,BA,B^2A\}\) and form
\[
 H=\operatorname{span}\{M_R x:R\in\Gamma^+\},\qquad
 K=H+\langle x\rangle,\qquad D=AK .
\]
Every nonempty concatenation of these blocks has the form \(WA\) with \(W\) avoiding \(BBB\), and conversely. Thus (1) requires \(H\subseteq\ker u\) and \(x\notin H\).

## A dimension identity

Removing the leftmost block gives
\[
                  H=D+BD+B^2D.                                    \tag{2}
\]
In fact the remaining product ranges over all of \(\Gamma^*\), whose images of \(x\) span \(K\). In particular \(AH\subseteq H\). Also \(v\notin K\), since \(Av=x\notin H\) while \(AK\subseteq H\).

Put \(D_j=\sum_{i=0}^{j}B^iD\) and \(r_j=\dim D_j-\dim D_{j-1}\) for \(j\ge1\). The map induced by \(B\) from \(D_j/D_{j-1}\) onto \(D_{j+1}/D_j\) is surjective, so the increments decrease weakly. Rank and nullity on \(K\) now give the identity
\[
        \boxed{\dim(K\cap\ker A)=1+r_1+r_2.}                         \tag{3}
\]
The precise condition for \(BH\subseteq H\) is \(r_3=0\). With restricted nullity one, \(H=D\). With restricted nullity two the increments are \(1,0\), so \(H=D+BD\). In both cases \(H\) is invariant under \(A\) and \(B\).

Failure of invariance forces \(r_1,r_2,r_3\ge1\), so \(\dim\ker A\ge3\). It also forces \(D\ne0\), \(\dim H\ge3\) and ambient dimension at least five, counting \(x\) and \(v\) separately. Since \(x\in\operatorname{im}A\) lies outside \(D\), the rank of \(A\) is at least two. The rank of \(B\) is at least three, since \(BD+B^2D+B^3D\) contributes at least three dimensions modulo \(D\). A minimal polynomial of \(B\) of degree at most three would give \(B^3D\subseteq H\), so it too rules out failure.

## An equivalent quotient test for small nullity

Suppose \(ux\ne0,\ uv=0\) and \(\dim\ker A\le2\). Let \(L\) be the smallest subspace invariant under \(A,B\) containing \(d\). The following statements are equivalent.

1. All the zeros in (1) hold.
2. \(L\subseteq\ker u\).
3. There is a quotient by a joint invariant subspace contained in \(\ker u\) on which \(\bar A^2\bar v=0\) and \(\bar A\bar v\ne0\).

Indeed (1) implies \(H\) is jointly invariant by (3). It contains \(d\), and each generator of \(H\) is a binary product applied to \(d\), giving \(H=L\). Quotienting by \(L\) proves the third statement, since \(ux\ne0\). Conversely, in such a quotient every binary product applied to \(d\) vanishes, hence its original image is killed by \(u\).

One can construct \(L\) by starting with \(\langle d\rangle\) and replacing the current space \(Z\) by \(Z+AZ+BZ\) until its dimension stops increasing. This gives an exact finite test. In particular an irreducible pair of matrices in this range must have \(A^2v=0\) already. A nonzero \(d\) would generate the entire space, contradicting \(ux\ne0\).

The quotient makes \(uM_Wd=0\) hold even when \(W\) contains \(BBB\). This extension is a constraint on a proposed observable. The arithmetic formula gives only a delay greater than six for these additional words, and this quotient need not respect other event matrices or temporal pullback.

## The first possible failure in dimension five

If \(BH\not\subseteq H\) in dimension five, equality holds in the dimension bounds. Then \(D=\langle d\rangle\), since \(d=0\) would make every positive block kill \(x\). A basis is
\[
                  v,\ x,\ d,\ Bd,\ B^2d.
\]
Write \(B^3d=a v+b x+h\), with \(h\in H\). The coefficients \(a,b\) cannot both vanish. As \(uv=0\) and \(AK\subseteq H\),
\[
          uB^3d=b\,ux,\qquad uAB^3d=a\,ux .
\]
At least one of the two rows with middle words \(BBB\) and \(ABBB\) in \(U W A A V\) must therefore be accepted. Their decimal realizations are \(11111137873110001\) and \(1111111378731100011\). I checked only input times zero through 100 of these two rows. Both remained nonfree throughout that interval.

For sharpness let \(A\) send \(v\) to \(x\), \(x\) to \(d\) and the remaining basis vectors to zero. Let \(B\) kill \(v,x\), send \(d\) to \(Bd\), \(Bd\) to \(B^2d\) and \(B^2d\) to either \(x\) or \(v\). Take \(u\) to select the \(x\) coordinate. The three block actions preserve \(H=\langle d,Bd,B^2d\rangle\) and send \(x\) into \(H\), so all of (1) holds. Each choice realizes exactly one of the two nonzero readouts above. This proves sharpness for the local equations. It supplies no survival certificate for either row.

Run `python -B -m research.insertion_module` from the repository root to check both examples and the smaller invariant cases.
