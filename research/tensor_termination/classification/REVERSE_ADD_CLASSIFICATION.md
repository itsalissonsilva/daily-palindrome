# Reverse-and-add, transport and survival

I found a binary language in which four additions insert one symbol at the outside and preserve an arbitrary word of mirror sums. Its shortest member belongs to the orbit of 22. The same construction gives an infinite avoidance certificate and an exponential lower bound for the size of the exact endpoint representation. In a separate ternary calculation I keep the width fixed and discard overflow. Independent symbols still cross a cut at a positive rate.

For decimal 196 I obtained two finite lower bounds. A deterministic reader of mirror sums whose invariant excludes all palindromes needs **at least 44 states**. If the invariant only has to exclude rows with no carry, the lower bound is **39 states**. Neither calculation decides whether 196 reaches a palindrome.

## 1. State, observation and rank

The ordinary map is $T_b(x)=x+\operatorname{rev}_b(x)$ on positive integers, using canonical digits at every step. Digit indices begin at the units end. For a width $L$ let $p_i=d_i+d_{L-1-i}$. I consider two encodings, with an even end marker or an odd end marker bearing the center digit in both.

* The **pair encoding** reads $(d_i,d_{L-1-i})$ from the outside in, through $\lfloor L/2\rfloor$ pairs. This is lossless and a palindrome is a regular test. In the palindrome-killed graph I require that times $0$ through $t$ all avoid palindromes.
* The **sum encoding** reads $p_i$ instead. This is a quotient since the next integer depends only on that row. It loses the current palindrome predicate. For instance 13 and 22 both have the single sum 4 in decimal. In the carry-killed graph I require that each input at times $0,\ldots,t-1$ has some sum at least $b$, including the doubled center if present. The first such column encountered by the carry scan generates a carry. A carry-free input would give a palindrome.

The [earlier temporal calculation](../../TEMPORAL_GROWTH.md) uses the second convention. Its killed finite-time ranks cannot simply be read as ranks of the first convention. For example $29+92=121$ survives one carry test and fails the palindrome test. Positive-time avoidance in decimal admits a separate [all-time equivalence](../../../formal/Continuum/Criterion.lean).

I pair input and output symbols until the input pairs end. A terminal column records the input end, any remaining output symbols and the output end. The Hankel matrix has paired prefixes as rows and paired continuations with one terminal column as columns. Entries indicate acceptance. Ranks here are over an arbitrary field. The side of the cut containing the terminal column may receive up to $\lceil t/2\rceil$ surplus pairs, but all the distinguishing blocks below fit inside the paired part.

One folded step is synchronous with bounded final output. For an unchanged width S the bond stores two carries. For growth G it also stores one pending digit. A strip of sums $w$ takes a low carry $u$ from its left and a high carry $v$ from its right. Scan $w$ and its reverse with $a+c=y+bc'$ and index the resulting digit strings $\ell_i,h_i$ by the same pair position in $w$. The outgoing low bit is at the right and the outgoing high bit at the left. The emitted sums are

$$
S_i=\ell_i+h_i,\qquad
G_i=\ell_i+h_{i-1},\qquad h_{-1}=p.
$$

Here $p$ is the pending digit and the last $h_i$ is passed to the next strip. The ordered pairs themselves are obtained by omitting the addition in each formula. On the exterior G starts with $p=1$. A finite reader can guess the high bit at the next cut and check the prescribed high output, closing with the true center. For a center consisting of zero or one input digit, normalize its doubled value with the incoming low carry, check the outgoing high carry, and append the pending high digit inside the center on G. At a fixed even end the two carries must agree. The carry equations from the units end give a unique accepting path. Tests of legal first digits, the center, and the terminal conditions cost finite extra state.

Width never decreases. In composing endpoint graphs the intermediate surplus has length at most that of the final surplus. Sum over intermediate symbols in paired columns, then over the intermediate end and surplus at the terminal, reading that surplus against the corresponding final symbols. Every valid endpoint has a unique intermediate row. The [terminal contraction proof](../../TEMPORAL_BOUNDS.md#the-exponential-rate) therefore gives $r_{t+s}\le r_t r_s$ for the full and killed versions of each encoding. For the nonempty graphs below $h=\lim_t t^{-1}\log r_t$ exists. A fixed integer width taken alone always gives a finite system. The fixed-width statements below use one rule simultaneously on all padded widths, with each orbit retaining its own width.

The lower bounds also apply when the two folded words each carry their own center marker and surplus symbols are serialized with blanks as in [the general rank convention](TEMPORAL_COMPLEXITY.md). Every displayed cut is before either end marker, so the same prefixes and expanded continuations give the same minor. The proof for that convention uses padding to compose the graphs. I do not identify the two exact rank sequences.

**Finding the translating words.** I fixed a schedule of $a$ steps with $g$ growths. At one spatial cut record both carry bits per step, the pending digit at each G and the previous original sum. There are at most $(2b-1)4^a b^g$ vertices. An edge chooses the next original sum and all incoming high bits at the next cut. Apply the strip equations to that one position through the temporal layers, checking every high exit against the current vertex, and require the last emitted sum to equal the previous original sum. Store the newly chosen original sum for the next edge. A loop produces a word whose output is its last symbol followed by all but its last symbol. Multiple loops at the same vertex concatenate. The remaining problem is to realize the vertex data in an actual finite word. For binary I found an exact center and stem, and for the fixed-width rule I use guards. The [transport principle](INFORMATION_TRANSPORT.md) then turns distinct continuations into a rank bound.

**What folding changes.** In ordinary units-first digit order the one-step paired endpoint rank is already infinite. At width $2m$, $m\ge3$, choose the high half fixed. Set the outer sum to 1 with a leading 1, the innermost sum to $b$ with digits $1,b-1$, and the next outward sum to zero. Set each remaining high digit to zero and vary its low partner arbitrarily. The central carries are isolated by the zero pair. They make the two outputs at that pair unequal, and the input has unequal exterior digits. The $b^{m-3}$ distinct high output halves copy the free low digits in reverse order. At the middle cut the high input is fixed, so crossing any two continuations rejects. This gives the same one-step lower bound with actual palindrome killing. In particular folding changes the class of finite readers available for these endpoints. No one-way letter-synchronous change of alphabet with bounded final delay can implement this reordering.

## 2. A binary invariant with an arbitrary internal word

In this section numerals such as 21 denote **strings of pair sums**, with one character per sum. For an even row write only the exterior half. Define the prefix code

~~~text
1     0002121     0012021     0211121     01022211     02012021
~~~

Let $W$ be any concatenation of these words, including the empty word. Then

$$
21\,W\,0 \ \xrightarrow{\ GSGS\ }\ 21\,1\,W\,0.
$$

All inputs and intermediate outputs avoid palindromes. The assertion applies to every legal digit splitting.

**Proof.** In each line below the middle strip is the entire concatenation, the center is written in full as symmetric raw sums, and the triples are $(u,v,p)$ for each tile. The symbol $\ast$ indicates S. The center is the part left after the stem and all complete tiles have been cut away from both ends.

| Step | Stem | Join | Full center before step |
|:---|:---|:---|:---|
| G | 21 | $(1,0,1)$ | 00 |
| S | 10 | $(0,1,\ast)$ | 202 |
| G | 21 | $(1,0,1)$ | 020 |
| S | 10 | $(0,1,\ast)$ | 2112 |

Each stem sends the required low bit and pending digit to the tile region, and its high exit gives the stated branch. For each tile and each phase the two outgoing bits and the pending digit when applicable agree with the incoming data at the opposite cut. The strip equations therefore concatenate exactly. For example the tile 0002121 passes successively through 2001110, 0102221 and 2111220 to 1000212. The [checker](reverse_add/check.py) verifies all 24 tile steps and checks that each final word is 1 followed by the original tile without its last symbol. Since every tile ends in 1, the same statement holds for their concatenation.

For the center, normalize the full raw sums from the low end with $u$, checking the exit $v$. On G append the pending digit at the high end, then refold. The four center outputs are 202, 020, 2112 and 1001. The final center supplies the last 1 needed to restore $W$, giving the displayed return even for empty $W$. At every phase the stem has an odd sum, so the digits cannot be palindromic. The stem or center has a sum at least two, so no carry test kills the family either.

The empty word gives the folded row of $35=100011_2$, the first iterate of $22=10110_2$. Taking all legal splittings of the four phase languages, and adding the isolated seed 22, gives a forward-invariant regular language **in the folded pair encoding**. Indeed each phase uses a fixed stem, the Kleene star of six fixed tile images and a fixed center. The digit pairs map to sums letter by letter. The width increases by two every four steps and the numbers grow strictly, so the paths escape.

### No ordinary regular invariant through the same seeds

**Theorem.** In any base, if an orbit has arbitrarily long runs of trailing zeros, no palindrome-free forward invariant containing it is the support of a finite-dimensional linear representation on ordinary digits over any field. In particular there is no ordinary regular inductive invariant through **22 or any member of the binary family above**.

Write ordinary words most significant digit first. If $u$ begins with a nonzero digit and $j\ge |u|$, then $u0^j$ adds to its reverse without carries. Its first output is a palindrome, so it cannot belong to a palindrome-free forward invariant. Now choose orbit words $u_i0^{j_i}$ with strictly increasing $j_i$ such that $j_i\ge |u_k|$ for all $k<i$. Suppose a series $f$ is nonzero on the orbit and vanishes on all one-step hits. The matrix

$$
\left(f(u_i0^{j_k})\right)_{i,k=1}^N
$$

is lower triangular with nonzero diagonal for every $N$. A dimension-$D$ linear representation factors it at the cut after $u_i$ through dimension $D$, which is impossible for $N>D$. Reversing the reading order transposes the argument. Regular support is excluded since a deterministic recognizer supplies a linear representation of its indicator. The proof also excludes nonzero-on-orbit weighted witnesses that vanish on all one-step hits, without any closure assumption on their support.

For the binary family, after $4n$ additions the folded row begins with $2\,1^{n+1}$. At the next addition the exterior 2 emits zero and sends a carry. Every one in the run passes it and emits zero. The resulting integer has at least $n+2$ trailing zeros. This proves the required unboundedness, including the orbit of 22 after its first step. It gives a certificate separation for a single arithmetic map under two natural digit orders. For 196 unbounded trailing zeros would give the same obstruction in ordinary decimal digits, but the conditional argument does not prove unboundedness there.

**Rank.** Let $f_n$ count concatenations of length $n$, where $f_0=1$ and negative indices give zero. Unique decoding gives

$$
f_n=f_{n-1}+3f_{n-7}+2f_{n-8}\quad(n\ge1).
$$

Put $n=\lfloor t/4\rfloor$. Use $W=X1^n$ for each code word sequence $X$ of total length $n$. Cut immediately after $X$. At time $4n$ the next $n$ symbols on the other side of the cut are exactly $X$. For the remaining phases the tile images still determine $X$. Equality during an intermediate phase would give equal outputs through the end of that four-step block since all joins agree. The final shifted word recovers the input by restoring the known last symbol. All initial suffixes are identical. Use a fixed split for each sum when testing digit-pair endpoints. A crossed continuation keeps the input and changes the output, so the submatrix is the identity.

Thus at width $4n+6$, for full and killed graphs in both encodings,

$$
r_t\ge f_n,\qquad h\ge \tfrac14\log\rho,\qquad \rho^8=\rho^7+3\rho+2,\quad \rho>1.
$$

The exponential inequality follows by bounding the first eight positive counts below by a common positive multiple of $\rho^n$ and applying the recurrence. These ranks concern many starts in a common invariant. A single trajectory through 22 does not supply this minor.

## 3. Positive transport without changing the width

Consider the padded ternary rule $x\mapsto (x+\operatorname{rev}_{3,L}(x))\bmod 3^L$, with exactly $L$ digits including leading zeros. The overflow bit is discarded. All alignments use S. Consider these two tiles of mirror sums

~~~text
U = 032234
V = 20033122102441132234
~~~

They have lengths 6 and 20, distinct first symbols and common last symbol 4. Use successive low and high inputs $(1,0),(1,0),(0,1),(0,0)$. The [four strip checks per tile](reverse_add/check.py) give the same outgoing bits at the joins. Each word becomes 4 followed by the original word with the last 4 removed. For example

~~~text
032234 → 210023 → 230120 → 201241 → 403223
~~~

Each phase of $U$ contains a reset, a sum different from 2. It also contains an odd sum and a sum at least 3. These are three separate checks.

**Protection against the boundaries.** If a row contains $U^K X U^K$ in its first half, with $X$ a concatenation of the two words, discard one copy on each side at each S step. A reset in a discarded copy fixes the carry entering the remaining region independently of the original boundary. Thus after four steps the interior equals the prescribed shift. Discarding one further copy at each end leaves $U^{K-5} X U^{K-5}$ with $X$ shifted by one. With $a=\lfloor t/4\rfloor$ and $K=5a+4$ the construction protects every stage through time $t$, including the final partial cycle. The odd sums in the retained guards exclude palindromes and the high sums exclude carry-free steps.

Let $j=\lfloor t/8\rfloor$ and give $X$ length $2j$. Use the full first half $U^K X U^K$ and reflect to obtain an even padded input. At the cut after $X$, the shift $a\ge2j$ puts the entire message across the cut, starting there or one pair later. Intermediate images are injective by the same final-symbol argument as before. This gives an identity minor of size $g_j$ with

$$
g_0=1,\qquad g_j=g_{j-3}+g_{j-10}\quad(j>0),\qquad g_j=0\quad(j<0).
$$

Here $g_j>0$ for $j\ge18$, since 18, 19 and 20 are sums of threes and tens. Induction from ten consecutive positive counts gives $h\ge(\log\eta)/8$, where $\eta^{10}=\eta^7+1$ and $\eta>1$. This applies to both encodings, with and without killing. It proves exponential growth for a fixed-width rule across widths. The canonical ternary problem with overflow retained remains separate.

**Carry changes.** Replacing the initial low carry by one, which computes the padded sum plus one modulo $3^L$, preserves the whole argument. Resets screen both boundary bits. In contrast, replacing every outgoing carry by zero and keeping the column residues yields a palindrome after one step. In sum coordinates each pair then evolves by $p\mapsto 2(p\bmod b)$, and a center digit by $d\mapsto 2d\bmod b$. With padded widths including the empty word, the full endpoint test factors letter by letter and has rank one at every time. Killing at the first palindromic output gives the zero graph for $t\ge1$.

More generally, break the folded row into fixed blocks of $q$ pairs from the exterior and reset both incoming carries at every block boundary. Treat an odd center separately. Each block now evolves independently. At any time a reader can buffer a paired block and compare it with its precomputed image under that many iterations. Its state count is bounded in terms of $q,b$ alone for the full graph. This bound need not apply to the killed graph because the first common palindrome time can couple different blocks. Thus width growth alone does not account for the difference in representation size.

## 4. Decimal and hexadecimal checks

I rechecked the [earlier decimal and hexadecimal transport](../../TEMPORAL_GROWTH.md) using an independent implementation of the strip joins and ordinary integer test cases. For these bases let $\ell=8,11$ respectively. The earlier construction has a long tile of length $\ell$ and a short tile $b-1$. Under GS the two tiles translate one place inward. The exterior cycles, of periods eight and four respectively, keep every input nonfree. The [local verifier](reverse_add/check.py) checks the stem, repeated exterior block, tile transitions and a crossing at time $2\ell$ in each base.

These same minors work for **actual palindrome killing on digit pairs**. The outer sum at G is $2b-3$, which is odd. The G output begins with 1 and ends in $b-3\ne1$, so the S input is also nonpalindromic. One further exterior repeat protects the endpoint if needed. Fix one splitting per input sum. Distinct output sum suffixes imply distinct pair suffixes. Hence $h\ge(\log\rho_\ell)/2$ where $\rho_\ell^\ell=\rho_\ell^{\ell-1}+1$ and $\rho_\ell>1$. This transfer of the lower bound does not identify the ranks of the different graphs.

## 5. What a survival reader must distinguish at 196

I extended the [earlier search for incompatible prefixes](../../REGULAR_SYNTHESIS.md). The state count refers to a deterministic reader of ordinary mirror sums followed by an even end or a center digit. Its accepted set must contain the row of 196 and be closed under the exact row update. I tested two safety requirements separately.

| Forbidden rows | State lower bound | Pairwise contradictions |
|:---|---:|---:|
| Any row admitting a palindromic digit splitting | 44 | [946](reverse_add/clique.json) |
| Any carry-free row | 39 | [741](reverse_add/positive.json) |

The first condition is necessary for a palindrome-free set of integers determined solely by their folded sums. The second can be used for positive-time avoidance. A row with a palindromic representative can also have nonpalindromic representatives, so I do not equate the two conditions. These bounds impose no restriction on a reader of ordered digit pairs that distinguishes different splittings.

**Finite proof.** If two prefixes reach one state, either may replace the other before any common continuation, as often as needed. Start with a verified iterate of 196, perform a prefix exchange, then follow the arithmetic map for a specified number of steps. Repeat this process on legal rows. Induction forces all these rows to be accepted. The witnesses end at a palindromic representative in the first file, and visit a carry-free row in the second. For every recorded pair this contradicts the required safety property. Every pair of prefixes in the respective list is covered, proving the two lower bounds.

Each proof is stored as two prefix indices, an orbit time and a list of exchanged prefix lengths with subsequent addition counts. The [checker](reverse_add/check.py) reconstructs the inputs and witnesses by digit arithmetic without invoking the search. The [optional synthesis](reverse_add/search.py) starts with the 37 prefixes of [the previous checker](../../state_conflicts.py), considers prefixes of at most six sums in the first 62 orbit rows and permits up to three exchanges with bounded intervening arithmetic. I have no upper bound on the smallest successful reader. Exhausting a particular finite search would not prove that no regular invariant exists.

## Verification and sources

From this directory run

~~~text
python -B reverse_add/check.py
~~~

Verification reads the saved proofs and does not write files. Running the optional synthesis replaces the two JSON certificates. The all-time statements use the local identities and the induction above. The finite end-to-end replays test the arithmetic independently.

[Trigg's binary versum paper](https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf) already treats infinitely many palindrome-free recursive families, and [OEIS A058042](https://oeis.org/A058042) records the trajectory through 22. A [recent four-phase treatment](https://isitsolved.com/journal/5ea976b9d2ab) also studies binary templates. The calculation here uses closure under arbitrary concatenation to count distinguishable continuations. The decimal and hexadecimal growth arguments come from the existing project. I found no basis for a priority claim for the six binary words, the ternary example or the stronger finite state bounds.
