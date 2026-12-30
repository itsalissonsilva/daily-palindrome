# Transport across a spatial cut

[Temporal complexity](TEMPORAL_COMPLEXITY.md) · [Reverse-and-add](REVERSE_ADD_CLASSIFICATION.md)

## 1. Choosing units

Choose input and output lengths $m,n\le L$ and column cut $k$ in the convolution of an endpoint pair. Let $M_{m,n,k}$ be the acceptance matrix indexed by left halves and right continuations, with illegal pairs assigned zero. Put
$$I_F(t,L)=\max_{m,n\le L,k}\operatorname{rank}_K M_{m,n,k}(F^t).$$
These fixed-shape ranks are bounded by the unbounded Hankel rank. Conversely the Hankel rank of the series truncated at $L$ is at most $O((L+1)^3)I$ by summing over triples of lengths and cuts, extending each block by zero. Here track lengths are fixed by the blank positions. Rank counts linear coordinates. Measuring information in bits instead gives $\log_2 I$ for nonempty relations.

For one nonzero matrix let $D$ count distinct rows, $r$ its field rank and $C$ deterministic interactive communication cost in bits when one party knows each half. Then
$$r\le D\le 2^r,\qquad \log_2 r\le C\le\lceil\log_2 D\rceil+1.$$
Select $r$ independent columns to distinguish rows. Protocol leaves are monochromatic rectangles, so acceptance is a sum of at most $2^C$ rank-one matrices. Sending the row index suffices. A deterministic streaming verifier needs $D$ distinguishable states at the cut. A minimal linear verifier needs $r$ coordinates there. For a synchronous deterministic producer, distinct residual output functions require distinct states after a prefix. Such a producer may fail to exist if the first output is the final input bit, though verification only requires remembering the claimed bit. Broadcasting the first bit has arbitrarily long reach in the other direction with just one remembered bit.

## 2. Transport theorem

At times $t_j\to\infty$ suppose a cut carries messages $\mathcal B_j$ in accepted pairs $u_i v_i$. Require that crossing the halves fails for every pair of distinct indices, or after ordering the messages for every $i<k$ in $u_i v_k$. The minor is identity or triangular with unit diagonal. Thus $r_{t_j}\ge|\mathcal B_j|$ over every field. With common lengths and cut this also bounds $I_F(t_j,L_j)$ from below.

For deterministic maps it suffices to fix the right input and vary the left input so the right output distinguishes the messages. Crossing leaves the original input and a wrong output. Exchanging sides works as well. With at most $m_j$ messages per received output, select representatives. Grouping lengths or positions in a polynomial range loses only another polynomial factor. If $\log|\mathcal B_j|\ge s d_j-o(t_j)$, $d_j/t_j\to v>0$ and $\limsup\log m_j/t_j\le\delta$, taking logs gives
$$\limsup_t\frac{\log r_t}{t}\ \ge\ sv-\delta.$$
Whenever the exponent exists this holds for $h$. A subsequence alone gives no liminf bound.

For a finite prefix code with tile lengths $l_i$, the number of length-$d$ concatenations grows at rate $\log\rho$ along admissible lengths, where $\sum_i\rho^{-l_i}=1$. Divide the lengths by their gcd. The companion recurrence is primitive since the allowed return lengths have gcd one. Its Perron root gives the claimed rate after rescaling. A bounded change in length enforces the residue condition. [Folded transport](REVERSE_ADD_CLASSIFICATION.md) uses aligned tiles. [Stack transport](TEMPORAL_COMPLEXITY.md) uses the entropy of a regular suffix language. Sending a prescribed long word alone supplies just one message.

## 3. Approximation and fields

For an identity minor of size $N$ over the reals, an approximation of squared Frobenius error at most $\epsilon^2N$ on that minor has rank at least $(1-\epsilon^2)N$. On the kernel of a rank-$d$ approximant the error acts as identity, contributing at least $N-d$ in an orthonormal basis. Thus relative error measured on the transported part preserves the exponential rate. This gives no such conclusion for error averaged over all pairs.

With fixed entrywise tolerance the identity minor itself admits rank $O(\epsilon^{-2}\log(2N))$. Use a Gram matrix of independent vectors of $k$ random signs divided by $\sqrt{k}$. Each off-diagonal correlation exceeds $\epsilon$ in magnitude with probability at most $2e^{-k\epsilon^2/2}$ by the exponential moment bound $\cosh x\le e^{x^2/2}$. A union bound proves existence for this minor. Approximating the whole graph requires a separate argument.

For $x,y\in\{0,1\}^m$ the Boolean matrix $x\cdot y\bmod2$ has rank $m$ in characteristic two by coordinate factorization and a unit minor. Over the rationals its rank is $2^m-1$. The nonzero rows are half the differences of the constant character and distinct Walsh characters, independent by orthogonality. This example concerns a single Boolean relation. Field dependence of the exponent of a particular arithmetic map is a further question.

The bound applies the elementary communication rank argument. [Goles and collaborators](https://repositorio.uchile.cl/bitstream/handle/2250/125510/Goles_E.pdf?sequence=1) study communication problems for cellular automata. Their prediction problem differs from verification of the full synchronous graph. Pure deletion shows that exponential rank growth alone does not imply universality.
