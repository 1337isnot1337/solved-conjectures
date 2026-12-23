# A bound of 64 times the square of the number of colours

**Theorem.** For every integer $k\ge1$, every $k$-colouring of the edges of the complete graph on $2^k+1$ vertices contains a monochromatic odd cycle of length at most $64k^2$.

This is a constant improvement for [#1371](https://github.com/1337isnot1337/solved-conjectures/issues/1371), [Erdős and Graham, question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12). The asymptotic order in [Erdős 609](https://www.erdosproblems.com/609) remains open here. The [earlier proof](quadratic-upper.md) and its [published version](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-609-short-odd-cycles/PROOF.md) give $16384k^2$. The [existing Lean verification](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-609-short-odd-cycles/FORMALIZATION.md) applies to that earlier bound.

The main change is a stronger exponential moment, obtained by integrating first over the coordinate with largest weighted value. We also keep a larger cost allowance in the dimension argument. References to sections below are to [the earlier proof](quadratic-upper.md).

## Cost allowance in Section 1

Under the hypotheses on the isometries and factorisations there, the dimension bound still follows when $\max_x\sum_i r_{ix}\le1/6$. Indeed, for the block diagonal matrix $L$ the singular values in the block at $x$ lie between $\prod_i (1-r_{ix})\ge1-\sum_i r_{ix}$ and $\prod_i(1+r_{ix})\le\exp(\sum_i r_{ix})$. Thus

```math
\frac56 \|z\|\le \|Lz\|\le e^{1/6}\|z\|\le\frac65\|z\|.
```

For the Gram matrix $G$, the same expansion and partial trace estimate give
```math
\|L-G\|\le\left(\max_x\prod_i(1+2r_{ix})-1\right)\|G\|
\le(e^{1/3}-1)\|G\|\le\frac25\|G\|.
```

Specifically the two squared sums for $A_S$ and $B_S$ in Section 1 are each bounded by the product-minus-one factor times the squared norm of the input. Cauchy–Schwarz gives the displayed bound. It follows that $`\|G\|\le2`$ and $`\|L-G\|\le4/5<5/6`$. Hence $G$ has trivial kernel, which forces the number of vertices to be at most $2^k$ by the same dimension count.

## Moment bound replacing Section 2

Take finitely many nonnegative coefficients $b_i$ with at least one positive. Drop any zero terms. Let $X_i$ be independent on $[1,\infty)$ with $\Pr(X_i>t)=t^{-1/2}$ for $t\ge1$. Put

```math
Y=\frac{\sum_i b_i X_i}{\max_i b_i X_i},\qquad
w_i=\sqrt{b_i},\qquad T_i=(b_i X_i)^{-1/2}.
```

**Lemma.** $\mathbb E e^{Y/2}\le15/4$.

The $T_i$ are independent uniforms on $[0,1/w_i]$. With $t=\min_i T_i$, we have $Y=\sum_j(t/T_j)^2$ almost surely. First bound the integral

```math
C=\int_1^\infty (\exp(1/(2s^2))-1)\,ds
=\sum_{j\ge1}\frac{2^{-j}}{j!(2j-1)}
\le \frac12+\frac{e^{1/2}-3/2}{3}<\frac59.
```

Termwise integration follows by nonnegativity. Write $a_0=4/9$ and $h=1/\max_i w_i$. For $0<t\le h$, integrating a nonminimum coordinate over values at least $t$ gives

```math
w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du
\le 1-w_jt+Cw_jt\le 1-a_0w_jt.
```

Here one integrates the constant term and uses $s=u/t$ for the excess. Split the joint integral according to the index of the minimum. Ties have probability zero. The minimum contributes the factor $e^{1/2}$ and density $w_i$. The other integrals already impose the minimum condition, so no conditioning factors are needed. Thus

```math
\begin{aligned}
\mathbb E e^{Y/2}
&=e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}
  \left(w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du\right)\,dt
\\ &\le e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}(1-a_0w_jt)\,dt
\\ &=\frac{e^{1/2}}{a_0}\left(1-\prod_i(1-a_0w_i h)\right)
\le\frac{15}{4}.
\end{aligned}
```

The equality on the last line uses the derivative of the product. All its factors are nonnegative on this interval.

### A second derivation of the integral estimate

The [Lean proof](Erdos609Moment.lean) works directly with the uniform coordinates. It bounds the contribution of a nonminimum coordinate without using the infinite series. For $0\le x\le 1/2$, the degree-two Taylor estimate gives $e^x\le 1+x+2x^2/3$. Thus for $0<t\le u$,

```math
e^{t^2/(2u^2)}\le 1+\frac{t^2}{2u^2}+\frac{t^4}{6u^4}
=\frac{d}{du}\left(u-\frac{t^2}{2u}-\frac{t^4}{18u^3}\right).
```

The primitive is $4t/9$ at $u=t$ and at most $1/w_j$ at $u=1/w_j$. This gives the same factor bound $1-4w_jt/9$ after multiplying by the density $w_j$. Each choice of minimum index contributes a product integral over the remaining coordinates. Counting ties in multiple terms preserves the upper bound.

## Parameters for Sections 3 and 4

For $1\le k\le13$, we have $2^k+1\le64k^2$. If every colour were bipartite, a choice of bipartition in each colour would distinguish all vertices by $k$ bits. This is impossible, so an odd cycle exists and the order bound suffices.

Let $k\ge14$ and suppose there is no monochromatic odd cycle up to length $64k^2$. Set $N=2^k+1$, $a=1/(13k)$ and $q=e^{-a}$. As in Section 3 at least one of the two double-cover distances $d_\pm(x,z)$ exceeds $32k^2$ for each colour and each pair $x,z$. Otherwise the projected paths would give a monochromatic odd closed walk of length at most $64k^2$.

Take the same independent weights $X_{iz}$ indexed by colours and centres, shared by all vertices within a colour. At each vertex $x$ and colour $i$ apply the lemma over centres $z$ with coefficients $b_{xz}=q^{d_+(x,z)}+q^{d_-(x,z)}$, taking $q^\infty=0$. The centre $x$ has coefficient at least one. Write $M_{ix}$ for the maximum weighted coefficient and $Y_{ix}$ for the ratio from the lemma.

The probability of some weight exceeding $e^{2k}$ is at most $kNe^{-k}$. For each fixed $x$ the ratios are independent across colours. By the lemma and Markov's inequality, the probability that some vertex has $\sum_i Y_{ix}>17k/4$ is at most $N((15/4)e^{-17/8})^k$. Both bounds are below $1/4$ at $k=14$ and decrease thereafter. Indeed $N$ grows by a factor below two per step, and $e>27/10$, $e^{17/8}>83/10$. Fix a choice avoiding both failures.

Suppress the colour index. The smaller summand of every $b_{xz}X_z$ is at most
```math
e^{2k}q^{32k^2}=\exp(-6k/13)<1/400.
```

At a maximising centre the absolute difference of the summands is thus at least $M_x-1/200$. As $M_x\ge1$, the signed label norm $n_x$ is at least $(199/200)M_x$. Consequently the Section 3 ratio $R_{ix}$ is at most $(200/199)Y_{ix}$.

The exact factorisation of Section 4 applies unchanged. Its cost summed over colours at each vertex is at most

```math
\sinh(1/(26k))\frac{200}{199}\frac{17k}{4}
\le\frac{1001}{1000}\frac1{26}\frac{200}{199}\frac{17}{4}
=\frac{1309}{7960}<\frac16.
```

Here $\sinh x/x\le(1-x^2)^{-1}$ for $0<x<1$ by the power series. The strengthened dimension bound gives $N\le2^k$, a contradiction.

## Verification

Run `python3 -I -B research/erdos-609-short-odd-cycles/check_coefficient.py` from the repository root. The [checker](check_coefficient.py) uses rational Taylor bounds for the exponentials, verifies the two probability estimates and their monotonicity, and checks the small cases and the cost.

**Partial Lean verification.** For any nonempty finite list of positive weights, `Erdos609Moment.uniform_moment_le` proves integrability and the bound $15/4$ for the exponential moment of $\sum_j(\min_i T_i/T_j)^2$ at parameter $1/2$. The integral uses the box of independent uniforms above and its normalising density $\prod_i w_i$. The reduction to that box from the original weights, the other sections and the complete $64k^2$ conclusion remain written arguments. There has been no independent mathematical review.

To check the standalone research module, run the following from `lean/` with the pinned Mathlib dependencies available.

```sh
mkdir -p .lake/build/lib/lean
lake env lean -j2 -M4500 -DwarningAsError=true -R ../research/erdos-609-short-odd-cycles \
  -o .lake/build/lib/lean/Erdos609Moment.olean \
  ../research/erdos-609-short-odd-cycles/Erdos609Moment.lean
lake env leanchecker -v Erdos609Moment
```

The axiom reports for `moment_integral_le` and `uniform_moment_le` list only `propext`, `Classical.choice` and `Quot.sound`.
