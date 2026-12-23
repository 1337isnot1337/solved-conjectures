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

**Full Lean verification of the upper bound.** [Erdos609Full.lean](Erdos609Full.lean) proves `Erdos609ShortOddCycles.erdos609_short_odd_cycle_64` for every $k\ge1$ and every edge colouring as stated above. Its covering form, `exists_short_odd_cycle_of_cover_64`, allows the colour graphs to overlap, provided they cover every pair of distinct vertices. The odd cycle is a `SimpleGraph.Walk.IsCycle` in a single colour. Neither theorem assumes a probability bound or a result from the written proof. The verification concerns the upper bound. The growth order remains open.

### Formal argument

- For $1\le k\le13$, the order of the graph already suffices. If no colour contains an odd cycle, parity from a chosen representative of each connected component gives an injection into the $k$-bit strings.
- For $k\ge14$, the [moment estimate](Erdos609Moment.lean) applies to any finite nonempty box of independent uniform coordinates. The [weight selection](Erdos609Weights.lean) uses the change of variables $T_j=U_j/w_j$ and integrates over the smaller cube where $e^{-k}<U_j\le1$. This bounds the reciprocal weights $X_j=U_j^{-2}$ by $e^{2k}$. In the product over all colours the truncated domain has volume at least $3/4$. The integral of the sum of the exponential scores over all vertices is strictly less than $(3/4)e^{17k/8}$. Hence a single choice works at every vertex. The [numerical estimates](Erdos609Estimates.lean) prove these inequalities for the whole range.
- To keep all $w_j$ positive even across components, the graph argument takes $w_j^2$ to be the larger of $b_{xj}$ and $\delta=q^{32k^2}$. For the two summands $a,b$ of $b_{xj}$, one is at most $\delta$. Therefore $\max(\delta,a+b)\le |a-b|+2\delta$. Since $\delta X_j\le 1/400$, this still gives the factor $200/199$. The resulting cost is at most $1309/7960$.
- The [patch](coefficient-64.patch) generalises the existing signed labels to real square roots of weights and raises the dimension lemma's cost allowance to $1/6$. In the coordinate proof the diagonal error is at most $3/16$ and the other error factor is at most $2/5$. Iterating the frame bound gives a constant below $2+1/40$, whose product with $2/5$ is less than $1-3/16$. The original kernel and dimension arguments then apply.

### Reproduction

The [verification script](verify_64.py) reads eight support modules from [the published source at `771568fb`](https://github.com/1337isnot1337/solved-conjectures/tree/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/Erdos609ShortOddCycles). It patches three of them in a temporary directory. The five unchanged modules provide the graph, tensor, Clifford, block and Cauchy lemmas. The script compiles these eight and the four research modules with warnings as errors. It also reads both theorem types from the published `Main.lean` and checks that the new proofs inhabit those types with only the coefficient changed.

Use a checkout containing this research revision and commit `771568fb6027580e55cb890dc08eb4b76682cced`. If that commit is missing from a shallow clone, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced`. From the repository root, with Python 3.10+ and the pinned Lean toolchain, run the following. The cache step is only needed if Mathlib is not already built.

```sh
cd lean
lake exe cache get
lake env python3 -I -B ../research/erdos-609-short-odd-cycles/verify_64.py
```

The local run used Lean 4.35.0 and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects unexpected axiom reports and runs `leanchecker` on all twelve proof modules. The shared package is unchanged. This research result awaits independent mathematical review.
