# Linear tests for large and small heat averages

**Source update, 29 December.** [Theorem B in the 22 December version](https://arxiv.org/pdf/2612.15441v4#page=5) claims a dimension-free estimate that would exclude the failure scenario below. The [source comparison](SOURCE-UPDATE.md) explains the effect on these 14 December notes.

[Issue 2452](https://github.com/1337isnot1337/solved-conjectures/issues/2452) · [ProofAtlas 451](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-dimension-free-ball-maximal-weak-11) · 14 December 2026

This is a second necessary condition for failure of the dimension-free bound. It uses [the independent endpoint estimate (2) and finite message estimate (3)](heat-oscillations.md). Those two estimates are for heat averages and do not use a comparison with balls. This argument alone does not settle the conjecture. This note has had author checks only, with no Lean verification.

## The dimension lower bound

As in [the first note](heat-oscillations.md), let $F_i=H_{t_i}f$ for any finite time grid in $[1,2]$ on a probability torus, with $f\ge0$ of mean $m>0$. Let $F=\max_i F_i$ and suppose

```math
\Pr(F>1)>0.99,\qquad \|\log^+F\|_2\le 10,\qquad T=\log(1/m).
```

**Theorem 2.** Suppose a measurable subset $E$ of probability at least $1/10$ admits vectors $u(x)\in\mathbb R^D$ and fixed affine functions $\ell_i$ on $\mathbb R^D$, one for each time, such that for every $x\in E$ and every index,

```math
F_i(x)\ge m^{1/4}\ \Longrightarrow\ \ell_i(u(x))>0,\qquad
F_i(x)\le m^{1/2}\ \Longrightarrow\ \ell_i(u(x))\lt0 .
```

For all sufficiently large $T$, necessarily

```math
D\log(2D)\ge cT^2
```

for an absolute $c>0$, taking $D\ge1$. No margin or norm assumptions are needed. Equivalently this gives a lower bound of order $T^2/\log T$ for the sign rank of the partial matrix of prescribed signs, with an additive one allowed when passing from affine to linear tests. There are only finitely many different rows of prescribed signs, so this assertion makes sense even for an uncountable $E$.

There is no assumption about the ordering of the tests. In particular the peak count by itself would be insufficient here. Even a scalar test input with arbitrary coefficients indexed by time can give arbitrarily many alternations.

## What a short description would imply

Write $i(y)$ for the first winning index, $e_i(y)$ for its indicator, $h=1/T$ and $p_i(z)=H_he_i(z)$. In this section $z$ is uniform and the law of $X$ given $z$ is one heat step of duration $h$.

Suppose that, using $z$ and a message $b(z,X)$ of at most $N$ bits, a recipient can specify a subset $A$ of time indices. Suppose the following holds for every $x\in E$ and almost every $z$, when the message uses $X=x$.

* All indices with $F_i(x)\ge m^{1/4}$ belong to $A$.
* The total $p(z)$ mass of included indices with $F_i(x)\le m^{1/2}$ is at most $1/50$.

Use an extra bit if needed to specify the empty set outside $E$, counting that bit in $N$. Assume all encoding and decoding maps are measurable. We claim $N>10^{-6}T^2$ for sufficiently large $T$.

Indeed, apply (3) of the first note to this message. The random set $A$ is conditionally independent of $Y$ given $z$. By (2) applied at time $h$,

```math
\begin{aligned}
\Pr(i(Y)\in A)
&=\mathbb E\sum_{i\in A}p_i(z)
\\ &\le 1/50+\sum_i\int (H_{2h}e_i)1_{\{F_i>m^{1/2}\}}
\\ &\le 1/50+C\sqrt T\, m^{1/4}.
\end{aligned}
```

In the other direction the supporting inequality from Section 5 of the first note gives

```math
\Pr(i(Y)\in A)\ge
\Pr(X\in E)-0.01-
\frac{4}{T}\left(11\sqrt{2N\log 2}+hN\log 2\right).
```

For $N\le10^{-6}T^2$ the last subtracted term is less than $0.052$. The resulting lower bound exceeds $0.038$, a contradiction for large $T$. This proves the claim about descriptions.

## Encoding linear tests

Here is a direct version of the geometric argument, using the classical method of [cuttings for hyperplanes](https://www.cs.princeton.edu/~chazelle/pubs/cuttings.pdf). The dependence on $D$ matters, so the details of the counting argument are included.

For each prescribed row on $E$ choose one feasible vector. This makes the choice measurable, since it depends only on the finite sign data. Perturb the finitely many representatives off all the nonconstant zero hyperplanes without changing any prescribed sign. Choose a box containing all representatives in its interior. Constant tests are dealt with by including the positive ones and omitting the rest.

Fix $z$. For a closed simplex $S$ consider the set of indices for which $\ell_i$ takes both strictly positive and strictly negative values on $S$. We call this crossing $S$. There is a list of

```math
M=2^{20}(D+1)^4
```

sampled indices meeting every such crossing set of $p(z)$ mass greater than $1/50$. Repetitions are allowed.

To verify this, on $s$ indices there are at most $(1+2s)^D$ ternary patterns of signs at a point. Indeed a face of the hyperplane arrangement has affine hull specified by $j$ independent tight equations, and its relative interior is a region in dimension $D-j$ of the remaining arrangement on that hull, ignoring equations vanishing identically there. The usual region bound $\sum_{r=0}^{D-j}\binom{s-j}{r}$ follows by adding one hyperplane at a time and counting split regions on that hyperplane. Summing over the choices of $j$ equations gives at most $\sum_{a=0}^D 2^a\binom{s}{a}\le(1+2s)^D$. A simplex crossing pattern is determined by the signs at $D+1$ vertices, so there are at most $(1+2s)^{D(D+1)}$ such patterns.

Take two independent samples of size $M$ from $p(z)$. If the first misses some crossing set of mass greater than $1/50$, choose one such set. With probability at least $1/2$ it occurs at least $M/100$ times in the second sample, by the binomial variance bound. Condition instead on the pooled sample and randomly choose half its positions for the first sample. Any fixed pattern occurring at least $M/100$ times has probability at most $2^{-M/100}$ of lying entirely in the second half. Thus the probability of missing any heavy crossing set in the first sample is at most

```math
2(1+4M)^{D(D+1)}2^{-M/100}\lt1 .
```

For the last inequality use $\log_2(1+4M)\le23+4\log_2(D+1)\le27(D+1)$. Since the ground set is finite, choosing the lexicographically first successful list is measurable in $z$. The recipient can choose the same list from $z$.

Cut the box by the sampled nonconstant hyperplanes and take closures of full-dimensional cells. Each cell uses at most $M+2D$ inequalities. Subdivide each cell into simplices by taking the convex hulls of barycenters of maximal flags of nonempty faces, including the whole cell. This covers the cell by induction, coning the subdivision of its boundary to its barycenter. There are at most $(M+2D)^D$ flags per cell. At each descent the next facet of the current face is obtained by imposing equality in one of the original inequalities that is not identically tight there. Thus a sequence of $D$ choices specifies the flag. There are at most $(1+2M)^D$ cells.

Send the index of any resulting simplex containing the representative, using a fixed order to break ties. No sampled hyperplane crosses this simplex, so its crossing set has mass at most $1/50$. Include an index if its test is positive somewhere in the simplex. All required positive indices are included. An included required negative must cross the simplex because the representative itself has negative sign. This yields exactly the description just ruled out unless

```math
1+\left\lceil\log_2\left((1+2M)^D(M+2D)^D\right)\right\rceil
>10^{-6}T^2 .
```

The left side is $O(D\log(2D))$, proving Theorem 2.

## What remains open

The proof would also handle any family of tests admitting short descriptions with the stated one-sided error under the conditional weights. No such general description for heat averages is known to this argument. In particular, analyticity in the time parameter alone supplies no dimension-free bound on the sign rank at the required gap. Theorem 2 excludes counterexamples admitting low-dimensional linear tests on even a tenth of the torus under the normalization above. It does not exclude unrestricted counterexamples.
