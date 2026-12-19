# A common vertex weight for cut and spectral tests

This note gives necessary conditions for [Erdős Problem 23](https://www.erdosproblems.com/23). The vector optimization and rounding are the [Goemans–Williamson method](https://doi.org/10.1145/227683.227684). Retaining a single diagonal multiplier lets one test the spectrum, the margins of the best cuts and local samples together.

## A diagonal multiplier

Give a finite loopless graph positive vertex masses $w_x$ summing to one and a symmetric adjacency matrix $W$ with entries in $[0,1]$. Assume positive degrees. Use

```math
 d_x=\sum_y W_{xy}w_y,\qquad p=\sum_x w_x d_x,\qquad
 P_{xy}=W_{xy} w_y/d_x,\qquad \pi_x=w_xd_x/p .
```

The walk $P$ is self-adjoint in $L^2(\pi)$. Write $m$ for the minimum **ordered** missed mass, twice the usual cost of a best cut. Let $F$ be the largest convex minorant of arcsine on $[-1,1]$.

There is a function $l$ on vertices such that

```math
 0\le l\le 1,\qquad P+D_l\succeq0,\qquad
 \sum_x\pi_x F(l_x)\le \pi(1/2-m/p), \tag{1}
```

where $D_l$ denotes multiplication by $l$. On the right, $\pi$ is the circle constant.

Maximize the negative edge correlation of unit vectors $V_x$ using the law $\pi_xP_{xy}$ for an ordered edge. Optimize over positive semidefinite Gram matrices with diagonal one. The identity is strictly feasible. Using multipliers $\pi_x l_x$ for the diagonal constraints gives the dual of minimizing the mean of $l$ subject to $`P+D_l\succeq0`$. Strong duality and complementary slackness give an optimizer with $PV=-D_l V$ coordinate by coordinate. The diagonal of the dual constraint is nonnegative, and $`\|(PV)_x\|\le1`$.

Set $`r_{xy}=-\langle V_x,V_y\rangle`$. Its conditional mean given the first endpoint is $l_x$. A random hyperplane through the origin gives equal signs with probability $`1/2-\arcsin(r_{xy})/\pi`$. Its expected loss is at least $m$. Conditional Jensen applied to $F$ gives (1).

Thus for any random data $R$ and real tests $g_R$ on the vertices,

```math
 \mathbb E_{R}\left[
  \sum_x \pi_x l_x g_R(x)^2+
  \sum_{x,y}\pi_xP_{xy}g_R(x)g_R(y)
 \right]\ge0. \tag{2}
```

Here $R$ may include an optimum sign cut and sampled roots. The function $g_R(x)$ may itself be a conditional mean computed using fresh samples. Use independent copies to expand the two factors. The first term then needs one distinguished vertex carrying weight $l_x$. All tests use the same multiplier.

## Combining the multiplier with scalar cuts

Now take the adjacency of a fixed graph at positive weights maximizing the minimum cut cost. The [first variation](THREE-COLOURS.md#constraints-at-a-smallest-counterexample) supplies a distribution of optimum sign cuts $f$ with expected missed degree $m$ at **each** vertex. The variation uses no colouring assumption. Put $h_f(x)=-f(x)(Pf)(x)$. Single-vertex flips give $`0\le h_f(x)\le1`$ and the expected missed degree gives $`\mathbb E_f h_f(x)=1-2m/d_x`$.

For constant degree $p$, the conditional mean of $h_f(x)$ given $l_x$ is therefore $`1-2m/p`$. For either $a=l$ or $a=1-l$ we have

```math
 \mathbb E_{x\sim\pi,f}
 \left[
 a_x h_f(x)(1-h_f(x))
 \begin{pmatrix}1& h_f(x)\\ h_f(x)&h_f(x)^2\end{pmatrix}
 \right]\succeq0. \tag{3}
```

The quadratic form is a nonnegative weight times a square. It uses at most four further neighbours of $x$. For a lower bound on the mean of any function of $l_x$ and $h_f(x)$ at fixed $l_x,d_x$, it suffices to check laws of $h$ on at most two points bracketing the prescribed mean, including the point mass there. A finite law with three or more values admits a nonzero perturbation preserving mass and mean on any three atoms. Move in each direction to the first vanishing mass, express the original law as a convex combination of the endpoints and iterate.

## A condition at every eigenvalue

For every real unit eigenfunction $u$ of $P$ with eigenvalue $s$,

```math
 (1-s)\sum_x\frac{\pi_x u(x)^2}{1+l_x}\le 1. \tag{4}
```

Indeed $`I+D_l\succeq I-P\succeq(1-s)u\otimes u`$ by (1) and the spectral theorem. Apply this inequality to $`(I+D_l)^{-1}u`$ and divide by the positive inner product with $u$. Jensen recovers the scalar Rayleigh test from (4).

For a regular triangle-free simple graph with uniform masses let $u_0=1,u_1,\dots$ be a real orthonormal eigenbasis with eigenvalues $s_i$. Set

```math
 \nu_x=\sum_{i\ge1}s_i^2 u_i(x)^2\,\delta_{s_i}.
```

Every $\nu_x$ has mass $1/p-1$ and first moment $-1$. These are the diagonal identities for $P^2$ and $P^3$ after removing the constant eigenfunction. The mass identity uses binary adjacency. The moment of degree $k$ is $`(P^{k+2})_{xx}/\pi_x-1`$. For every polynomial $b$ nonnegative on $[-1,1]$, multiply (4) by $s_i^2 b(s_i)$ and sum over $i\ge1$ to get

```math
 \sum_x \pi_x\int b(s)
 \left(1-\frac{1-s}{1+l_x}\right)\,d\nu_x(s)\ge0. \tag{5}
```

## A separate test for abelian Cayley graphs

Let $S=-S$ be sum-free in a finite abelian group with uniform measure. For a character of order $q\ge2$, let $a_i$ be the fraction of its fibre at $i$ in $S$, using residues modulo $q$. Write $`|i|_q=\min(i,q-i)`$ on representatives from zero through $q-1$. A counterexample must satisfy

```math
\begin{aligned}
 &a_i=a_{-i},\qquad 0\le a_i\le1,\qquad \sum_i a_i=pq,
 \\&a_i+a_{2i}\le1,\qquad
 a_j+a_{j+i}\le1\quad\text{whenever } a_i\gt0,
 \\&\sum_i(1-2|ki|_q/q)a_i\gt 2q/25
 \qquad (k\in\mathbb Z).
\end{aligned}
```

Translate by a generator in fibre $i$. This sends $S$ to a disjoint set. The doubling inequality with $j=i$ holds even if $a_i=0$. For the last line assign signs by a randomly rotated semicircle after multiplying the phases by $k$. The factor is the probability that a displacement has equal signs. This works without surjectivity after multiplication.

For any nonempty cyclic interval $J$ of length at most $q/2$ there is an additional row

```math
 2\sum_{i\in J} a_i+\sum_{i\in J+J}a_i\le2|J|. \tag{6}
```

For $0\le t\lt1$ let $A_t$ be the indices in $J$ with $a_i\gt t$. On $A_t+A_t$ the deficiency $1-a_i$ exceeds $t$ by disjointness. Lift $J$ to consecutive integers. Sums in the resulting interval of length $2|J|-1$ remain distinct modulo $q$, so $`|A_t+A_t|\ge2|A_t|-1`$ by the increasing chain of sums from the least and greatest elements, with the empty case immediate. Integrate over $t$. This is the [finite arc argument](FINITE-ARC-CAYLEY.md) with arbitrary interval location.

For a least eigencharacter these rows constrain the negative of its adjacency eigenvalue divided by the graph order, $`-q^{-1}\sum_i a_i\cos(2\pi i/q)`$. The walk eigenvalue has a further factor $1/p$.

## Scope of the search

On 12 December 2026 I combined signed samples of size six, unsigned samples of size eight, the five- and seven-vertex distinguished samples in (2), local cut inequalities and numerical moment tests. Statistics surviving smaller tests sometimes failed (3) or a spectral test. The regular search at $p=0.29$ still admitted numerical statistics after refinement. Sampled approximations to continuous inequalities have no certification role here. They do not establish existence of a graph. The character tests likewise leave a gap. The problem is still open in this work.

[Issue and search record](https://github.com/1337isnot1337/solved-conjectures/issues/1097#issuecomment-7652771449) · [Source audit](THREE-COLOUR-AUDIT.md)
