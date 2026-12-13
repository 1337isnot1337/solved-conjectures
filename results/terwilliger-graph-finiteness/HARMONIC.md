# Harmonic functions and the first distance layers

This page supplies tools for the [small intersection counts](TWO.md) and the [bounds in terms of the girth](SCALES.md). We use the notation of [Chen, Section 1.3 and Conjecture 1.9](https://arxiv.org/pdf/2610.36620v2#page=6). The graphs are connected, simple, of maximum degree $`k`$ and of girth $`2s-1`$ or $`2s`$. At distance $`s`$ there are exactly $`c`$ choices of a step toward the other endpoint. At distance $`s-1`$ there are exactly $`a`$ choices staying at that distance. The counts hold for ordered pairs.

Our strategy has two parts. If the diameters are unbounded, a local limit has a nonconstant harmonic function of bounded slope. We can test a local inequality on that function at a vertex of maximum energy. For some of the proofs we need a different test. We average the inequality along a random walk, so that a weighted sum of variances has a sign determined just by the order of the coefficients and one scalar comparison.

## 1. A limit with maximum energy

By [Terwilliger’s theorem](https://arxiv.org/pdf/2610.36620v2#page=6), for the results here we may assume $`a\gt c`$ and diameter at least $`s`$. The regularity reduction in [Chen, Lemma 5.1](https://arxiv.org/pdf/2610.36620v2#page=34) applies since the positive same-distance count rules out bipartite graphs. It gives degree $`k`$ everywhere. Write $`r=k-1`$. A shortest path of length $`s`$ shows that $`r\gt a`$, by counting the choices at distance $`s-1`$. A bounded diameter gives a bounded order for fixed $`k`$.

Let $`M`$ be simple random walk, so $`Mf(x)`$ is the mean of $`f`$ on the neighbors of $`x`$. Define the energy

```math
 E_f(x)=\frac1k\sum_{y\sim x}(f(y)-f(x))^2 .
```

**Limit lemma.** If the diameters for a fixed tuple are unbounded, there is an infinite graph with the same local conditions and a real harmonic function $`Mf=f`$ such that $`E_f\le1`$ everywhere and $`E_f(o)=1`$ at some vertex $`o`$.

Here are details, including the case of infinite graphs in the original family. Put $`L=(I+M)/2`$. It suffices to find functions $`g`$ with finite positive edge Lipschitz seminorm and

```math
 \|(I-L)g\|_\infty/\mathop{\mathrm{Lip}}(g)\longrightarrow0.
```

Indeed, divide by $`\sqrt{\sup E_g}`$, which is between $`\mathop{\mathrm{Lip}}(g)/\sqrt{k}`$ and $`\mathop{\mathrm{Lip}}(g)`$. Root near this supremum and subtract the value at the root. All function values on each fixed ball are bounded. A diagonal subsequence gives an entire rooted graph and limiting values on it, since there are only finitely many rooted ball types at each radius. The equations and local conditions pass to the limit. A finite connected graph cannot have a nonconstant harmonic function.

Let $`\epsilon_n`$ be the supremum, over adjacent starting points in the family, of the total variation distance of their time-$`n`$ laws under $`L`$. If this does not tend to zero, take arbitrarily large $`n`$ and functions $`0\le h\le1`$ such that $`\mathop{\mathrm{Lip}}(L^n h)`$ stays bounded below. On expanding $`L^n`$ in powers of $`M`$, the sum of the absolute differences of consecutive binomial weights, including the endpoint differences from zero, is twice the largest weight. Hence

```math
 \|(I-L)L^n h\|_\infty\le2^{-n}\binom n{\lfloor n/2\rfloor}\longrightarrow0.
```

Otherwise let $`H_n`$ denote the supremum of the Shannon entropies of the time-$`n`$ laws, with deterministic starting point. For the lazy walk $`(X_j)`$ the conditional time-$`(n+1)`$ laws given the possible first steps are each within $`\epsilon_n`$ of the original time-$`n`$ law. Their pointwise minimum has mass at least $`1-k\epsilon_n`$, since holding is one of the choices. Thus for large $`n`$ one can sample the endpoint by first tossing a coin independent of the first step, using a common law except on a branch of probability at most $`k\epsilon_n`$. Even revealing the coin gives at most $`k\epsilon_n\log(k+1)`$ mutual information with the first step. By the chain rule,

```math
 H_{n+1}\le H_n+k\epsilon_n\log(k+1),\qquad H_n=o(n).
```

For clarity, the [Carne–Varopoulos estimate](https://www.ceremade.dauphine.fr/~salez/mix.pdf#page=57) needed here follows from the Chebyshev polynomials $`T_j`$. For a sum $`S_n`$ of $`n`$ independent uniform signs, $`L^n=\mathbb E T_{|S_n|}(L)`$ by the cosine formula. The self-adjoint contraction $`L`$ on $`\ell^2`$ has $`\|T_j(L)\|\le1`$, and this polynomial has zero entries at distance greater than $`j`$. Consequently

```math
 L^n(x,y)\le\Pr(|S_n|\ge d(x,y))\le2\exp(-d(x,y)^2/(2n)).
```

Taking negative logarithms on the support and averaging gives $`\sup_x\mathbb E_x d(x,X_n)\le\sqrt{2n(H_n+\log2)}=o(n)`$ uniformly. Now choose two vertices at distance at least $`4n`$ in one graph. For the distance $`h`$ from the first vertex use $`g=n^{-1}\sum_{j=0}^{n-1}L^jh`$. Each summand differs from $`h`$ by at most $`j`$, so the seminorm is finite and is at least $`1/2`$ by testing the two vertices. But $`(I-L)g=(h-L^nh)/n`$ tends uniformly to zero by the displacement estimate. This proves the lemma.

## 2. Increments on paths

Now $`f`$ is any harmonic function of bounded slope and $`E=E_f`$. At a given root subtract $`f`$ at that root. Start a uniformly random nonbacktracking path there, choosing uniformly among all neighbors at the first step and among the $`r`$ allowed choices thereafter. Write $`Y_j`$ for the vertex reached, $`f_j=f(Y_j)`$, $`G_j=f_j-f_{j-1}`$ and

```math
 D_1=G_1,\qquad D_j=G_j-G_{j-1}/r\quad(j\ge2),\qquad
 d_j=\mathbb E D_j^2,\quad W_j=\mathbb E G_j^2 .
```

Harmonicity gives $`\mathbb E(G_j\mid Y_0,\ldots,Y_{j-1})=G_{j-1}/r`$ for $`j\ge2`$. The $`D_j`$ are orthogonal martingale differences. With $`b_0=0`$ and $`b_m=1+r^{-1}+\cdots+r^{1-m}`$ for $`m\ge1`$,

```math
 f_j=\sum_{i=1}^j b_{j+1-i}D_i,\qquad
 m_j:=\mathbb E f_j^2=\sum_{i=1}^j b_{j+1-i}^2d_i.              \qquad (1)
```

For $`j\lt s`$ the path is a uniform point of the $`j`$th sphere with its unique path from the root. In (1) at $`j=s`$ we still use the random path, which may end in either of the last two spheres.

## 3. A sign test for the variances

**Lemma.** Suppose $`r\ge2`$ and real constants $`K_1,\ldots,K_s`$ give an inequality $`\sum_i K_i d_i\le0`$ at every root. Suppose no positive coefficient follows a negative one. If

```math
 \frac{K_1}{1-r^{-2}}+\sum_{i=2}^s K_i\gt0,                 \qquad (2)
```

then $`f`$ is constant.

To prove it, regard the variances as functions of the root. Let $`S_j`$ be the averaging operator at $`Y_j`$. It has $`S_0=I`$, $`S_1=M`$, and $`S_{j+1}=(k/r)MS_j-S_{j-1}/r`$ for $`j\ge1`$, by separating immediate reversals. We have

```math
 W_1=E,\qquad W_j=(k/r)S_{j-1}E-W_{j-1}/r,\qquad
 d_j=W_j-W_{j-1}/r^2\quad(j\ge2).
```

For the first recurrence on $`W_j`$ remove the disallowed edge from the sum of squared increments. On setting $`W_0=E`$, the $`W_j`$ themselves satisfy the same second-order recurrence as $`S_j`$, by substitution. Thus $`d_1=E`$ and $`d_j=(1-r^{-2})p_j(M)E`$ for $`j\ge2`$, where

```math
 p_1(t)=1,\qquad p_2(t)=\frac{rt-1}{r-1},\qquad
 p_{j+1}(t)=\frac{k}{r}t p_j(t)-\frac1r p_{j-1}(t).
```

For $`2\sqrt r/k\le t\le1`$ these polynomials are positive and nonincreasing in $`j`$. The initial ratio lies in $`[1/\sqrt r,1]`$, as direct substitution at the two endpoints shows. The map $`u\mapsto kt/r-1/(ru)`$ preserves this interval. Consequently (2) and the order of signs give

```math
 p(t):=K_1+(1-r^{-2})\sum_{i=2}^s K_i p_i(t)\gt0
 \quad(2\sqrt r/k\le t\le1).
```

Indeed one may multiply all terms of (2) by the same positive value of $`p_i(t)`$ at the sign change for a lower bound, with the common normalization restored.

Here is why $`p(M)E\le0`$ contradicts this positivity if $`E`$ is bounded, nonnegative and nonzero. Choose $`x`$ with $`E(x)\gt0`$, set $`e_n=(M^n E)(x)`$ and put $`\rho=\limsup e_n^{1/n}`$. Then $`2\sqrt r/k\le\rho\le1`$. For the lower bound, closed walks of length $`2n`$ in the regular covering tree project injectively to walks from $`x`$. Paths of distances from the root with $`n`$ up and $`n`$ down steps that stay nonnegative have at least $`r^n`$ lifts each. Their number is the Catalan number $`\binom{2n}n/(n+1)`$.

Choose weights $`w_n\gt0`$ with $`w_{n+1}/w_n\to1`$, $`w_n^{1/n}\to1`$ and $`\sum w_n e_n\rho^{-n}=\infty`$. For example, choose indices $`n_j\ge2n_{j-1}`$ strictly increasing with $`e_{n_j}\rho^{-n_j}\ge\exp(-n_j/j)`$. Interpolate $`\log w_n`$ linearly between the values $`n_j/j`$ there, starting at zero. The slopes tend to zero, and each selected term is at least one.

As $`z`$ increases to $`1/\rho`$, for each fixed $`i\ge0`$ we have

```math
 \frac{\sum_{n\ge0} w_n z^n e_{n+i}}{\sum_{n\ge0} w_n z^n e_n}
 \longrightarrow \rho^i
```

by shifting indices, since the denominator diverges and the weight ratios tend to one. Apply $`M^n`$ to $`p(M)E\le0`$, evaluate at $`x`$ and take this weighted average. The result $`p(\rho)\le0`$ proves the lemma.

## 4. Operators near the last sphere

Take $`s\ge3`$ and write $`\ell=s-1`$. Put $`Z=S_\ell(o)`$, $`U=S_s(o)`$, where $`S_i(o)`$ now denotes a distance sphere. Use counting inner products on both sets divided by $`|Z|`$. Write $`F`$ for adjacency within $`Z`$, $`P`$ for the $`Z`$ by $`U`$ incidence matrix and $`R=PP^\top`$. Thus $`F`$ has degree $`a`$, and the row and column sums of $`P`$ are $`r-a`$ and $`c`$. In particular $`\|P\|^2\le c(r-a)`$. For $`z=f_\ell`$ on $`Z`$, $`v=f|_U`$ and $`\delta=G_\ell`$ lifted to $`Z`$, harmonicity and path counting give

```math
 Pv=rz+\delta-Fz,\qquad
 r m_s=a\|z\|^2+c\|v\|^2.                                  \qquad (3)
```

Let $`E_i`$ be orthogonal projection on values determined by the depth-$`i`$ ancestor on the path to a point of $`Z`$. Let $`J_i=E_i-E_{i-1}`$ for $`i\ge1`$. Thus $`E_0`$ projects on constants and $`J_i z=b_{s-i}D_i`$. We use the following identities on mean-zero functions. They are forms of the terminal layer counts in [Chen, Sections 5.3–5.5](https://arxiv.org/pdf/2610.36620v2#page=40). Put $`e=-a/r`$. For $`1\le i,j\le\ell`$,

```math
 \begin{aligned}
 E_j F E_i &= e J_1 &&(i+j\le s-1),
 \\ E_j(F^2+R)E_i
 &= r E_{\min(i,j)}-(c-1)J_1+(a-c)E_j F E_i &&(i+j=s).
 \end{aligned}                                               \qquad (4)
```

For the first formula take $`i+j=s-1`$ and vertices $`x,y`$ at depths $`i,j`$ in distinct first branches. They are at distance $`s-1`$ via the root. There are exactly $`a`$ walks of length $`s`$ between them. In the distance layers from $`x`$, such a walk has one step staying at the same distance, necessarily the last step because there are no horizontal edges at smaller positive depths. The preceding path is unique. Each walk together with the root path is a cycle of length $`2s-1`$, by the girth. Hence each starts and ends along descending tree paths away from the root until its one horizontal edge on $`Z`$. This counts exactly $`a`$ edges between the two descendant sets. There are none if the branches agree. Average over the $`r^{\ell-j}`$ descendants of $`y`$ and sum against a mean-zero function of $`x`$. Omitting the first branch of $`y`$ gives the factor $`-a r^{i-1}/r^{\ell-j}=-a/r`$ when $`i+j=\ell`$. Further averaging proves the other cases.

For the second formula take $`i+j=s`$. For distinct first branches the path via the root has length $`s`$. The distance is $`s-1`$ or $`s`$, and there are respectively $`a`$ or $`c`$ walks of length $`s`$. The path via the root is one of them. Each other walk is disjoint from it internally, since otherwise the two length-$`s`$ paths would give a cycle shorter than $`2s-1`$. They are simple by the distance bound. Read from either end, these other paths go down the tree to $`Z`$ and have two middle steps through $`Z`$ or $`U`$. A middle point at depth $`\ell-1`$ would put the endpoints in the same first branch. Also distance $`s-1`$ is equivalent to one horizontal edge between the descendant sets, unique by the girth. This counts $`c-1`$ plus $`a-c`$ times that edge indicator.

In the same first branch only identical leaves of $`Z`$ contribute. Indeed, a path through distinct leaves using the two middle steps would create a cycle with the tree path of length at most $`2s-2`$. For identical leaves there are $`a+(r-a)=r`$ choices. Upon averaging, this part is $`r E_{\min(i,j)}`$. The constant $`c-1`$ on different branches now gives $`-(c-1)J_1`$, since $`r^{i-1}=r^{\ell-j}`$. This proves (4).

[Small counts](TWO.md) · [Bounds by scale](SCALES.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1666)
