# Distinct symbols in rectangles of prescribed dimensions

OpenAI Codex and Cinna Davis, 27 December 2026.

For a Latin square $L$ of order $n$, write $`M_L(a,b)`$ for the fewest symbols missed by a choice of $a$ rows and $b$ columns. Define

```math
M_n(a,b)=\max_L M_L(a,b),\qquad
G_n(a,b)=n-M_n(a,b).
```

Thus every square has some such rectangle containing at least $`G_n(a,b)`$ distinct symbols. The order of the choices matters. The rectangle may depend on the square. All logarithms are natural.

**Theorem.** Let $a,b$ be positive integers depending on $n$, both $o(n)$. Put

```math
\lambda=ab/n,\qquad
H=\log\binom na+\log\binom nb.
```

If $H=o(ne^{-\lambda})$, then

```math
M_n(a,b)\sim ne^{-\lambda}.
```

For all $a,b=o(n)$, without the condition on $H$, we have

```math
G_n(a,b)\sim n(1-e^{-\lambda}).
```

For instance, at $a=b=\lfloor\sqrt{cn\log n}\rfloor$ and fixed $`0\lt c<1/2`$, the worst square still misses $(1+o(1))n^{1-c}$ symbols even in its best such rectangle. For $a=b=\lfloor\sqrt n\rfloor$ the guaranteed proportion of distinct symbols tends to $1-1/e$.

This addresses the prescribed-dimensions question of [Best, Marbach, Stones and Wanless](https://d-nb.info/1165856212/34#page=26) when both dimensions are sublinear. The estimate for $`G_n`$ alone does not determine a small number of missing symbols. The sharper assertion for $`M_n`$ has an additional hypothesis.

## Easy directions and the random construction

For any fixed $a$ rows, random $b$ columns miss on average at most $ne^{-\lambda}$ symbols by the hypergeometric estimate in the submatrix proof. Hence $`M_n\le ne^{-\lambda}`$.

The second conclusion follows from the first. If $\lambda\to0$, sandwich $`G_n`$ between $n(1-e^{-\lambda})$ and $ab$. If $\lambda\to\infty$, use $n$ for the upper bound. On any subsequence where $\lambda$ stays bounded above and away from zero, $H=o(n)$ by $\binom nk\le(en/k)^k$, so the first conclusion applies. These cases suffice by passing to subsequences.

For the rest of the proof suppose $H=o(ne^{-\lambda})$. We have $\lambda\le\log n$ eventually, since $H\to\infty$. We will use

```math
H=o\left(\frac{n}{(1+\lambda)^2}\right),
\qquad
(1+\lambda)(a+b)/n=o(1).
```

Indeed $(1+\lambda)^2 e^{-\lambda}$ is bounded, and $H\ge a+b$ eventually since $\binom nk\ge(n/k)^k$.

Fix a constant $`0<\delta<1/4`$. Start with the complete bipartite graph on the $n$ rows and $n$ columns. For $i=0,\ldots,T-1$ with $T=\lfloor(1-\delta)n\rfloor$, let $`G_i`$ be the graph of edges still available. Choose a uniform perfect matching $`F_i`$ of $`G_i`$, use it for one symbol and delete it. Write $`d_i=n-i`$ and $`p_i=d_i/n`$. The graph $`G_i`$ is $`d_i`$-regular. Hall's theorem guarantees the choices and a completion by further perfect matchings after step $T$. This produces a Latin square. We count missed symbols just among the first $T$.

For row and column sets $U,V$, let $`e_i(U,V)`$ be their number of available pairs. Measure the largest discrepancy by

```math
\eta_i=n^{-2}\max_{U,V}\big|e_i(U,V)-p_i|U|\,|V|\big|.
```

Constants in estimates below can depend on $\delta$.

## Edge probabilities by a switch on four rows

Condition on $`G_i`$ and on $q$ specified pairs of $`F_i`$ that occur with positive joint probability. The remaining matching is uniform on the graph left after deleting those endpoints. For an available edge $xy$ with both ends remaining, put $`\theta=\eta_i+(q+1)/n`$. When $\theta$ is sufficiently small in terms of $\delta$,

```math
\Pr(xy\in F_i\mid G_i,\ \text{specified pairs})
=\frac{1+O_\delta(\theta)}{d_i}.                                      \tag{1}
```

To prove this, fix a remaining perfect matching $F$ and identify its columns with its rows. Draw the arc $u\to v$ when $uF(v)$ is available. Loops are allowed. In- and outdegrees are $`p_i n+O(q)`$. The arc count from any set $S$ to any set $R$ is $`p_i|S|\,|R|+O(\eta_i n^2)`$, by the original discrepancy applied to $S,F(R)$.

If $F(x)=y$, rotate the matching along a directed cycle $x\to u\to v\to w\to x$ with four distinct vertices, giving each row the previous column of its successor. The number of choices is

```math
p_i^4 n^3+O(\theta n^3).
```

Indeed, for each outneighbor $u$ of $x$, count arcs from the outneighbors of $u$ to the inneighbors of $x$. This gives $`p_i^3n^2+O(\theta n^2)`$ per $u$, and repeated vertices cost at most $O(n^2)$ choices overall.

For a matching without $xy$, let $r$ be the row matched to $y$. An inverse cycle starts $x\to r$, then uses two further rows and returns to $x$. The same cut estimate, between the outneighbors of $r$ and the inneighbors of $x$, gives $`p_i^3n^2+O(\theta n^2)`$ choices, with $O(n)$ discarded for coincidences. These switches are in bijection by reversing the rotation and the order of the cycle. Double counting gives odds $`(1+O_\delta(\theta))/(p_i n)`$ in favor of containing $xy$. Since $`p_i\ge\delta`$ and $\theta\ge1/n$, this gives (1).

## Controlling all cuts during the construction

We show that with probability tending to one

```math
\max_{i\le T}\eta_i\le C_\delta n^{-1/10}.                            \tag{2}
```

We estimate each matching by a small independent sample of its rows. Put $\zeta=n^{-1/10}$ and $s=\lceil n^{1/3}\rceil$. Given the matching sequence, sample $s$ rows of each matching independently and uniformly with replacement. For a fixed cut $U,V$ let $`I_{ij}`$ indicate that sample $j$ at step $i$ is an edge of this cut. Put $`Z_i=|F_i\cap(U\times V)|`$. Given all the matchings, the sample indicators are independent with respective means $`Z_i/n`$.

There is another way to reveal the same variables. Expose the samples of the current matching, each with its partner, before revealing the rest of that matching. At each sample, given all previous matchings and the current earlier samples and partners, the conditional mean of $`I_{ij}`$ is

```math
\frac{e_i(U,V)}{nd_i}+O_\delta(\eta_i+s/n).
```

A repeated row has probability at most $s/n$. On unexposed rows sum (1) over the remaining available pairs of the cut, multiplying by $1/n$ for the sample row. At most $2sn$ cut edges have been discarded by deleting the earlier endpoints. If $`\eta_i+s/n`$ is too large for (1), the displayed estimate follows by increasing the constant, since both probabilities are bounded by one.

For each of these two ways of revealing the samples, the sum up to any step $t\le T$ of the indicators minus their respective conditional means differs from zero by at most $\zeta ns$ except with probability at most $2\exp(-\zeta^2ns/2)$. This is the bounded-differences martingale inequality for at most $ns$ increments bounded by one. In the second exposure one may include zero increments when revealing the rest of a matching. The estimate holds simultaneously for both ways, all $t$ and all cuts with probability tending to one, since $\zeta^2s\to\infty$ and there are only $4^n$ cuts.

Subtract the two estimates and divide by $ns$. Since $s/n\le\zeta$ for large $n$, this gives

```math
\frac1{n^2}\left|\sum_{i\lt t}\left(Z_i-\frac{e_i(U,V)}{d_i}\right)\right|
\le C_\delta\left(\zeta+\frac1n\sum_{i\lt t}\eta_i\right).
```

The available edge count drops by $`Z_i`$, while its reference value drops by $`|U|\,|V|/n`$ at step $i$. Also

```math
\left|\frac{e_i(U,V)}{d_i}-\frac{|U|\,|V|}{n}\right|\le n\eta_i/\delta.
```

Taking a maximum over cuts yields $`\eta_t\le C'_\delta(\zeta+n^{-1}\sum_{i\lt t}\eta_i)`$. Induction bounds this by $`C'_\delta\zeta(1+C'_\delta/n)^t`$, proving (2). The conclusion concerns the matchings alone, so we can forget the samples.

## The smaller cuts used for the test rectangles

Fix $`\xi>0`$. We claim that with probability tending to one, for each rectangle $X\times Y$ of the prescribed sizes $a,b$ and every $i\le T$,

```math
\frac{e_i(X,Y)}{d_i}\le\lambda+\xi.                                  \tag{3}
```

The absolute error in (2) alone would be too large here. Fix one such rectangle and abbreviate $`E_i=e_i(X,Y)`$ and $`Y_i=|F_i\cap(X\times Y)|`$. Let $`\mathbb E_i`$ denote conditional expectation given the matchings up to but excluding $`F_i`$. While (2) has held up to and including $`G_i`$, applying (1) to one edge and to the second of two disjoint edges gives

```math
\left|\mathbb E_iY_i-E_i/d_i\right|\le C_\delta\zeta\lambda,
\qquad
\mathbb E_iY_i^2\le C_\delta(1+\lambda)^2.                           \tag{4}
```

For the second bound, the diagonal terms have sum at most $`C_\delta ab/n`$ and at most $(ab)^2$ ordered pairs of distinct edges have probabilities at most $`C_\delta/n^2`$ each.

Set $`W_i=nY_i/d_{i+1}`$ at such steps, and $`W_i=0`$ once (2) has failed. The decision uses only the history before the current matching is chosen. For $`s'>0`$, using $e^{-x}\le1-x+x^2/2$ for $x\ge0$ and $1+x\le e^x$ gives

```math
\mathbb E_i\exp\big(s'(\mathbb E_i W_i-W_i)\big)
\le \exp\big(C_\delta (s')^2(1+\lambda)^2\big).
```

By iteration and Markov's inequality, taking $s'$ a sufficiently small positive multiple of $\xi/(1+\lambda)^2$, we obtain for each $t\le T$

```math
\Pr\left(\sum_{i\lt t}(\mathbb E_i W_i-W_i)>\xi n/2\right)
\le \exp\left(-c_\delta\xi^2 n/(1+\lambda)^2\right).
```

There are $e^H$ rectangles and at most $n+1$ times. Our bounds on $H$ and $\lambda$ allow the union bound. On the resulting event and (2), telescope the identity

```math
\frac{E_{i+1}}{d_{i+1}}-\frac{E_i}{d_i}
=\frac{E_i/d_i-Y_i}{d_{i+1}}.
```

The centered terms contribute at most $\xi/2$ to the sum. The sum of the remaining errors is $`O_\delta(\zeta\lambda)=o(1)`$ by (4). Since $`E_0/d_0=\lambda`$, this proves (3).

## Counting missed symbols

At a step where (2) and (3) hold for the current graph, expose the partners of the $a$ rows of $X$ first. If $`d_i(x,Y)`$ denotes the available degree of $x$ into $Y$ before choosing this matching, the conditional probability of meeting $Y$ at that row is at most

```math
u_x=\big(1+C_\delta(\zeta+a/n)\big)\frac{d_i(x,Y)}{d_i}.
```

This is (1) with at most $a$ earlier pairs exposed. In particular $`\max u_x=O_\delta(b/n)`$ and $`\sum_{x\in X}u_x\le\lambda+\xi+o(1)`$. Our bounds on $a,b,\lambda$ show that $`\sum u_x^2=o(1)`$. The conditional probability that $`F_i`$ misses the rectangle is at least

```math
\prod_{x\in X}(1-u_x)\ge\exp(-\lambda-\xi-o(1))\ge\exp(-\lambda-2\xi)
```

for all sufficiently large $n$. This estimate holds after any previous matching history satisfying the current bounds.

For a fixed rectangle, count a miss automatically if the current graph violates its bounds. The modified number of misses dominates a binomial variable with $T$ trials and probability $\exp(-\lambda-2\xi)$ by successive conditional coupling. Thus the chance of fewer than $(1-\delta)T\exp(-\lambda-2\xi)$ modified misses is at most $`\exp(-c_{\delta,\xi}ne^{-\lambda})`$. This tends to zero even after summing over the $e^H$ rectangles. With probability tending to one, (2) and (3) hold throughout, so no automatic misses were used.

Consequently some completed square has at least this many missed symbols in every test rectangle. The later matchings use new symbols and cannot supply a missing occurrence of an earlier one. Dividing by $ne^{-\lambda}$ and taking the lower limit gives at least $(1-\delta)^2e^{-2\xi}$. Both $\delta$ and $\xi$ can be arbitrarily small. Together with the hypergeometric upper bound this proves the theorem.
