# One round, weighted pressure and cumulative pruning

Write $r=\log d$, $L=r^{32}$, $\theta=r^{-140}$, $\mu=d^{-\varepsilon}$ and $\gamma=\mu^{1/3}$, for fixed $0\lt\varepsilon\lt1$. Use **original weights** throughout, initially $1/k$ where $1/k\le\mu$ and $k$ is polynomial in $d$. Assume $p\ge r^{-4}/2$. Each remaining square board has order at most $k$. Each row or column is called a resource. Between two boards the conflicts form a matching of cells. The graph of boards supporting conflicts is triangle-free and of maximum degree at most $d$.

At the start of the round let the nonnegative weights be at most $\mu$, the row and column totals at most 2, and put

```math
H_a=\sum_{b\sim a}w_b,
\qquad
Y_s=\sum_{a\in s}w_aH_a .
```

Assume $H_a\le L$ for every **positive** cell and $Y_s\le 2r$ at every resource. Let $M$ be doubly stochastic on each board, with $M_a\le Cw_a/p$ for a fixed constant $C$. All these data are fixed during the random choice.

Independently propose each cell $a$ with probability $q_a=\theta M_a$. Write $X_a$ for its flag. Say $a\approx b$ if they are distinct and share a resource or conflict. Only proposals with no proposed $\approx$-neighbor are accepted. Remove the resources of accepted proposals. Independently of this terminology, update every weight on the old domain by the rule

```math
P_a=\prod_{b\sim a}(1-q_b),\qquad
u_a=\frac{w_a}{P_a}\,
\mathbf1_{\{X_b=0\text{ for all } b\sim a\}}\,
\mathbf1_{\{w_a/P_a\le\mu\}}.
```

One may also set a predetermined subset of the updated weights to zero. Restrict $u$ to the actual remaining resources to get $v$. In one simultaneous pruning step set each $v_a$ with $\sum_{b\sim a}v_b>L$ to zero, obtaining the next weights $w^+$. Write $D_s$ for the sum of $v_a$ pruned at $s$ and $Y_s^+$ for the next pressure. This enforces the positive-cell load condition for the next round.

## Estimates

Except with probability smaller than every inverse power of $d$ for a given board, at **each remaining resource** $s$ there,

```math
Y_s^+ + L D_s
\le (1-3\theta)Y_s+\theta^2r^{44}.
\tag{1}
```

Also, if $m,m^+$ are the board orders,

```math
\left|m^+/k-(1-\theta)m/k\right|\le\theta^2r^{44}.
\tag{2}
```

For any fixed function $f$ with $0\le f(x)\le x$ on the possible values, including $f(0)=0$, at each remaining $s$,

```math
\left|\sum_{a\in s} f(v_a)-(1-\theta)\sum_{a\in s}\mathbb E f(u_a)\right|
\le \theta^2 r^{44}.
\tag{3}
```

In the first sum the domain is the actual remaining board, and in the second it is the old board. Passing from $v$ to $w^+$ decreases that first sum by at most $D_s$. Finitely or polynomially many chosen functions can be tested together. All failures are detectable within board distance two and can be avoided simultaneously by the symmetric Lovász local lemma, also together with any other polynomially many tests per board of bounded radius and superpolynomially small failure probability.

## Provisional retention and concentration

Ignore fixed zero-probability proposals. For every other cell,

```math
\sum_{b\approx a}q_b\le\lambda:=\theta(2+CL/p)=O(\theta r^{36}),
\qquad
q_a\le C\theta\mu/p .
```

Thus $u_a\le2w_a$ always, also at zero cells. Call a resource provisionally retained when it has no proposal. For a fixed $s$, test each old term ignoring the retention of $s$ itself. For an oriented pair $a\in s$, $b\sim a$ in the pressure, use $u_a u_b$ and require provisional retention of the other resource $t(a)$ of $a$ and of both resources of $b$. For (3) use $f(u_a)$ and require provisional retention of $t(a)$. For (2) count provisionally retained rows divided by $k$.

The two open conflict neighborhoods in the pair term are disjoint by triangle-freeness. Conditional on absence of proposals on their union, the only forced absences on the three tested resources are $a$ and $b$, by the matching condition. The total proposal probability left on their union is $3\theta-q_a-2q_b$ because $b$ belongs to both its resources. Omitting deterministic cutoffs therefore bounds the expected term by

```math
w_a w_b\exp(-3\theta+q_a+2q_b)
\le w_a w_b(1-3\theta+O(\theta^2)).
```

Here $\theta\mu/p=o(\theta^2)$. On one resource the chance of no proposal is $1-\theta+O(\theta^2)$ by the first two inclusion-exclusion bounds. The event for $t(a)$ is independent of $u_a$ since only other boards update that weight. This proves the desired provisional expectations, with errors $O(\theta^2 Y_s)$ in (1) and $O(\theta^2)$ in (2) and (3).

We give the oscillations for concentration. For any provisional statistic, let $c_z$ be an upper bound for the change on flipping flag $X_z$, for $q_z>0$. For pressure, sum $4w_aw_b$ over the terms that test that flag through either survival or retention. Through survival at $a$, at most one $a$ on the fixed board can be affected, costing at most $4\mu L$. Through survival at $b$, every $b\sim z$ is paired with at most one $a$ on the fixed board, costing in total at most $4\mu H_z\le4\mu L$. Through retention of $t(a)$ the flag meets at most one such $a$, costing at most $4\mu L$. Through retention at $b$ it meets only cells $b$ on its own row and column, each paired with at most one $a$, so the cost is at most $16\mu$. The assumption on loads need only be used for positive terms. Summing instead by terms gives

```math
\max_z c_z=O(\mu L),\qquad
\sum_z q_z c_z\le 4(2\lambda+3\theta)Y_s.
```

For (3) use $2w_a$ per affected term. Then $\max c_z\le4\mu$ and $\sum q_zc_z\le4(\lambda+\theta)$. For (2) use $1/k$ per proposing cell of this board and zero elsewhere. Then $\max c_z\le\mu$ and $\sum q_zc_z\le\theta$.

To see concentration, expose flags one at a time in the Doob martingale. The difference at $z$ has the form $(X_z-q_z)A_z$ with predictable $|A_z|\le c_z$, by averaging over the unexposed flags. The increments are bounded by $\max c_z$ and total conditional variance by $\sum q_zc_z^2\le(\max c_z)\sum q_zc_z$. The martingale Bernstein inequality (Freedman's inequality) thus gives deviation at most $\gamma$ except with probability at most $2\exp(-\mu^{-1/3}/r^{O(1)})$ for each statistic.

## Restoring rejected proposals

A provisionally omitted resource that actually survives must contain a rejected proposal. The increase from restoring all such resources is bounded by the sum of charges $b_z$ over rejected proposals $z$, with $b_z$ given by the **retention part only** of the above oscillations. The weights $u$ still test all proposals. Thus $B=\max b_z=O(\mu L)$, and

```math
S=\sum_z b_zq_z\le
\begin{cases}
12\theta Y_s&\text{for pressure},
\\ 4\theta&\text{for the function sum},
\\ \theta&\text{for board size}.
\end{cases}
```

The total charge is at most $Q=\sum_z b_z X_z\sum_{y\approx z}X_y$. We show $Q\le8\lambda S+16\gamma$ with superpolynomial confidence. This handles overlapping neighborhoods and collisions in the same argument.

Independently split the relevant indices into red and blue by fair coin flips, and retain in $`Q_*`$ only terms directed from red to blue. Given the flags, $`0\le Q_*\le Q`$ and $`\mathbb E(Q_*\mid X)=Q/4`$. Thus $`Q_*\ge Q/8`$ with conditional probability at least $1/7$. It suffices to bound $`Q_*`$ by $\lambda S+2\gamma$ for any fixed split, with superpolynomial confidence uniformly over the split.

Expose the blue flags. For each relevant red $z$ the number $N_z$ of its proposed blue neighbors has mean at most $\lambda=o(1)$. By a Chernoff bound and a union bound over polynomially many such $z$, all these counts are at most $r^2$ except with superpolynomially small probability. The conditional mean of $`Q_*`$ is

```math
\sum_{z\text{ red}} b_zq_z N_z
=
\sum_{y\text{ blue}} X_y
\sum_{z\text{ red},\ z\approx y} b_z q_z .
```

This is a sum of independent terms, with mean at most $\lambda S$ and maximum coefficient at most $B\lambda$ because the tested $y$ have positive proposal probability. Scalar Bernstein bounds it by $\lambda S+\gamma$ except with superpolynomially small probability. Given such a good blue exposure, $`Q_*`$ is a sum of independent red flags with coefficients at most $Br^2$ and conditional mean at most $\lambda S+\gamma$. A second Bernstein bound gives $`Q_*\le\lambda S+2\gamma`$ with the same confidence. For both applications the variance is at most the maximum coefficient times the corresponding mean, giving an exponent at least $\mu^{-1/3}/r^{O(1)}$.

Combining the bounds gives (2), (3), and (1) before pruning with $Y_s(v)$ on its left, since $\lambda S=O(\theta^2r^{37})$ and $\gamma$ is smaller than every inverse power of $r$. Pruning removes from the oriented pressure at least the terms with first endpoint pruned, whose old sum is at least $L D_s$. No term increases. This gives (1). The actual board test may use $Y_s(v)$ and the deterministic inequality $Y_s^++LD_s\le Y_s(v)$, so no third-neighborhood randomness is needed. There are only polynomially many tests at a board, with dependency degree at most $O(d^4)$ for these radius-two events.

## Iteration

For $p_t=(1-\theta)^t$, $T$ the first time $p_T\le r^{-4}$, we have $T=O(\theta^{-1}\log r)$ and $p_T\ge r^{-4}/2$. Thus $T\theta^2 r^{44}=O(r^{-96}\log r)$. At each resource still present at time $t$,

```math
Y_s(t)\le p_t^3 Y_s(0)+t\theta^2r^{44},
\qquad
\sum_{j\lt t}D_s(j)\le\frac{Y_s(0)+t\theta^2r^{44}}{L}.
```

Use $1-3\theta\le(1-\theta)^3$ for the first bound, then telescope (1) without the contraction for the second. Even dividing pruning losses by the smallest remaining fraction, the sum is $O(r^{-27})$ when $Y_s(0)\le r$. Equations (2) and (3) with $f(x)=x$ give size $m/k=p_t+O(t\theta^2r^{44})$ and resource totals at most $p_t+t\theta^2r^{44}$, since $\mathbb E u_a\le w_a$. These close the upper-bound assumptions whenever the required doubly stochastic matrices exist. Finally $Y_s(T)/p_T^2\le p_T r+o(r^{-3})=O(r^{-3})$, as needed for sparse completion with weights divided by $p_T$.
