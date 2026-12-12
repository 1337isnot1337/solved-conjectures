# Simultaneous pressure estimates on rectangles

Use the hypotheses and parameters of the one-round estimate, retaining the original normalization. Fix a board $A$. For every nonempty rectangle $X=R\times J$ in its old domain let $h=\max(|R|,|J|)$ and set

```math
Y_X=\sum_{a\in X} w_a\sum_{b\sim a} w_b .
```

The resource bounds imply $Y_X\le 2rh$. For each old $a$ keep the old-domain update $u_a$, whether its resources survive or not. Let $v_b$ be the actual updated weight, set to zero on removed resources, before load pruning. Then simultaneously for all rectangles of $A$, except with probability smaller than every inverse power of $d$,

```math
\sum_{a\in X} u_a\sum_{b\sim a}v_b
\le (1-2\theta)Y_X+\theta^2r^{44}h .
\tag{4}
```

In particular for every $X$ entirely contained in the next board,

```math
Y_X^+ + L D_X \le (1-2\theta)Y_X+\theta^2r^{44}h ,
\qquad D_X=\sum_{a\in X}(v_a-w_a^+).
\tag{5}
```

Indeed $u_a=v_a$ for these $a$. Every pruned positive $a$ had pre-pruning load exceeding $L$, and pruning other cells can only decrease the remaining terms. The tested event (4) involves only flags within distance two of $A$. It is enough to use (4) in the local lemma.

## Provisional pressure

Test each term $u_a u_b$ with $a\in X$, $b\sim a$, requiring **only** provisional retention of the two resources of $b$. The two conflict survival events are independent by triangle-freeness. Conditional on them, the only forced absence in the board of $b$ is that of $b$ itself. The remaining sum of proposal probabilities in the two resources is $2\theta-2q_b$. Omitting deterministic cutoffs gives expected term at most

```math
w_aw_b\exp(-2\theta+2q_b)
\le w_aw_b(1-2\theta+O(\theta^2)).
```

For a positive-probability flag $z$, let $c_z$ sum $4w_aw_b$ over all tested terms whose survival or resource condition tests this flag. This bounds its oscillation. Changes through survival at $a$ cost at most $4\mu L$ because $z$ conflicts with at most one cell in board $A$. Changes through survival at $b$ cost at most $4\mu H_z\le 4\mu L$ because every $b$ has at most one partner in $A$. For retention, the affected cells $b$ lie on the row and column of $z$, with total weight at most 4, each again paired with at most one $a$. This costs at most $16\mu$. Thus

```math
\max_z c_z=O(\mu L),
\qquad
\sum_z q_zc_z\le 4(2\lambda+2\theta)Y_X,
\quad \lambda=\theta(2+CL/p).
```

The Doob martingale has increments at most $\max c_z$ and total conditional variance at most $(\max c_z)\sum q_zc_z$, by conditioning on each independent Bernoulli flag. Freedman's inequality bounds the probability of an upward deviation greater than $\gamma h$ by $\exp(-h\mu^{-1/3}/r^{O(1)})$.

## Restoration with tails uniform in rectangle size

Let $b_z$ denote only the retention part of $c_z$, so $B=\max b_z\le 16\mu$ and $S=\sum b_zq_z\le8\theta Y_X$. Any increase in the tested pressure after restoring rejected proposals is at most

```math
U=\sum_{z\ \mathrm{rejected}} b_z .
```

We bound $U$ directly to keep the exponent proportional to $h$. Independently split the flag indices into red and blue by fair coin flips. Put

```math
U_*=
\sum_{z\ \mathrm{red}}
 b_z X_z\mathbf1_{\{\text{some blue }y\approx z\text{ has }X_y=1\}} .
```

Given the flags, every rejected $z$ has some particular proposed witness $y\approx z$. The chance that $z$ is red and this witness blue is $1/4$. Therefore $`0\le U_*\le U`$ and $`\mathbb E(U_*\mid X)\ge U/4`$, so $`U_*\ge U/8`$ with conditional probability at least $1/7$.

For a fixed split, expose the blue flags. The conditional mean of $`U_*`$ is at most

```math
\sum_{y\ \mathrm{blue}}X_y
\sum_{z\ \mathrm{red},\ z\approx y} b_zq_z .
```

The latter sum has independent terms, maximum coefficient at most $B\lambda$ and mean at most $\lambda S$. Indeed $\sum_{z\approx y}q_z\le\lambda$ for positive-probability $y$, and the same bound applies exchanging $y$ and $z$. Bernstein gives the upper bound $\lambda S+\gamma h$ except with probability $\exp(-h\mu^{-1/3}/r^{O(1)})$. Given a blue exposure meeting that bound, $`U_*`$ is a sum of independent red flags with coefficients at most $B$ regardless of the numbers of blue witnesses, and mean at most $\lambda S+\gamma h$. A second Bernstein estimate gives $`U_*\le\lambda S+2\gamma h`$ with the same tail bound. In both uses the variance is at most the maximum coefficient times the mean, which is $O(\mu h r^{O(1)})$. Uniformity over the split now gives

```math
\Pr(U>8\lambda S+16\gamma h)
\le14\exp(-h\mu^{-1/3}/r^{O(1)}).
```

This argument also works in the original one-resource, size and function-sum estimates with $h=1$ and their corresponding coefficients, so the same restoration lemma suffices for all of them.

Since $\lambda S=O(\theta^2r^{37}h)$, these estimates prove (4) for fixed $X$. For each $h$ there are at most $(h+1)^2k^{2h}$ choices of the rectangle, and $\log k=O(r)$. Summation over $h\ge1$ proves the simultaneous estimate.

## Consequences for fixed surviving sets

For any rectangle $X$ still present after $t$ rounds, the same sets were present in all earlier rounds. Iterating (5) and using $1-2\theta\le(1-\theta)^2$ gives

```math
Y_X(t)\le p_t^2Y_X(0)+t\theta^2r^{44}h,
\qquad
\sum_{j\lt t}D_X(j)\le\frac{Y_X(0)+t\theta^2r^{44}h}{L}.
```

Here $`Y_X(0)\le d|R|\,|J|/k^2`$. Thus both estimates retain the full area term even if one chooses the sets after the last round.
