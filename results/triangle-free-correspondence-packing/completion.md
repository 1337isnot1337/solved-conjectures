# Simultaneous completion by sparse sampling

Sample extra choices before taking any perfect matching. Enough choices survive even if we discard **both ends** of every sampled conflict.

**Lemma.** Fix constants $A\ge1$, $c>0$ and $\varepsilon>0$. Consider finitely many disjoint square boards, each with $m\le d^A$ rows and as many columns, where $m$ can vary. A resource is one row or one column. Conflicts $a\sim b$ join cells in different boards. Each board has conflicts with at most $d^A$ other boards, and conflicts between two boards form a matching on cells. Give each cell a weight $0\le w_a\le d^{-\varepsilon}$. Assume, uniformly as $d$ grows, that

1. For all sets $R$ of rows and $J$ of columns of the same board with $`|R|+|J|=m+1`$,
   $`\sum_{a\in R\times J} w_a\ge c\min(|R|,|J|)`$.
2. For each resource $s$,
   $`\sum_{a\in s}w_a\sum_{b\sim a}w_b=o(1/\log d)`$.

Then, for all sufficiently large $d$, one can simultaneously choose a perfect matching of positive cells in every board, with no conflicts among the matchings.

**Proof.** Put $L=(12A+30)(\log d)/c$. Independently sample each cell $a$ with probability $Lw_a$, which is below one for large $d$. Retain it only if no cell conflicting with it was sampled.

Fix a board $B$. Expose only the samples on the neighboring boards. For each resource $s$ in $B$ let

```math
Y_s=\sum_{a\in s}w_a\sum_{b\sim a}\mathbf 1_{b\text{ sampled}} .
```

This upper bounds the total weight in $s$ made unavailable by the neighbors. Its mean is at most $c/4$ for large $d$ by assumption 2. By the matching condition, each independent flag appears at most once, with coefficient at most $d^{-\varepsilon}$. Since $`e^u\le1+(e-1)u`$ for $`0\le u\le1`$, independence gives

```math
\Pr(Y_s>c/2)
\le \exp\left( d^{\varepsilon}\big((e-1)\mathbb E Y_s-c/2\big)\right)
\le \exp\left(- (3-e)c d^{\varepsilon}/4\right).
```

Except with probability at most $`2m\exp(-(3-e)c d^{\varepsilon}/4)`$, every resource in $B$ thus loses at most $c/2$ weight. Each rectangle from assumption 1 still has available weight at least $ch/2$, where $`h=\min(|R|,|J|)`$. Indeed, sum the losses over the smaller side.

Conditional on such an exposure, the available cells in $B$ are retained independently with their original sampling probabilities. A fixed rectangle as above has no retained cell with probability at most $`\exp(-Lch/2)`$. There are at most $`2\binom mh\binom m{h-1}\le 2m^{2h-1}`$ rectangles for each $h$. The probability of any empty rectangle is therefore at most

```math
\sum_{h\ge 1}2d^{2Ah}d^{-(6A+15)h}=O(d^{-4A-15}).
```

By Hall's theorem these rectangles suffice. If some row set has fewer neighbors than its size, the complement of its neighborhood contains a column set giving such an empty rectangle.

The failure event at $B$ depends only on the flags at $B$ and its neighbors. Its unconditional probability is $O(d^{-4A-15})$, and its dependency degree is at most $`(1+d^A)^2`$. The symmetric Lovász local lemma gives simultaneous success. Take any perfect matching of retained cells in every board. Retention already precludes every conflict. $\square$
