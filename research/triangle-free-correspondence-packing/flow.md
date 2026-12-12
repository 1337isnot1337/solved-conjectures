# Uniform rectangle bounds and fractional matchings

**One-round estimate.** At the start a square board has order $k\le d^A$ and every entry is $1/k$. Here $A$ is fixed. During the process one can delete any rows and columns, including choices depending on the current round. We keep the original normalization. Conditional on the previous rounds, assume that the updated entries before deleting resources are independent within the given board, nonnegative, at most $M=d^{-\varepsilon}$ for fixed $\varepsilon>0$, and have means at most the corresponding old entries. The independence holds when each update tests independent proposal flags at its conflict partners and uses deterministic scaling and cutoff. A given flag then occurs at most once within the board.

Write $W_t(R,J)$ for the weight of a current rectangle after $t$ rounds. Put $\gamma=d^{-\varepsilon/3}$ and assume $T\gamma\le1$. Maintain for all rectangles

```math
W_t(R,J)\le \frac{|R|\,|J|}{k}+t\gamma\max(|R|,|J|).
```

This holds initially. Assuming it holds at step $t<T$, consider any rectangle before deleting resources, with $`h=\max(|R|,|J|)\ge1`$. Its updated total has conditional mean at most its old total, which is at most $2h$. Its variance is at most $2Mh$, by independence and the entry bound. By Bernstein's inequality the probability that it exceeds its old total by more than $\gamma h$ is at most

```math
\exp\left(-\frac{\gamma^2 h}{(4+2\gamma/3)M}\right).
```

For each $h$ there are at most $`(h+1)^2d^{2Ah}`$ rectangles in question. Summing shows that this entire board's failure probability is smaller than every inverse power of $d$. This estimate can be included in the local lemma for each round. Restricting to any surviving sets of rows and columns preserves all the inequalities.

**Sharp flow estimate.** At any such time with order $m$ let $W$ denote the current matrix multiplied by $k/m$. Write $\xi=t\gamma k/m$, so

```math
W(R,J)\le\frac{|R|\,|J|}{m}+\xi\max(|R|,|J|).
```

Suppose every resource total in $W$ is at least $1-\tau$, and $\delta=\tau+\xi\lt1/2$. Then $W$ dominates $1-2\delta$ times a doubly stochastic matrix. It also satisfies the rectangle condition of the completion lemma with $c=1/2-\delta$.

Indeed, take $`|R|+|J|>m`$ and, after transposing if necessary, write $`x=|R|\le|J|`$ and $`y=m-|J|\lt x`$. Then $y\le m/2$. Subtracting the complementary rectangle from the row totals gives

```math
W(R,J)\ge x(1-y/m-\delta)
\ge (1-2\delta)x(1-y/m)
\ge (1-2\delta)(x-y).
```

Here the second inequality uses $1-y/m\ge1/2$ and the last follows from $x\le m$. The last bound gives the cut inequalities for a flow supplying and demanding $1-2\delta$ units at each row and column with capacities $W$. Max-flow min-cut proves the assertion after rescaling. The first bound also gives $W(R,J)\ge(1/2-\delta)x$ directly.
