# Fractional matchings from rectangle upper bounds

The [main proof](PROOF.md) uses the following deterministic estimate for a nonnegative square matrix $W$ of order $m$. For any sets $R,J$ of rows and columns write $W(R,J)$ for the sum on their product. Suppose that for some $\xi\ge0$ and all such sets,

```math
W(R,J)\le\frac{|R|\,|J|}{m}+\xi\max(|R|,|J|).
```

Suppose every resource total in $W$ is at least $1-\tau$, and $\delta=\tau+\xi\lt1/2$. Then $W$ dominates $1-2\delta$ times a doubly stochastic matrix. It also satisfies the rectangle condition of the [completion lemma](completion.md) with $c=1/2-\delta$.

Indeed, take $`|R|+|J|>m`$ and, after transposing if necessary, write $`x=|R|\le|J|`$ and $`y=m-|J|\lt x`$. Then $y\le m/2$. Subtracting the complementary rectangle from the row totals gives

```math
W(R,J)\ge x(1-y/m-\delta)
\ge (1-2\delta)x(1-y/m)
\ge (1-2\delta)(x-y).
```

Here the second inequality uses $1-y/m\ge1/2$ and the last follows from $x\le m$. The last bound gives the cut inequalities for a flow supplying and demanding $1-2\delta$ units at each row and column with capacities $W$. Max-flow min-cut proves the assertion after rescaling. The first bound also gives $W(R,J)\ge(1/2-\delta)x$ directly.
