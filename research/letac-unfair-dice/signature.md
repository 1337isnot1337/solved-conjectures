# Fewer real than nonreal embeddings

Use the notation and two-representation assumption of the [main proof](embeddings.md). Suppose the dice are unfair. Let x be the first fractional weight of one die and K the common field. Let r denote the number of real embeddings of K and s the number of pairs of conjugate nonreal embeddings.

**Claim.** We have $`340^r\lt320^{2s}`$, in particular $`r\lt2s`$.

## The integer to take norms of

Set

```math
t=z(1-z),\qquad P(z)=(1-2z)t(t^2+4t-1).
```

Then $`P(x)`$ is an algebraic integer. It is nonzero. The weights x and $`1-x`$ are nonzero, and $`1/2`$ is not an algebraic integer. The remaining factor is

```math
t^2+4t-1=(z^2+z-1)(z^2-3z+1).
```

Each quadratic is irreducible with a root outside the unit interval. Since $`K=\mathbb Q(x)`$ and all real embeddings preserve the interval, neither can vanish at x.

## Real embeddings

By the [interval bound](restrictions.md), for every real image z we have $`u=|1-2z|\lt37/125\lt3/10`$. Thus

```math
|P(z)|=\frac{u(1-u^2)}{64}|1-18u^2+u^4|.
```

When the last expression inside the absolute value is nonnegative, the numerator is at most $`u(1-17u^2)\le2/(3\sqrt{51})`$, by elementary maximization. Otherwise it is at most $`(3/10)(18\cdot9/100-1)=93/500`$. Both give $`|P(z)|\lt1/340`$.

## Complex embeddings

Write $`q=(1+\sqrt5)/2`$. [The disk bound](restrictions.md) places each image in one of the disks of radius q about zero and one. Since $`P(1-z)=-P(z)`$, the maximum modulus principle reduces the estimate to $`z=q e^{i\theta}`$.

Write $`v=1+\cos\theta`$. The six roots other than zero are $`-q`$ and the five numbers

```math
a\in E=\{1,1/2,1/q,q^2,1/q^2\}.
```

For the negative root $`|z+q|^2=2q^2v`$. For each positive root $`|z-a|^2=(q+a)^2(1-d_a v)`$, where $`d_a=2qa/(q+a)^2`$. Including the leading coefficient and the root zero gives

```math
|P(z)|^2=H^2 v\prod_{a\in E}(1-d_a v),
\qquad H=2\sqrt2\,q^2\prod_{a\in E}(q+a).
```

Using $`q^2=q+1`$ and $`1.618\lt q\lt1.619`$ gives

```math
H=2\sqrt{10}\,q^{10}\lt780,\qquad
\sum_{a\in E}d_a=\frac{57q}{2}-\frac{441}{10}>2.
```

All five factors are nonnegative. The arithmetic-geometric mean inequality and the maximum at $`v=5/12`$ give

```math
|P(z)|^2\le780^2 v(1-2v/5)^5
\le780^2\frac5{12}\left(\frac56\right)^5\lt320^2.
```

Finally the nonzero integral norm of $`P(x)`$ has absolute value at least one and strictly less than $`320^{2s}/340^r`$. This proves the claim.
