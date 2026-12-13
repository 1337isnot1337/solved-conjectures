# The order of the diameter deficit for the ball

This is the order question in [Kalai, Problem 4.5 and its discussion](https://arxiv.org/pdf/1505.04952#page=9). We work in ambient dimension $`n\ge2`$. Write $`u_n`$ for the infimum, over covers of the Euclidean ball by $`n+1`$ sets, of the largest diameter divided by the diameter of the ball. The same estimates hold if we use just the boundary sphere. No regularity is required of the covering sets.

**Theorem.** As $`n\to\infty`$,

```math
 \frac{1/2+o(1)}{n}\le 1-u_n
 \le \frac{\pi e/4+o(1)}{n}.
```

In particular the deficit is of order $`1/n`$, closing the logarithmic gap in the survey. The [limit proof](limit.md) strengthens the lower estimate and shows that the leading constant exists.

The lower estimate for the deficit is classical. Take the regular-simplex cells on the unit sphere and their cones in the unit ball. Their diameter ratio is

```math
 \sqrt{\frac{1+\lambda}{2}}
 =1-\frac{1}{2n}+O(n^{-2}),
 \qquad
 \lambda=\sqrt{\frac{\lfloor n/2\rfloor\lceil n/2\rceil}
 {(\lfloor n/2\rfloor+1)(\lceil n/2\rceil+1)}}.
```

See [the simplex calculation](proof.md#1-the-undeformed-cells). The [strict improvement](proof.md) is a separate result. The next argument needs no deformation.

## The reverse bound

Let $`B`$ be the closed unit ball, $`S=\partial B`$ and $`\kappa_n`$ the volume of $`B`$. Put $`N=n+1`$. Consider an arbitrary cover of $`S`$ by $`N`$ sets of largest diameter $`D`$. We prove

```math
 \delta=\sqrt{4-D^2}
 \le \sqrt{\frac{N}{n}}\left(\frac{\kappa_n}{\sqrt N}\right)^{1/n}.
```

We can take closures and replace any empty sets by singletons. Call the resulting sets $`C_i`$. We may assume $`D<2`$.

### An odd map and a region it must fill

Write $`d(x,C)`$ for Euclidean distance to a set. On all of $`\mathbb R^n`$ define

```math
 f_i(x)=\frac{d(-x,C_i)-d(x,C_i)}{2},
 \qquad F(x)=(f_1(x)-f_N(x),\ldots,f_n(x)-f_N(x)).
```

Each $`f_i`$ is odd and 1-Lipschitz. If $`x\in C_i`$, then $`\|x+y\|^2=4-\|x-y\|^2\ge\delta^2`$ for every $`y\in C_i`$, so $`f_i(x)\ge\delta/2`$. Apply this both to $`x`$ and to $`-x`$. For each $`x\in S`$,

```math
 \omega(F(x))\ge\delta,\qquad
 \omega(z)=\max\{0,z_1,\ldots,z_n\}-\min\{0,z_1,\ldots,z_n\}.
```

Indeed $`\omega(F(x))`$ is the range of the $`N`$ numbers $`f_i(x)`$.

We claim that $`F(B)`$ contains every $`z`$ with $`\omega(z)<\delta`$. Suppose one were omitted. The following continuous map on $`B`$ would avoid zero and be odd on its boundary,

```math
 H(x)=
 \begin{cases}
 F(2x)-z & \|x\|\le1/2,
 \\ F(x/\|x\|)-2(1-\|x\|)z & 1/2\le\|x\|\le1 .
 \end{cases}
```

The two formulas agree at radius one half. The outer formula avoids zero since the multiple of $`z`$ has range less than $`\delta`$. On the upper hemisphere of $`S^n`$ use $`H`$ of the first $`n`$ coordinates, and on the lower hemisphere extend by oddness. The prescriptions agree at the equator. This gives a continuous odd map $`S^n\to\mathbb R^n`$ with no zero, contrary to the [Borsuk–Ulam theorem](https://www.math.uni-hamburg.de/home/holstein/lehre/AT23notes.pdf#page=104).

The region $`\omega(z)<\delta`$ has volume $`N\delta^n`$. Split by the position of the minimum, ignoring ties of measure zero. When zero is the minimum we have a cube of side $`\delta`$. When $`z_j`$ is the minimum it ranges over $`(-\delta,0)`$ and each other coordinate ranges independently over $`(z_j,z_j+\delta)`$. Each of the $`N`$ cases has the same volume.

### An upper bound for the volume of the image

At a point where the $`f_i`$ are differentiable let $`G`$ be the matrix with their gradients as rows. Every row has norm at most one. For $`A=[I_n\mid-\mathbf1]`$ we have $`DF=AG`$ and

```math
 \det(AA^\top)=\det(I_n+\mathbf1\mathbf1^\top)=N.
```

Write $`P=A^\top(AA^\top)^{-1}A`$, an orthogonal projection. Then

```math
 |\det DF|^2=N\det(G^\top P G)
 \le N\left(\frac{\mathrm{tr}(G^\top P G)}{n}\right)^n
 \le N(N/n)^n.
```

The identity follows by taking the determinant of $`(AG)^\top(AA^\top)^{-1}(AG)`$. The inequalities use arithmetic-geometric mean on its eigenvalues and the sum of squared row lengths of $`G`$.

By Rademacher's theorem the bound holds almost everywhere. The [area formula for Lipschitz maps](https://math.stanford.edu/~lms/ntu-gmt-text.pdf#page=32) counts image points with multiplicity, so

```math
 N\delta^n\le \mathrm{vol}_n(F(B))
 \le\int_B|\det DF(x)|\,dx
 \le\kappa_n\sqrt N(N/n)^{n/2}.
```

This proves the finite bound.

### Asymptotics

By Stirling's formula $`\kappa_n^{2/n}=(2\pi e+o(1))/n`$. Hence $`\delta^2\le(2\pi e+o(1))/n`$. It follows uniformly over the covers that

```math
 1-D/2=\frac{\delta^2}{4(1+D/2)}
 \le\frac{\pi e/4+o(1)}{n}.
```

Every ball cover restricts to a sphere cover of no greater largest diameter. This gives the same estimate for the ball and finishes the proof.
