# A finite regularity criterion for the full problem

This gives a reduction, not a proof of the unrestricted lower bound. It is useful because regularity costs nothing in the criterion. One probability vector measures degrees, another is supplied by triangles. The two need not coincide.

Fix $`4/3\lt y\lt3/2`$, write $`u=y/3`$, $`\sigma=1/2-u`$, and include in particular the [optimized coefficient](optimization.md). A matrix $`W`$ below is finite, symmetric, with entries in $`[0,1]`$. A triangle is a triple of indices whose three pair entries are positive. We allow repetitions, so a positive diagonal entry indicates a clique block can be present, and the triple repeating its index three times is tested. Vectors of probabilities are columns. Write $`\mathbf1`$ for the all-ones column.

## Criterion

There is a simple graph of edge density $`2e/n^2\gt1/2`$ in which **all** triangle degree sums divided by $`n`$ are at most $`y`$ if and only if the following data exist.

* A matrix $`W`$ and strictly positive probabilities $`p`$ with $`Wp=r\mathbf1`$, where $`1/2\lt r\lt2/3`$.
* A distribution on triangles, with $`\nu`$ the law of a uniformly random position of the sampled triangle. Set $`q=W\nu`$ and $`b=\nu^\top q`$. On every triangle the mean of its three $`q`$-values is at most $`b`$.
* The scalar inequality

```math
 b \lt r-\frac{(r-u)^2}{r-1/2}
    = \frac12-2\sigma-\frac{\sigma^2}{r-1/2}. \tag{1}
```

The sampled triangles have mean exactly $`b`$ almost surely, by averaging. In particular the regularity assertion concerns $`p`$, **not** the degrees for the graph sought in the original question.

## From the data to finite simple graphs

Put $`\tau=(r-u)/(r-b)`$, so $`0\lt\tau\lt1`$ by (1), and take $`x=(1-\tau)p+\tau\nu`$. The mean of $`Wx`$ over any triangle is at most $`(1-\tau)r+\tau b=u`$, while

```math
 x^\top Wx=r-\tau^2(r-b)\gt1/2.
```

Increasing $`\tau`$ slightly preserves the strict density inequality and makes every triangle bound strict. Approximate the masses and weights by rationals, keeping symmetry, total mass one and all zero entries. There are only finitely many constraints, so both slacks persist.

Take block sizes proportional to the rational masses. For distinct blocks $`i,j`$ and weight $`a/c`$, split each into $`c`$ equal groups and join corresponding groups with cyclic offsets $`0,\ldots,a-1`$. The common scale can be chosen divisible enough for all pairs, whose groupings are independent. Within a block of weight $`w`$ on the diagonal use the undirected circulant on its $`N`$ vertices with offsets $`\pm1,\ldots,\pm\lfloor w(N-1)/2\rfloor`$. The diagonal contributes the prescribed normalized degree up to $`O(1/n)`$. Every actual triangle projects to a tested triple. This proves the assertion for sufficiently large scale.

## From a graph to the data

Start with its adjacency matrix and equal masses. In that dimension maximize $`m=x^\top Wx`$ over all probability vectors and matrices as above subject to

```math
 \sum_{i\in T}d_i\le y,\qquad d=Wx,
```

on triangles $`T`$, counting multiplicities. This feasible set is compact. A violation requires a strictly positive product of three entries and a strict degree inequality, both open conditions. At a maximum $`m\gt1/2`$, delete indices of zero mass. The smaller pair is still maximal in its dimension, since it can be padded by isolated indices of zero mass.

### First variations

Near this maximum freeze zero entries, **except** those with $`d_i+d_j+\max_k d_k\lt y`$. A triangle newly allowed by varying any of the latter entries automatically satisfies the bound throughout a sufficiently small neighborhood, by finiteness. The old triangles persist. Thus locally we have smooth inequalities and the affine simplex equation. The first-order multiplier rule applies here. To see it directly, in the tangent space $`\sum_i \dot x_i=0`$ there is a direction strictly decreasing every active constraint. Scale all positive entries down and then give the unfrozen zero entries sufficiently small positive velocities. Active triangle sums decrease from $`y`$, and all active box bounds move inward. The objective gradient is in the cone of the active constraint gradients, with inequalities written as functions bounded above by zero. Otherwise separation from this finitely generated closed cone, followed by a small addition of the strict direction, gives a strictly improving feasible variation.

Write $`\alpha_T\ge0`$ for the triangle multipliers, supported on triangles of sum $`y`$. Put

```math
 L=\sum_T\alpha_T,\quad
 g_i=\sum_T\alpha_T\,\mathrm{mult}_i(T),\quad
 h_i=\frac{g_i}{2x_i}.
```

The simplex equation gives $`W(2x-g)=K\mathbf1`$. In an off-diagonal entry the objective derivative minus the triangle contribution is $`2x_ix_j(1-h_i-h_j)`$. On the diagonal it is $`x_i^2(1-2h_i)`$. The signs of the box multipliers now give

```math
\begin{aligned}
 W_{ij}\gt0&\ \Longrightarrow\ h_i+h_j\le1,
 \\ 0\lt W_{ij}\lt1&\ \Longrightarrow\ h_i+h_j=1,
 \\ W_{ij}=0,\quad d_i+d_j+\max_k d_k\lt y
   &\ \Longrightarrow\ h_i+h_j\ge1.
\end{aligned} \tag{2}
```

Thus $`0\le h_i\lt1`$. Indeed a vertex with positive multiplier occurs on a triangle with positive multiplier, so each of its other two positions also has positive $`h`$. If $`L=0`$, then $`d=m\mathbf1`$. Any positive pair has a common neighbor because both support neighborhoods have mass at least $`m\gt1/2`$. This gives a triangle violating the bound. Hence $`L\gt0`$.

### Change of measure

Let $`\tau=\sum_i x_i h_i=3L/2`$. Summing (2) on the three pairs of each sampled triangle gives

```math
 2\tau^2\le 2\sum_i x_i h_i^2
 =\sum_T\alpha_T\sum_{i\in T} h_i\le 3L/2=\tau.
```

Equality in the first inequality forces constant $`h`$ and thus constant $`d`$ by the simplex equation, again impossible. Hence $`0\lt\tau\lt1/2`$. Define

```math
 p_i=\frac{x_i(1-h_i)}{1-\tau},\qquad
 \nu_i=\frac{x_i h_i}{\tau}.
```

These are probabilities with $`p_i\gt0`$. The second vector is the required position law under triangle probabilities $`\alpha_T/L`$. The simplex equation gives $`Wp=r\mathbf1`$. Taking means in $`d=(1-\tau)r\mathbf1+\tau q`$ over the sampled triangles and over $`x`$ yields

```math
 u=(1-\tau)r+\tau b,\qquad
 m=(1-\tau)r+\tau u.
```

It follows that $`r\gt m\gt1/2`$, that the $`q`$-mean on every triangle is at most $`b`$, and that $`m=r-(r-u)^2/(r-b)`$, proving (1). In this choice of witnesses we also have

```math
 b=u-\frac{m-u}{\tau}\lt 3u-1=y-1. \tag{3}
```

Finally $`p^\top q=r`$. If $`r\ge2/3`$, choose a vertex of largest $`q`$, a support neighbor of largest $`q`$, then a common support neighbor of largest $`q`$. Call the values $`Q_1,Q_2,Q_3`$. They are nonincreasing. The $`p`$-mass where $`q\gt Q_2`$ is at most $`1-r\le1/3`$. The mass where $`q\gt Q_3`$ is at most $`2-2r\le2/3`$. Integrating these three upper bounds on successive thirds of the decreasing rearrangement gives $`r\le(Q_1+Q_2+Q_3)/3\le b`$, impossible. This completes the criterion.

## Restrictions on the largest value

Use the maximizing witnesses, let $`M=\max_i q_i`$ and $`z=3b-2M`$. We have $`M\gt r`$ since $`p`$ is strictly positive and $`b\lt r`$. Every index satisfies $`q_i\ge z`$. Otherwise it belongs to no tight triangle, so $`h_i=0`$, and every pair containing it satisfies the strict degree condition in (2). Since $`h_j\lt1`$ for every $`j`$, its entire row must be one, contradicting regularity.

Write $`A=\{i:q_i=M\}`$, $`a=\nu(A)`$. No vertex of $`A`$ can see all three positions of a sampled triangle. Replacing each position by this vertex in turn would force every value on the triangle to be $`M`$. If it sees two positions, the omitted position must be a nonneighbor in $`A`$ by the same replacement argument. Here seeing a position means the corresponding entry is positive. Taking expectations gives, for $`i\in A`$,

```math
 M\le 2/3,\qquad
 M\le 1/3+a-\sum_{j\in A}W_{ij}\nu_j.
```

If $`A`$ is independent, $`a\le1/3`$. If it contains an edge we obtain the stronger restriction

```math
 (2M-1)(2-3b)\le (1-M)^2/2. \tag{4}
```

Indeed the common neighborhood of that edge lies in $`Z=\{i:q_i=z\}`$ and has $`\nu`$-mass at least $`2M-1`$. Put $`s=\nu(Z)`$. Any sampled triangle containing a position in $`Z`$ has two positions in $`A`$, so $`s\le1/3`$. Outside $`Z`$ each vertex sees an independent subset of $`A`$. Thus it misses at least one $`A`$-position on every sampled triangle meeting $`Z`$, a fraction $`3s`$ of the sampled triangles. Its weighted degree into $`A`$ under $`\nu`$ is at most $`a-s`$.

The restriction to $`A`$ is triangle-free, so the oriented internal edge mass under $`\nu`$ is at most $`a^2/2`$ by the weighted Mantel inequality (apply the usual bound to rational blow-ups and take a limit). The edge mass from $`Z`$ into $`A`$ is at most $`sz`$. Consequently

```math
 aM\le a^2/2+sz+(1-a-s)(a-s).
```

Rearranging,

```math
 \frac{(1-M)^2}{2}\ge a(1-M)-a^2/2
 \ge s(1-3b+2M-s)\ge (2M-1)(2-3b).
```

The last difference factors as $`(s-2M+1)(2-3b-s)`$ and is nonnegative by (3). For the optimized coefficient, (3) gives $`b\lt0.464`$, so (4) implies $`M\lt0.575`$ by substitution and monotonicity.

These restrictions still allow distributions away from the [local theorem](local.md). The outstanding step is to exclude (1) altogether or to construct data satisfying it.
