# The four-cycle certificate

On a four-cycle label opposite pairs by $`0,1`$ and $`2,3`$.
Let $Y$ be a symmetric matrix with diagonal $`-h_i\le0`$,
zero entries on opposite pairs, and edge scores $`p_{ij}\ge0`$.
Assume that for each edge and positive integers $a,b$ with $`a+b\le5`$,

```math
 abp_{ij}-\binom a2h_i-\binom b2h_j\le1.
```

Then for every probability vector $x$ on these four vertices,

```math
 \frac12x^TYx=
 \sum_{ij\in E(C_4)}p_{ij}x_ix_j-\frac12\sum_i h_ix_i^2\le\frac1{14}.
```

This is the size-five certificate from the
[earlier triangle-free calculation](https://github.com/1337isnot1337/solved-conjectures/blob/1c01799a4506b60ef5ed48eb387fe8d5e195b9d9/research/erdos-faudree-ordman-clique-partition-ratio/TRIANGLE-FREE.md).
The present proof needs only the four-cycle part.

The eight variables form a pointed polyhedron. Every recession ray
has only nonnegative penalty increments and zero reward increments
since $`0\le p_{ij}\le1`$. Hence it suffices, for each fixed $x$,
to check all vertices of the polyhedron. The
[verifier](verify_triangle_free.py) builds the inequalities and uses
the GMP version of [cddlib](https://github.com/cddlib/cddlib) for
rational vertex enumeration. It checks each generator against all
rows and finds 1,855 vertices and four rays.

At each vertex maximize the displayed quadratic on the simplex. A
maximum with support $S$ of size at least two is stationary on that
face, so

```math
 Y_{SS}x_S=\lambda\mathbf1,\qquad\mathbf1^Tx_S=1 .
```

Its value is $`\lambda/2`$. The verifier enumerates the faces and
solves each nonsingular system using rational arithmetic. If a
singular system has a positive solution, take a nonzero null vector
$`(v,d)`$. Then $`\mathbf1^Tv=0`$ and $`Y_{SS}v=d\mathbf1`$.
Multiplying by $`x_S^T`$ shows that $`d=0`$ by symmetry. Thus
$v$ is nonzero, and we can move along it at constant value until a
coordinate vanishes. A smaller face attains the same value. Singletons
have nonpositive value. The maximum returned is exactly $`1/14`$.

This proves the bound used by the [stationary square test](FOUR-SQUARE.md).
The additional two-type tests in the verifier are checks from the
original calculation and are unnecessary for this implication.
