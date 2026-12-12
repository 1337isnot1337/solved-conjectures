# The regular simplex is locally optimal in dimension four

The [global proof](global.md) determines the minimum possible largest diameter of five sets covering the three-sphere. This separate proof gives the incidence conclusion of [the stability theorem](stability.md) at equality for covers close to the regular simplex.

Use the unit sphere $`S`$ in $`H=\mathbf1^\perp\subset\mathbb R^5`$, with Euclidean distance, and $`I=\{1,\ldots,5\}`$. The simplex cells are $`C_i=\{x\in S:x_i=\min_j x_j\}`$. For each two-element set $`A`$ put

```math
 v_A=\mathbf1_A-\frac25\mathbf1,\qquad u_A=\frac{v_A}{\sqrt{6/5}}.
```

**Theorem.** Let $`E_1,\ldots,E_5`$ cover $`S`$ and suppose

```math
 x_i-\min_j x_j\le 1/8 \qquad(x\in E_i).
```

Then some $`E_i`$ has diameter at least $`\sqrt{10/3}`$, the simplex value. If every diameter is at most this value, there is one rotation $`R`$ of $`H`$ such that

```math
 Ru_A\in\bigcap_{i\notin A}\overline{E_i}
 \qquad\text{for all ten pairs }A.
```

In particular every critical pair of the simplex persists in the closures, up to a common rotation. No smoothness, connectedness or conditions on shared boundaries on the sets are needed. The hypothesis holds if each $`E_i`$ is contained in the closed $`1/(8\sqrt2)`$-neighbourhood of the corresponding $`C_i`$, since the coordinate difference in the hypothesis is $`\sqrt2`$-Lipschitz. One can apply the same bound to a ball cover by restriction.

## A family of test configurations

Use the Petersen graph with vertices the ten pairs $`A`$ and edges $`AB`$ for disjoint pairs. Each edge misses one index $`i`$, and the three edges at $`A`$ are indexed by $`i\notin A`$. The graph is connected since two different intersecting pairs have the complement of their union as a common neighbour.

Write $`P_A`$ for orthogonal projection onto the plane of vectors supported off $`A`$ with coordinate sum zero. Put $`\mathcal V=\bigoplus_A\mathop{\mathrm{im}}P_A`$, of dimension 20. For arbitrary real weights $`w_{AB}=w_{BA}`$ on the 15 edges set

```math
 h_A(i)=w_{AB}-\frac13\sum_{D\sim A}w_{AD}
 \quad(i\notin A,\ AB\text{ missing }i),\qquad
 h_A|_A=0.
```

Such $`h`$ form a 14-dimensional subspace $`W\subset\mathcal V`$. Only constant weights give zero by connectedness. For $`h\in W`$ and a skew-symmetric map $`K`$ of $`H`$, test the points

```math
 x_A=\frac{R(v_A+h_A)}{d_A},\qquad
 R=\exp K,\qquad d_A=\|v_A+h_A\|=\sqrt{6/5+\|h_A\|^2}.
```

**An edge of maximum weight.** Suppose that for each pair $`A`$ we have $`\|h_A\|\le12/25`$ and $`x_A`$ belongs to the closures of all cells indexed outside $`A`$. We may take the $`E_i`$ closed throughout since closure preserves both hypotheses and diameter. For an edge $`AB`$ of maximum weight missing $`i`$, put $`a=h_A(i)`$, $`b=h_B(i)`$. These are maximal among their respective triples of entries, so

```math
 0\le a,b\le\sqrt{2/3}\,(12/25)<2/5,
 \qquad \|h_A\|^2\le6a^2,\qquad \|h_B\|^2\le6b^2.
```

Indeed the other two entries at $`A`$ sum to $`-a`$ and each is between $`-2a`$ and $`a`$. Their squared sum lies between $`a^2/2`$ and $`5a^2`$.

Both points belong to $`E_i`$. The common rotation cancels, and direct expansion gives

```math
 d_A d_B\,x_A\cdot x_B=-4/5-a-b+ab.
```

If $`E_i`$ has diameter at most $`\sqrt{10/3}`$, then $`x_A\cdot x_B\ge-2/3`$. Using $`2d_A d_B\le d_A^2+d_B^2`$ gives

```math
 a+b\le ab+\frac{\|h_A\|^2+\|h_B\|^2}{3}
 \le \frac52(a^2+b^2).
```

This forces $`a=b=0`$. Every edge incident to either endpoint then has maximum weight too. Applying this to all maximum edges, if every diameter obeys the bound, connectedness forces all weights equal. Hence $`h=0`$, and all 15 disjoint pairs of centres attain the diameter bound.

## Why one test configuration hits all the required cells

Extend $`K`$ by zero on $`\mathbf1`$. Use the norm

```math
 \rho^2=2\|K\|_F^2+\sum_A\|h_A\|^2
```

on the 20-dimensional parameter space. Here $`F`$ denotes the Frobenius norm. The map

```math
 T(K,h)_A=P_A K v_A+h_A
```

is a linear isometry onto $`\mathcal V`$. To verify this, the two coordinates of $`Kv_A`$ on $`A`$ sum to zero by skew symmetry. So $`P_A`$ simply keeps the coordinates outside $`A`$. Across an edge missing $`i`$ the entries in position $`i`$ cancel since $`K(v_A+v_B)=-K e_i`$. This gives orthogonality to $`W`$ by summing against the edge weights. Also

```math
 \sum_A\|Kv_A\|^2=3\|K\|_F^2,\qquad
 \sum_A\|(Kv_A)|_A\|^2=2\sum_{j\lt k}K_{jk}^2=\|K\|_F^2.
```

The first identity follows by summing $`v_Av_A^\top`$, which gives three times the identity on $`H`$. Thus the rotation part contributes exactly $`2\|K\|_F^2`$. Equality of dimensions proves surjectivity. In particular rotations account for all directions of zero sum at every vertex and cancellation on every edge, the feature specific to dimension four.

Let $`r=12/25`$. We work on the closed ball $`\rho\le r`$. The deviation of $`(P_A R(v_A+h_A))_A`$ from $`T(K,h)`$ has norm at most $`\rho^2/2`$. Indeed $`P_Av_A=0`$. Orthogonality of $`\exp(tK)`$ and integration once and twice give

```math
 \|R-\mathrm{Id}\|_{\mathrm{op}}\le\|K\|_{\mathrm{op}},\qquad
 \|R-\mathrm{Id}-K\|_{\mathrm{op}}\le\|K\|_{\mathrm{op}}^2/2.
```

More precisely $`\|(R-\mathrm{Id}-K)v\|\le\|K\|_{\mathrm{op}}\|Kv\|/2`$ by the same integration. Let $`s=\sqrt2\|K\|_F`$ and $`t=\|h\|`$. Skew symmetry gives $`\|K\|_{\mathrm{op}}\le s/2`$ since the nonzero singular values come in pairs. The triangle inequality and the identities above bound the deviation by

```math
 \|K\|_{\mathrm{op}}\left(t+\tfrac12\sqrt3\|K\|_F\right)
 \le \frac{s}{2}\left(t+\sqrt{3/8}\,s\right)
 \le \frac{s^2+t^2}{2}.
```

The last step uses $`st\le s^2/4+t^2`$.

Define continuous scores on $`S`$ by

```math
 g_i(x)=x_i-\min_j x_j,\qquad
 f_i(x)=\min\{g_i(x)+1/1000,\sqrt2\,d(x,E_i)\}.
```

The second term can be omitted for an empty set. These scores vanish precisely on the respective sets. The hypothesis and the Lipschitz bound on $`g_i`$ imply

```math
 -1/8\le f_i(x)-g_i(x)\le 1/1000.
```

Consider the continuous map $`F(K,h)_A=d_A P_A f(x_A)`$. The norm of the difference from $`(P_A R(v_A+h_A))_A`$ is bounded by

```math
 (1/8+1/1000)\sqrt{\tfrac23(12+r^2)}.
```

In fact $`P_Ag(x_A)=P_Ax_A`$, the projection of three numbers in an interval of length $`l`$ onto their sum-zero plane has norm at most $`l\sqrt{2/3}`$ by maximizing at a corner, and $`\sum_A d_A^2\le12+r^2`$.

We have

```math
 \|F(K,h)-T(K,h)\|\le
 r^2/2+(1/8+1/1000)\sqrt{\tfrac23(12+r^2)}\lt r.
```

Consequently $`(K,h)\mapsto(K,h)-T^{-1}F(K,h)`$ maps the parameter ball into itself. Brouwer's fixed point theorem gives a zero of $`F`$.

At any such zero, for each $`A`$ the three scores outside $`A`$ agree. For $`i\in A`$, before rotation the $`i`$-coordinate of $`v_A+h_A`$ exceeds the smallest outside coordinate by at least one, since those three coordinates average $`-2/5`$. Normalizing and rotating therefore gives

```math
 g_i(x_A)\ge \frac{1}{\sqrt{6/5+r^2}}-\sqrt2\,r/2>1/8.
```

So $`x_A`$ is in neither set indexed by $`A`$. At least one other score vanishes by coverage. All three vanish, as required. The maximum-weight argument proves the theorem.

## Scope and checks

This is a written argument with author checks only. The equality statement concerns the ten points and their incidences, without claiming uniqueness of the cells. The argument uses the coordinate hypothesis to keep the fixed point in the test region. The [smooth deformation in higher dimensions](proof.md) works because the zero-sum motions can then include more than rotations.

The sources and the distinction from the Borsuk number of arbitrary sets are in the [source notes](sources.md). Further searches on local optimality and rigidity, the Petersen graph, five-set covers and four-dimensional partitions did not turn up this conclusion. The local optimality search in [*Searching for Distance Graph Embeddings and Optimal Partitions of Compact Sets in Euclidean Space*](https://www.researchgate.net/publication/374079179) treats partitions of the two-sphere. The present result addresses the three-sphere. There is no independent review or Lean verification.
