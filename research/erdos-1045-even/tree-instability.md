# A signed radial variation forces a cycle

**Theorem.** For every $`n\ge100000`$, a planar maximizer of the product of pairwise distances subject to diameter at most two has an odd unicyclic diameter graph. All its active distance constraints have linearly independent differentials and strictly positive Lagrange multipliers.

The conclusion concerns the entire graph, with an edge for each pair at distance two. The proof does not use parity of $`n`$. It does not determine the cycle length. For the [even-order problem](README.md) one would need precisely three leaves with further symmetry.

[Hu](https://github.com/Rogerhu12/Erdos1045/blob/main/paper/Erdos1045.pdf) proves a much more detailed classification, including strict positivity, for very large even orders. His project states the sufficient even threshold $`2^{10^{120}}`$. The method here uses only coarse roundness and angular counts, avoiding the need to determine all nearest antipodal contacts first. The numerical inequalities in this proof and the [angular estimate](angular-counts.md) have a [rational check](check_constants.py).

## 1. The graph and its multipliers

Use complex coordinates and let

```math
L=\sum_{i\lt j}\log |z_i-z_j|,\qquad
g_{ij}=\log(|z_i-z_j|/2),\qquad M=\binom n2 .
```

Maximizing $`L`$ is equivalent to maximizing the ordered product $`\Delta=e^{2L}`$. An optimizer exists by compactness after translation, and the regular polygon on the unit circle gives $`\Delta\ge n^n`$ by the derivative of $`z^n-1`$. The points are distinct.

Recall the diameter-graph argument of [Cambie, Decadt, Dong, Hu and Tang, `2](https://arxiv.org/pdf/2603.07088#page=5). If the graph were disconnected, translating a component slightly would be feasible in all directions. The product of distances across the cut is the modulus of a nonconstant polynomial in the translation, impossible at an interior maximum. Every point is now an endpoint of a diameter and is strictly exposed by the supporting line perpendicular to that diameter. Two disjoint diameters cross. Indeed, if they were opposite sides of a convex quadrilateral, the sum of the diagonals would strictly exceed the sum of these sides by the triangle inequality at the crossing.

For an edge on a cycle, the path back between its endpoints crosses the edge's line at every step except the first and last. The first and last internal vertices are on the same side, since the first and last steps meet each other (at a common vertex for a triangle, by crossing otherwise). Thus the cycle is odd. Two different cycles sharing two or more vertices would give three internally disjoint paths between two vertices, hence an even cycle. For cycles sharing at most one vertex, an edge of one disjoint from the other would cross all edges of an odd cycle, also impossible. Thus the graph is a tree or has exactly one odd cycle.

The active differentials are independent. In a dependence, inspection at a leaf forces its edge coefficient to vanish. Remove leaves repeatedly. At a remaining cycle vertex, the two edge directions are noncollinear, so both coefficients vanish. The multiplier rule therefore gives unique $`\lambda_e\ge0`$ with

```math
dL=\sum_{e\ \mathrm{active}}\lambda_e\,dg_e,\qquad
\sum_e\lambda_e=M,
```

where the second equality follows by dilation.

**Every bridge already has positive multiplier at every order.** Translate one component obtained by cutting the bridge. Only one constraint crosses this cut at equality. Its strict inward directions form an open half-plane. If the multiplier were zero, the logarithm of the cross product would have zero differential. Its first nonconstant Taylor term would be the real part of a nonzero complex monomial of degree at least two, positive in some strict inward direction. Such a term exists by taking a local analytic logarithm of the nonconstant cross polynomial. This would increase the product along a feasible ray.

It remains to rule out a tree, and a cycle with a zero multiplier. In the first case take the entire tree $`T`$. In the second delete just one zero-multiplier cycle edge to obtain $`T`$. All constraints with positive multiplier are included.

## 2. A radial velocity on a spanning tree

Translate by the center from the [angular estimate](angular-counts.md). Write $`r_i=|z_i|`$ and $`\theta_i=\arg z_i`$. We use only

```math
1-\delta\le r_i\le 1+\delta,\quad
(1-\delta)\mathbb D\subseteq\mathrm{conv}\{z_i\},\quad
\delta=0.009,
```

and angular discrepancy at most $`b=0.0105`$ in fractions of a full turn. The disk is centered at the origin.

For an oriented edge $`ij`$ of $`T`$ put $`D_{ij}=(r_i^2-r_j^2)/4`$. Set a nonzero real value at the root and propagate

```math
u_j=-u_i\frac{1+D_{ij}}{1-D_{ij}}.
```

Since $`|D_{ij}|\le\delta`$, the signs alternate. The velocities $`v_i=u_i z_i`$ are tangent to the tree constraints, since

```math
dg_{ij}[v]=\tfrac12\big((1+D_{ij})u_i+(1-D_{ij})u_j\big).
```

If an edge was omitted, its endpoints have the same sign by oddness. Take the overall sign so that this edge strictly shortens to first order.

Here are two order facts about a spanning tree of pairwise intersecting chords in strict convex position.

1. The two color classes are consecutive blocks around the polygon. Take the parent of an endpoint of a longest tree path. All but at most one of its neighbors are leaves. Choose a leaf $`x`$ extreme in the angular order of neighbors at this parent $`y`$, so all other neighbors of $`y`$ lie on one side of the line $`xy`$. Color that open side together with $`x`$ one color and the remaining vertices the other. Edges not incident to $`y`$ cross $`xy`$. This is the tree coloring.
2. Along a simple tree path, its odd and even subsequences each traverse their block monotonically. List both blocks in the same cyclic sense. For two disjoint tree edges the endpoint orders on the two blocks agree because the chords cross. Applying this to the first and third edges of each consecutive three-edge path propagates the sign of the two-step order comparison. Thus the sum of the lengths of **all** two-step chords on a path is at most the perimeter, at most $`2\pi`$ by the convex width formula.

Normalize $`\min_i |u_i|=1`$. Along a path the log of the absolute ratio telescopes up to a small error. For each step the increment is $`2D+f(D)`$ with $`f(x)=2(\mathop{\mathrm{arctanh}}x-x)`$. The sum of the linear terms has absolute value at most $`2\delta`$. The odd function $`f`$ is Lipschitz with constant $`2\delta^2/(1-\delta^2)`$ on this interval. Pair consecutive steps and use

```math
|D_{ij}+D_{jk}|\le \frac{1+\delta}{2}|z_i-z_k|.
```

The two-step bound and at most one leftover step give

```math
\log\max_i|u_i|\le 2\delta+
\frac{2\delta^2}{1-\delta^2}\big(\pi(1+\delta)+\delta\big)
\lt\log 1.02.
```

## 3. The second variation

The tree level set is smooth by independence, hence it has a smooth curve with the velocity just constructed. It is feasible for small positive time, including at the omitted edge if present. The first derivative of $`L`$ vanishes by stationarity. The second derivative equals the Hessian of $`L-\sum_e\lambda_e g_e`$ on $`v`$, because all positive-multiplier constraints stay fixed. Since this Lagrangian has zero gradient, its second derivative may be calculated along the simpler curve $`z_i e^{u_i t}`$, which need not be feasible.

For each pair the log-distance second derivative on this simpler curve is

```math
K_{ij}(u_i-u_j)^2,\qquad
K_{ij}=-\Re\frac{z_i z_j}{(z_i-z_j)^2}.
```

In particular the necessary inequality is

```math
\sum_{i\lt j} K_{ij}(u_i-u_j)^2
\le \sum_{ij\in T}\lambda_{ij}K_{ij}(u_i-u_j)^2
\le M(1+\delta)^2(1.02)^2\lt 0.530\,n^2. \tag{1}
```

Indeed an active distance is two, so $`K_{ij}\le(1+\delta)^2/4`$.

For any pair let $`\alpha\in(0,\pi]`$ be the smaller angular separation. Put

```math
s=\frac{(r_i-r_j)^2}{4r_i r_j\sin^2(\alpha/2)}.
```

The radial function of the polygon has absolute angular derivative at most $`2\sqrt{\delta}(1+\delta)/(1-\delta)`$ on each edge. In fact it equals the support distance divided by the cosine of the angle to the normal, and that cosine is at least $`(1-\delta)/(1+\delta)`$. This piecewise bound is also a Lipschitz bound. For $`\alpha\le0.2`$ apply it to $`|r_i-r_j|`$ and use $`(\alpha/2)/\sin(\alpha/2)\le0.1/\sin(0.1)`$. For larger angles use $`|r_i-r_j|\le2\delta`$. In either case $`s\lt0.04`$. Expansion gives

```math
K_{ij}
=\frac{1-s\cos\alpha}{(1+s)^2}\frac1{4\sin^2(\alpha/2)}
\ge\frac{0.887}{4\sin^2(\alpha/2)}.
```

All pair contributions on the left of (1) are nonnegative. Across the two color blocks $`|u_i-u_j|\ge2`$, so it suffices to count nearby pairs across the two boundaries.

## 4. Counting across a cut

The chord $`xy`$ in the order argument has length two. Both endpoint radii are at most $`1+\delta`$, and the perpendicular distance of the line from the origin is at most $`\sqrt{(1+\delta)^2-1}`$. Its perpendicular foot is between the endpoints, which are each within radius $`1+\delta`$. More directly, the cosine rule gives angular separation at least $`2\arcsin(1/(1+\delta))`$ (the cosine increases in each radius in this range). Each open arc therefore has fractional length at least $`1/2-\arccos(1/(1+\delta))/\pi`$. The angular discrepancy bound shows that each block has more than $`0.44n`$ vertices.

For each $`1\le k\le\lfloor0.44n\rfloor`$ there are $`2k`$ unordered pairs of opposite colors separated by $`k`$ forward steps, with no repeats over these choices. The half-open arc of these steps contains exactly $`k`$ points, so its angular length is at most $`2\pi(k/n+b)\lt\pi`$. For $`0\lt x\lt\pi`$ we have $`\csc^2 x\ge x^{-2}+1/3`$, by pairing the positive and negative poles in the partial fraction expansion of $`\csc^2 x`$. Consequently

```math
\frac1{n^2}\sum_{\mathrm{opposite\ colors}}\csc^2(\alpha/2)
\ge \frac{2}{\pi^2 n}\sum_{k=1}^{\lfloor0.44n\rfloor}
\frac{k/n}{(k/n+b)^2}+\frac{(0.44-1/n)^2}{3}
\gt 0.625.
```

For the final estimate, the function $`x/(x+b)^2`$ increases then decreases with maximum $`1/(4b)`$. Its right sum divided by $`n`$ through $`\lfloor0.44n\rfloor`$ is at least its integral on $`[0,0.44]`$ minus $`1/(2bn)`$, allowing one maximum over $`n`$ for the decreasing part and one for the incomplete interval. The integral is $`\log(1+0.44/b)+b/(0.44+b)-1`$.

The left side of (1) thus exceeds $`0.887\cdot0.625 n^2\gt 0.530 n^2`$. This contradiction rules out both the tree and the zero-multiplier cycle edge. Together with the bridge argument it proves the theorem.
