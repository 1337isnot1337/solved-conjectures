# Removing a circle and counting the remaining products

The [weighted problem](triangles.md) has sharp bound $`r^{-r}`$ for the unpinned problem with $`2\le r\le5`$ and the prescribed-vertex problem with $`1\le r\le4`$. This gives the leading term $`(n/5)^5`$ for four-dimensional simplices in ten dimensions and $`(n/4)^4`$ for those with a prescribed vertex in eight dimensions. We give a single argument covering the smaller cases as well.

## The class used for the induction

Let $`x_j`$ range independently on analytic arcs in $`\mathbb R^{2r}`$. Besides the unpinned problem we consider the Gram determinant of the columns $`X_j=(x_j,h)`$ for a common fixed $`h\ge0`$. Call this the lifted problem. Require that on each hyperedge the determinant is a positive constant on the product. Constants may differ across edges. For $`h=0`$ this includes the problem with a prescribed vertex.

For $`r\ge2`$, all factors on an edge are ellipses, and their direction planes $`U_j`$ form a direct sum. Write $`c_j`$ for the centers and $`D_j=A_j A_j^T`$ for the matrices of the ellipses in the [structure theorem](structure.md). The planes, centers and matrices are intrinsic, since an arc determines its ellipse. For $`h>0`$, to see this, place the arcs in the original space and add one more factor, a circle of radius $h$ in a new orthogonal two-plane centered at the origin. The squared unpinned volume times the squared factorial is exactly the given Gram determinant, by taking the new point as base. Apply the structure theorem to these $`r+1`$ factors. For $`h=0`$ use the pinned theorem directly.

In either the lifted or unpinned setting, on each edge $E$ there are positive $`b_j`$ such that

```math
\sum_{j\in E} b_j D_j
=I+\sum_{j\in E} b_j(c_j-c)(c_j-c)^T+\beta cc^T .
```

In the unpinned case $`\beta=0`$, and $c$ is the weighted mean of the centers. For $`h=0`$ take $`\beta=0`$ and $`c=0`$. For $`h>0`$ take the weight $`\beta`$ of the added circle and $`c=(\sum b_j c_j)/(\beta+\sum b_j)`$. Indeed this last identity follows by projecting the augmented identity onto the original space and using the weighted mean formula there.

## Sinks and blockers

Use the order in [Section 3 of the dimension argument](dimension.md#3-orthogonal-normals-and-the-order-of-dependence), applied directly to the columns $`X_j`$ in the lifted problem. In the unpinned problem take the order on the original factors. Write $a=1$ for lifted problems and $a=2$ for unpinned ones. There are at least $a$ sinks in each edge. In the unpinned problem a nonsink has at least two successors by the zero row sums.

A sink $i$ is circular. At a sink the velocity is orthogonal to the differences to all other points and also to the position vector in the lifted problem. Thus distance to each fixed other point is constant, so all those points have the same projection onto $`U_i`$ as $`c_i`$. For the lifted problem the projection of $`c_i`$ itself onto $`U_i`$ is zero. Conversely these properties of a circle imply it is a sink, by orthogonality of the velocity.

Call a vertex eligible if it is a sink in some edge. For such an $i$, let $`B_i`$ be the set of **other** vertices whose arcs do not project identically onto $`U_i`$ at the projection of $`c_i`$. Call these vertices blockers of $i$.

We use two elementary restrictions.

1. If $`r\ge a+1`$, in each edge the number of sinks plus the number of ineligible vertices is at least $`a+1`$. Indeed, a circular nonsink must have at least $`a+1`$ successors. With only $a$ successors its velocity projects onto the moving span in a fixed line when all other variables are fixed, by the velocity decomposition. The line is spanned by a single later column or by a difference of two later points. The projected velocity is also the projection onto the span of the other columns, or onto the span of differences of the other points, since its own coefficient is zero. Thus the projection of $`U_i`$ onto this fixed span has rank at most one, as the circle velocities span $`U_i`$. Yet the squared distance to the span of the other columns, or the affine hull of the other points, is constant by the base and height formula. On a circle this requires the quadratic form of the orthogonal projection onto the fixed direction space to restrict to a scalar on $`U_i`$, by the second harmonics. Rank at most one forces zero. This contradicts the nonsink condition. Now take a last nonsink in a linear extension. Either it is ineligible or there are at least $`a+1`$ sinks after it. The case of all sinks is immediate.

2. Suppose the hypergraph covers all pairs, so any two distinct planes have zero intersection. **Every edge either has $i$ as a sink or contains at least two blockers of $i$.** For an edge containing $i$, just one blocker would give projection rank at most one as above. For the unpinned setting with $`r\ge3`$, use one of the nonblockers as base. Thus no blocker is possible in this case. For $r=2$ unpinned, both vertices are sinks.

   For an edge omitting $i$, split the space as $`U_i\oplus U_i^\perp`$, translating first by $`c_i`$ in the unpinned case. With no blockers the direction planes fail to span. With just one blocker $j$, all other matrices $`A_k`$ and centers $`c_k`$ have zero first block. Write $`A_j=\binom{F}{G}`$ for its two row blocks. The first diagonal block of the matrix identity gives $`b_j FF^T\ge I_2`$, so $F$ is invertible. The first block of $c$ is a scalar multiple of that of $`c_j`$ by the center formula. The off-diagonal block of the right side therefore has rank at most one. Thus $`b_j FG^T`$ has rank at most one, and so does $G$. This puts a nonzero vector of $`U_j`$ in $`U_i`$, a contradiction.

## The link at a sink

Fix $i$ and retain just the edges where it is a sink, deleting $i$ from them. This family is the link used below. Only vertices outside $`B_i\cup\{i\}`$ are used. It is a lifted problem with $`r-1`$ moving vertices.

In the lifted problem, fix a point on circle $i$ and project orthogonally off the line through its column $`X_i`$. This multiplies the new Gram determinant by $`|X_i|^2`$ to recover the old one. The other columns lie in the affine space $`\{(z,h): z\in U_i^\perp\}`$. Projection is injective there because $`X_i`$ has nonzero component in $`U_i`$. The projected affine space has dimension $`2r-2`$. In orthonormal coordinates along its direction space and the displacement from the origin to its nearest point, the columns have the required form with a new common height, possibly zero.

For the unpinned problem translate first by $`c_i`$, fix the point on the circle and use it as base. All other point differences have the same component in $`U_i`$ of length the circle radius, and the varying components lie in $`U_i^\perp`$. This too is a lifted problem. Both transformations are common to the whole link and preserve the nonconstancy of the arcs.

## The weight calculation

The lifted case $r=1$ is immediate. For $`r\ge2`$, suppose the lifted bound holds at $`r-1`$. It suffices to treat $`r\ge a+1`$, since the unpinned case $r=2$ follows from pairwise orthogonality on a pair-covered support.

Choose maximizing weights $`p_i`$ of total one with minimum support and restrict to that support, as in the [weighted reduction](triangles.md). Suppose $`\lambda=L(H,p)>r^{-r}`$. Draw a random edge with probability $`\prod_{i\in E}p_i/\lambda`$. The probability $`t_i`$ of incidence with $i$ equals $`rp_i`$, since all first derivatives of $L$ at the maximum on this support agree, and homogeneity gives their value $`r\lambda`$. Write $`s_i`$ for the probability that $i$ is a sink and $`x_i=s_i/t_i`$.

For eligible $i$ the blocker bound and the lifted induction hypothesis on the link give

```math
\begin{aligned}
\sum_{j\in B_i} t_j &\ge 2(1-s_i),
\\ \lambda s_i &\le p_i \left(\frac{1-p_i-\sum_{j\in B_i}p_j}{r-1}\right)^{r-1}.
\end{aligned}
```

Combining yields

```math
x_i\lt \left(1-\frac{1+t_i(1-2x_i)}{r-1}\right)^{r-1}.
```

If $`x_i\ge1/2`$, then $`t_i\le1`$ bounds the right side by $`\exp(2x_i-2)\le x_i`$. The last inequality follows by differentiating $`\log x-2x+2`$ on $`[1/2,1]`$. Thus $`x_i\lt 1/2`$, and the last display now gives

```math
x_i\lt q_r=\left(\frac{r-2}{r-1}\right)^{r-1}.
```

This already precludes $r=2$. Let $`S=\sum_i s_i`$ be the expected number of sinks and let $T$ be the expected number of ineligible vertices. Then

```math
a\le S\lt q_r(r-T),\qquad S+T\ge a+1.
```

Consequently $`(1-q_r)S\lt q_r(r-a-1)`$, which requires $`a\lt (r-1)q_r`$. For the lifted problems up to $r=4$ this fails, since $`3q_4=8/9`$ and $`2q_3=1/2`$. Thus induction establishes all those cases. For unpinned problems up to $r=5$ the link estimate is now available and the same necessary condition fails, since $`4q_5=81/64\lt2`$. This proves the claimed bounds. Equality of the leading constants follows from the orthogonal circles construction.
