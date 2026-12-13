# The leading term for triangles in six dimensions

For every fixed positive area, the maximum number of unordered triangles of that area among $n$ distinct points of $`\mathbb R^6`$ is

```math
\left(\frac1{27}+o(1)\right)n^3 .
```

More generally, there is a finite criterion for the leading term in every dimension in the conjecture.

## From finite sets to a weighted problem on arcs

Take $r$ free vertices and dimension $`2r`$. Call an $r$-uniform hypergraph realizable if one can attach a nonconstant analytic arc to each vertex so that each edge gives the prescribed positive volume on the whole product of its arcs. Only the prescribed edges are required. This definition can also be used for the extra fixed origin version. For every realizable hypergraph $H$ and vertex weights $`p_i\ge0`$ with sum one, put

```math
L(H,p)=\sum_{e\in H}\prod_{i\in e} p_i .
```

The asymptotic maximum count divided by $`n^r`$ equals the supremum of $L$ over finite realizable hypergraphs. For the lower bound take $`p_i n+O(1)`$ distinct representatives on each arc, avoiding all previously chosen points. Distinct edges yield disjoint collections of unordered tuples.

For the upper bound let the limsup divided by $`n^r`$ be $a$ and fix $`0\lt b\lt a`$. For sufficiently large fixed $m$ and infinitely many $n$, a uniform $m$-subset of a maximizing point set spans more than $`b m^r`$ edges with probability bounded below by a positive constant depending only on $a,b,m$. Indeed the expectation is the count times $`\binom mr/\binom nr`$, and the variable is bounded by $`m^r`$. By assigning labels uniformly and passing to a subsequence there is a fixed labelled $m$-vertex pattern $H$ with more than $`b m^r`$ edges occurring on a positive proportion of injective tuples. The [partite counting argument](finite.md) with $m$ parts gives a complete product of such tuples with $`3^{2r}+1`$ choices per label. Enlarging all parts to their quadratic zero sets as in the same proof gives a realization of $H$ by arcs. Uniform weights then give $`L(H,p)>b`$.

For fixed $H$, choose a maximizing weight vector with the fewest positive coordinates. Every two vertices of its support occur together in an edge supported entirely there. Otherwise their fixed combined weight can be put on just one of them because the objective is affine in the split. We may restrict to the support, discarding all other vertices.

## Two perpendicular directions per vertex for triangles

For an arc write $U_i$ for the linear span of its differences. This space is unchanged on restricting to any nonempty open subinterval, by analytic continuation applied to linear functionals.

Consider one realized triple. In the order of the [dimension proof](dimension.md), every nonsink has at least two outgoing arrows because the rows of $W$ sum to zero and its diagonal vanishes. A strict partial order on three elements with this property has at least two sinks. At a sink $i$ the velocity $`x_i'=n_i`$ is orthogonal to $`x_j-x_i`$ for each other vertex $j$, throughout the parameter box. Varying $x_j$ shows $`U_i\perp U_j`$, since the velocities of an arc span its differences. Each pair contains a sink, so the three spaces are mutually perpendicular.

At a sink, distance from any fixed point of another arc is constant, hence $`\dim U_i\ge2`$. For the remaining vertex, if any, a line of variation would have direction perpendicular to both sink spaces. The squared distance to the line joining a fixed pair of sink points would be constant along an interval of that line of variation. Its direction must therefore be parallel to the joining line, for every pair of sink points. Fixing one point and varying the other would put a sink arc in a line, a contradiction. Thus all three spaces have dimension two.

On a minimum support maximizing $L$ with $L>0$, every pair therefore has perpendicular two-planes in six dimensions. There can be at most three vertices. The arithmetic-geometric mean inequality gives $`L\le 1/27`$, with equality possible for three orthogonal circles. This proves the formula.

In the pinned version with two free vertices in four dimensions, at least one is a sink. Its velocity is orthogonal to both position vectors. A line of variation for the other would have to be parallel to every radius of the sink arc, by the same squared-distance test against the line through the origin and the sink point. The argument gives $`(1/4+o(1))n^2`$ in that case.

## Why congruence cannot simply be assumed

Let the two sinks in six dimensions trace unit circles in perpendicular planes, translated by opposite vectors $`(a,0)`$ and $`(-a,0)`$ in a third perpendicular plane, with $`a>0`$. For the vertex $`(x,y)`$ in that third plane, four times the squared area is

```math
1+2a^2+2x^2+(2+4a^2)y^2 .
```

Thus a noncircular ellipse completes the product at constant area. Distances to the first circle vary. For more free vertices the order may have more than one nonsink, so the three-vertex orthogonality argument alone does not settle the whole conjecture.
