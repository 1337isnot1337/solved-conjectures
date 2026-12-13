# Stability at line diameter three with few repeated two-step walks

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Walk compactness](WALKS.md) · [Sources and general question](SOURCES.md)

**Theorem.** Let $`G_i`$ be finite simple graphs of maximum degree at most $`d_i\to\infty`$ and line graph diameter at most three. Write $`A_i`$ for adjacency and $`S_i`$ for the zero-one support of $`A_i^2`$. Suppose

```math
\sum_{x,y}((A_i^2)_{xy}-(S_i)_{xy})=o(d_i^4).
\tag{1}
```

Then $`|E(G_i)|\le(1+o(1))d_i^3`$. Moreover if $`|E(G_i)|\ge(1-o(1))d_i^3`$ there are disjoint vertex sets $`B_i,C_i`$ of sizes $`(1+o(1))d_i^2`$ with the following properties.

* All but $`o(d_i^3)`$ edges run between the two sets.
* Every vertex of either set has $`(1-o(1))d_i`$ neighbors in the other, uniformly.
* All but $`o(d_i^4)`$ ordered pairs of distinct vertices of either set have exactly one common neighbor in the other.

There is no minimum degree assumption. The statement covers graphs with $`o(d_i^4)`$ four-cycles, including all four-cycle-free graphs. Indeed off the diagonal each excess at multiplicity $`r\ge1`$ is at most $`\binom r2`$, whose sum counts each four-cycle four times. The diagonal contributes at most twice the number of edges, which is $`O(d_i^3)`$ as shown below. Projective-plane incidence graphs attain the leading coefficient. The conclusion does not assert completion to a projective plane.

The [earlier argument](WALKS.md) treats strict excess at higher diameters. Here we handle the equality limit. Two features are useful. Weighting vertices by degree avoids a bound on the number of vertices. Replacing the two edge kernels first in a four-variable integral preserves the full edge constraint.

## Degree weights

Drop isolated vertices. It suffices to consider a subsequence with $`m=|E(G_i)|\ge(1-o(1))d^3`$, writing $`d=d_i`$. For any two edges some pair of endpoints is joined by a walk of length two. For distance one switch the starting endpoint and first cross the starting edge, and for distance zero take a two-step return. Thus for each edge $`xy`$ the supports of the rows at $`x,y`$ together meet every edge. In particular

```math
m\le d\left(\sum_{z\sim x}\deg(z)+\sum_{z\sim y}\deg(z)\right)
\le d^2(\deg(x)+\deg(y))\le2d^3.
\tag{2}
```

Pass to a subsequence with $`L_i=2m/d^3\to L\ge2`$. Identify each vertex $`x`$ with an interval of measure $`(L/L_i)a_i(x)/d^2`$, where $`a_i(x)=\deg(x)/d`$. These partition $`X=[0,L]`$ with Lebesgue measure $`\mu`$. Use the same notation for functions and their interval representations.

Very low degrees have small total measure. For $`0<\delta\lt1/4`$, any vertex $`y`$ with a neighbor of degree below $`\delta d`$ satisfies

```math
\sum_{z\sim y}\deg(z)\ge(1-\delta-o(1))d^2
```

by (2). Thus $`\deg(y)\ge(1-\delta-o(1))d`$, and at most $`(\delta+o(1))d/(1-\delta)`$ of its neighbors have degree below $`\delta d`$. There are $`O(d^2)`$ such $`y`$ by the degree sum. Counting edges from them gives

```math
\limsup_i\mu\{a_i\lt\delta\}=O(\delta).
\tag{3}
```

## Taking a common limit

Let $`T_i`$ represent simple random walk on the intervals, uniform inside each target interval. Its kernel is symmetric because the measures are proportional to degree. Write $`R_i=a_i T_i a_i`$, where functions flanking an operator denote multiplication. Then $`T_i`$ has row integral one, and $`R_i`$ has nonnegative kernel and row integral at most one. At vertex pairs the kernels satisfy

```math
R_i(x,y)=(L_i/L)d(A_i)_{xy},\qquad
(R_i a_i^{-1}R_i)(x,y)=(L_i/L)(A_i^2)_{xy}.
```

By (1) and the interval sizes, $`R_i a_i^{-1} R_i-S_i\to0`$ in kernel $`L^1`$. Here the rescaling error on $`S_i`$ also vanishes. In particular $`R_i^2`$ is bounded above pointwise by $`S_i`$ plus a nonnegative error tending to zero in $`L^1`$.

We use the cut norm $`\|K\|_\square=\sup_{|f|,|g|\le1}|\langle f,Kg\rangle|`$. After common measure-preserving relabelings and a subsequence, $`R_i`$ is cut-Cauchy and $`a_i`$ converges in $`L^1`$ to a function $`a`$. Here are the details. The kernels $`R_i^3`$ are within $`o(1)`$ in $`L^1`$ of kernels bounded between zero and one, by applying $`R_i`$ to the preceding upper bound and clipping. Use [bounded-kernel compactness and the odd-root argument](WALKS.md) on these cubes. For simultaneous convergence with $`a_i`$, start the nested partitions at precision $`2^{-j}`$ by also refining according to the dyadic bins of $`a_i`$ of width $`2^{-j}`$. The number of parts is still bounded at each precision, and convergence of the part sizes makes the binned functions Cauchy at that precision. Telescoping powers and polynomial approximation of the real cube root then give the asserted cut convergence of $`R_i`$. This uses symmetry and contraction on both $`L^2`$ and $`L^\infty`$. By (3), $`0\lt a\le1`$ almost everywhere.

Let $`R`$ be the weak operator limit on $`L^2`$, which exists by cut convergence on bounded tests, contraction and density. It inherits symmetry, positivity preservation and the row bound. The cut convergence holds with this limit by taking a weak limit in one argument of the Cauchy estimate.

The kernels $`S_i`$ converge in cut norm to a kernel $`0\le W\le1`$. Indeed for bounded $`g_i=\min(1/a_i,M)`$, the operators $`R_i g_i R_i`$ converge in cut norm to $`R\min(1/a,M)R`$ by telescoping, since $`g_i`$ converges in $`L^1`$. The omitted kernel has integral at most

```math
\int_{\{a_i\lt1/M\}}\frac{(R_i1)^2}{a_i}\,d\mu
\le\int_{\{a_i\lt1/M\}}a_i\,d\mu\le L/M .
```

Thus $`S_i`$ is cut-Cauchy. A bounded weak limit against integrable tests gives $`W`$ as claimed.

The operator $`R`$ itself has a nonnegative square-integrable kernel. In fact for any measurable set $`B`$,

```math
\|R1_B\|_2^2\le \int_{B\times B} W\,d\mu^2\le\mu(B)^2,
```

by the preceding truncation with $`M\ge1`$ and passage to the limit. Summing after division by $`\mu(B)`$ over each dyadic partition bounds the squared Hilbert–Schmidt norm of $`R`$ on the step functions by $`L`$. Taking increasingly fine partitions proves the assertion, and positivity on rectangles gives nonnegativity. Consequently

```math
W(x,y)=\int_X\frac{R(x,z)R(y,z)}{a(z)}\,d\mu(z)
```

almost everywhere by monotone convergence on rectangles. In particular the vectors $`v_x=R(x,\cdot)/\sqrt a`$ have norm at most one almost everywhere. To see this, first truncate the weight $`1/a`$ as above. The squared norm of the average of the truncated vectors on a dyadic cell is at most one by the bound on $`W`$. Shrinking cells gives the norm bound, for instance by testing against a countable dense set of unit vectors, and then we let the truncation increase.

Finally $`T_i`$ converges in cut norm to the kernel $`T(x,y)=R(x,y)/(a(x)a(y))`$ of row integral one. On truncating each inverse degree at $`M`$ the convergence follows as above. The discarded integral for $`T_i`$ is at most $`2\mu\{a_i\lt 1/M\}`$ by the unit marginals, tending uniformly to zero in the iterated limit by (3). The bounded truncations of the limit increase to $`T`$ and their integrals tend to $`L`$ by the same estimate, proving convergence. Testing against functions of one variable gives the row assertion.

## Passing the edge condition to the limit

Write

```math
F(U,V)=\int_{X^4} U(x,u)U(y,v)
\prod_{\substack{p\in\{x,u\}\\q\in\{y,v\}}}(1-V(p,q))\,d\mu^4.
```

We have $`F(T_i,S_i)=0`$. Replacing the two copies of $`T_i`$ successively by $`T`$ costs at most $`2L\|T_i-T\|_\square`$. Indeed on fixing the other edge the remaining factors split into two bounded tests, one for each endpoint. Next truncate both copies of $`T`$ at $`M`$ at cost at most $`2L\int(T-M)_+`$. Now we can replace each $`S_i`$ by $`W`$ at cost at most $`L^2 M^2\|S_i-W\|_\square`$ for $`M\ge1`$, by fixing the two other variables. Letting $`i`$ and then $`M`$ tend to infinity gives $`F(T,W)=0`$.

Thus if we sample two edges independently with density $`T/L`$, almost surely at least one cross pair $`p,q`$ satisfies

```math
1=W(p,q)=\langle v_p,v_q\rangle .
```

This requires that $`v_p=v_q`$ be a unit vector. The endpoints of a cross pair are independent with law $`\mu/L`$. By Fubini, equality outside the countably many positive-measure classes of equal unit vectors occurs with probability zero.

Label each sampled edge by the set of these classes met by its endpoints. Almost surely the label is nonempty, and the labels of positive probability form a pairwise intersecting family of sets of size at most two. Either all contain one common class, or the labels are exactly the three pairs on a set of three classes. Indeed a singleton forces the first alternative. Given two distinct labels $`\{B,C\},\{B,D\}`$, a label missing $`B`$ must be $`\{C,D\}`$, and no other new pair can meet all three.

On each positive-measure unit class $`B`$ the rows of $`R`$ coincide almost everywhere. Hence so do the rows of $`aT`$ on division in the second coordinate by $`a`$. Integrating in that coordinate shows $`a`$ is constant there and so are the rows of $`T`$. In particular $`T(x,y)\le1/\mu(B)`$ for almost every $`(x,y)\in B\times X`$ by the column integrals.

If all labels contain $`B`$ then $`2\mu(B)\ge L`$ by counting endpoints. For almost every $`x\in B`$ we have

```math
1=\|v_x\|^2=a(x)^2\int a(y)T(x,y)^2\,d\mu(y)
\le a(x)^2/\mu(B)\le1/\mu(B).
```

Since $`L\ge2`$, we must have $`L=2`$ and $`\mu(B)=1`$. Almost every edge has just one endpoint in $`B`$. The row bound above and unit marginals give $`T=1`$ across $`B,C=X\setminus B`$ and zero within each side, up to null sets. Equality in the display forces $`a=1`$ on both sides almost everywhere.

In the three-pair case the three classes cover $`X`$ up to null sets by the marginals. The kernel $`T`$ is constant on each block by symmetry and vanishes on the three diagonal blocks. On the span of the three normalized indicators its matrix is symmetric with zero diagonal and strictly positive off-diagonal entries, and it annihilates the orthogonal complement. The eigenvalues on the span include $`1`$ and the other two lie in $`[-1,1]`$ with sum $`-1`$. Neither is zero since the determinant is twice the product of the three upper off-diagonal entries. Their squares therefore sum to strictly less than one. This contradicts

```math
2\le L=\int_X \|v_x\|^2\,d\mu(x)
\le\int_{X^2}T(x,y)^2\,d\mu^2\lt 2.
```

## Returning to finite graphs

We have $`L=2`$, $`a_i\to1`$ in $`L^1`$ and $`T_i\to T`$ in cut norm, with $`T`$ the complete bipartite kernel just identified. This already proves the edge bound. Partition the vertices by assigning each independently to the first side with probability the fraction of its interval lying in $`B`$ after relabeling. Since there are no loops, the expected fraction of internal edges equals

```math
L^{-1}\int_{(B\times B)\cup(C\times C)} T_i\,d\mu^2=o(1).
```

Fix a partition with at most this fraction. Discard internal edges and vertices with $`a_i\lt1/2`$. These vertices have measure $`o(1)`$, so we lose only $`o(d^3)`$ edges altogether. The remaining vertices have total original degree deficit $`\sum_x(d-\deg(x))=o(d^3)`$ by $`L^1`$ convergence and their individual interval measures being at least a constant times $`d^{-2}`$. Hence the crossing subgraph too has total deficit $`o(d^3)`$. Each side now has $`(1+o(1))d^2`$ vertices by summing its degrees and deficits.

For uniformity choose $`\eta=\eta_i\to0`$ so slowly that the last total deficit is $`o(\eta^3d^3)`$, $`\|T_i-T\|_\square=o(\eta^3)`$ and $`\eta^2 d^2\to\infty`$. Repeatedly remove any vertex whose current crossing degree is below $`(1-\eta)d`$. If the first $`s=\lceil\eta^2d^2\rceil`$ removals were possible, their deficits at removal would sum to more than $`s\eta d`$. The increase over their initial deficits counts each edge within those $`s`$ vertices once. This would require $`\Omega(\eta^3d^3)`$ such edges. Yet the union $`U`$ of their original intervals has measure $`O(\eta^2)`$ and

```math
\int_{U\times U} T_i\,d\mu^2
\le \mu(U)^2+\|T_i-T\|_\square=o(\eta^3).
```

Each directed edge has mass $`L/(2m)`$ in this integral, a contradiction. The remaining sets $`B_i,C_i`$ have the claimed sizes and degrees and retain all but $`o(d^3)`$ edges.

For ordered pairs of distinct vertices on one side, the sum of the common-neighbor counts on the opposite side is $`(1+o(1))d^4`$ by the degrees. Their excess over the number of covered pairs is at most (1), since removing edges cannot increase the excess at any pair. Thus only $`o(d^4)`$ pairs have count different from one, on each side.

The subsequence argument suffices for the whole sequence. Failure of the bound would give a subsequence with $`L>2`$. Failure of stability would give a subsequence on which every choice of the two sets fails at least one of the stated estimates by a fixed positive proportion. Both are excluded above.

**Scope.** In particular a fixed positive excess over $`d^3`$ along an unbounded sequence requires $`\Omega(d^4)`$ repeated two-step walks and hence $`\Omega(d^4)`$ four-cycles. No upper bound with the proposed coefficient for such sequences follows here. This is a partial result for [Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4), using the [existing source screen](SOURCES.md) and a supplementary search on 12 December 2026 for line diameter three, four-cycle exclusions and stability. No independent mathematical review or Lean verification is claimed.
