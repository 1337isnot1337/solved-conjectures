# A width bound for Grünbaum colorings via a double cover

[Genus two, issue #1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342) · Partial result · 12 December 2026

A Grünbaum coloring assigns three edge colors so that every triangular face has all three. Let T be a finite triangulation of a closed connected orientable surface of genus g. Assume every vertex has even degree, and every face has three distinct corners. Parallel edges are allowed.

**Theorem.** In genus two, if T has no Grünbaum coloring, it has at least one of the following.

* A nonseparating cycle of length at most **four**.
* A cycle separating the two handles of length at most **nine**.

In particular, width ten suffices. More generally write r for the shortest nonseparating cycle length and s for the shortest essential separating cycle length, using infinity for an absent type. Put

```math
D=\min\{r,s/2\},\qquad n=2g-2.
```

For $`g\ge2`$ a Grünbaum coloring exists if $`D>6n^{3/2}`$. One can replace this last bound by $`D>Cn\log(2n)`$ for an absolute constant C. Thus **width of order $`g\log(2g)`$ suffices** on orientable surfaces. Width means the length of a shortest essential cycle, equivalently the representativity of a triangulation.

The result leaves the general [simple double torus](README.md) open. It quantifies the orientable case of [Kotrbčík et al., Theorem 17](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=15). That paper also asks about a bound independent of the surface. Our argument allows nonzero color periods around the handles. A proper vertex four-coloring is a stronger requirement, addressed [separately](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/hutchinson-richter-seymour/README.md).

## Rounding a real coordinate

On the universal cover label the vertices by $`\lambda\in\mathbb Z/3`$ so that every triangle has all three labels. Start with one triangle. The label on the third corner across an edge is forced. Around a vertex, propagation alternates the two labels other than the label at the vertex. Even degree makes propagation consistent around that vertex. These dual face boundaries generate the relations on the simply connected cover. Each deck transformation acts by a label permutation, necessarily of the form

```math
\lambda(\gamma v)=\epsilon_\gamma\lambda(v)+b_\gamma,\qquad
\epsilon_\gamma\in\{1,-1\}.
```

The signs multiply by uniqueness. If all signs are positive, the dual graph is bipartite. Indeed the two cyclic orders of labels on positively oriented triangles descend, and they alternate across edges. The cubic bipartite dual decomposes into three perfect matchings by Hall's theorem, giving the coloring.

Suppose some sign is negative. We seek a real number t at each lifted vertex, changing by **strictly less than one** in absolute value on each edge, with

```math
t(\gamma v)=\epsilon_\gamma t(v)+m_\gamma,\qquad
m_\gamma\equiv b_\gamma\pmod3,
```

where $`m_\gamma`$ is an even integer for a positive sign and an odd integer for a negative sign. Round t at each vertex to a nearest integer h congruent to its label modulo three. Break ties on one representative per vertex orbit, then transport the choices by the displayed transformations. This is possible because the action on lifted vertices is free and the transformations are isometries carrying the permitted integers to the permitted integers.

The two rounding errors on an edge are at most $`3/2`$ each. Hence the absolute difference of h is strictly less than four. The end labels differ, so this difference is one or two. Give the four residues modulo four the following values in the Klein four-group.

| Residue | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| Value | 00 | 01 | 11 | 10 |

The translations by two and the reflections $`h\mapsto 1-h`$ and $`h\mapsto 3-h`$ induce addition of 11, 01 and 10 respectively. Thus every deck transformation adds a constant to the group values. Edge differences descend, are nonzero, and sum to zero on a triangle. They are the desired three colors.

## Which periods have to be small?

Let Y be the connected double cover corresponding to the kernel of the sign and let $`\tau`$ exchange the sheets. On Y the translations b define a class in $`H^1(Y;\mathbb Z/3)`$. Conjugating a translation by a reflection negates it, so $`\tau^*b=-b`$.

Write V for the negative eigenspace in $`H^1(Y;\mathbb R)`$ and L for the lattice of integral classes in V. Y has genus $`2g-1`$. Invariant real classes have dimension $`2g`$, since averaging representatives makes them invariant and invariant cochains descend to the base, including invariant primitives of exact cochains. Thus V has dimension $`2g-2`$. The lattice is full since the involution is integral.

There is $`a\in L`$ reducing to $`b/2`$ modulo three. Indeed lift b to any integral class u using the freeness of integral first homology. Take $`a=u-\tau^*u`$, which reduces to $`2b=b/2`$. We want

```math
p\in 2(a+3L),\qquad \lVert p\rVert\lt 1,
```

where the norm of a cohomology class is the minimum largest absolute edge value of a real cocycle representative. Given p, take a minimizing representative and replace it by half its difference with its sheet exchange. This preserves its class and does not increase the norm. Integrate on the universal cover to obtain t. Positive transformations now translate by the even periods of p, reducing to b. One fixed negative transformation acts by a reflection because the differential is negated. Adjust the additive constant of t to make that reflection's offset any odd integer in its prescribed residue class modulo three. This works for all negative transformations by composition with the positive ones.

## A lower bound in the dual lattice

Every nonzero vector in the dual lattice of L has dual norm at least D. Here the factor of two for separating cycles is important.

In the full cohomology of Y the dual norm on homology is the minimum sum of absolute edge weights of a representing real cycle. Indeed a bounded functional on cocycles extends to all edge cochains with the same norm, and annihilating coboundaries says exactly that the resulting chain is a cycle. For an integral class one can attain the minimum with an integral cycle. Fix an integral representative and add the boundary of an optimizing real face chain. Round every face coefficient down after adding the same uniform number in $`[0,1)`$. Each oriented edge gets the difference of the two roundings. This rounds the actual edge weight to one of its two neighboring integers with its original mean. Its expected absolute value is unchanged. Some integral choice attains the minimum.

Any integral functional on L extends integrally to full integral cohomology since L is primitive, being the kernel of $`1+\tau^*`$ in a free abelian group. Represent the extension by integral homology z. Its restriction to V has dual norm equal to the full dual norm of

```math
q=\frac{z-\tau_*z}{2}.
```

Indeed evaluation by q on any class equals evaluation on that class's anti-invariant projection, which does not increase the norm. The projection to the base kills $`2q`$.

If q is nonzero, represent $`2q`$ by a shortest integral cycle. Suppose it has length less than $`2D=\min\{2r,s\}`$. Split it without extra length into closed walks. Each walk with nonzero homology upstairs projects to an essential closed walk, hence has length at least $`\min\{r,s\}`$. There is room for just one such walk. Its projection has zero integral homology. Recursively split that projected walk at repeated vertices, discarding immediate backtracks. No simple piece can be essential separating by the length bound. Nonseparating pieces have nonzero homology on the orientable base and hence would have to occur at least twice, also impossible by length. All the pieces are contractible. Undoing the splits shows the projection was contractible, contradicting nonzero homology upstairs. This proves the dual bound.

## The two-dimensional estimate

In genus two choose lattice coordinates on V, and let K be the closed unit ball for the cohomology norm. Its polar $`K^\circ`$ is the dual unit ball. The dual bound and Minkowski's convex body theorem give

```math
\mathop{\mathrm{area}}(K^\circ)\le4/D^2.
```

By the [planar symmetric Mahler inequality](https://arxiv.org/abs/1507.01481), the product of the two polar areas is at least eight. Thus the body $`B=K/2`$ has area at least $`D^2/2`$. Under the hypotheses $`r\ge5`$ and $`s\ge10`$ this is strictly greater than twelve.

If a vanishes modulo three take p zero. Otherwise vectors congruent to $`0,a,-a`$ modulo $`3L`$ form a sublattice of index three. By Minkowski's theorem the **interior** of B contains a nonzero vector of this sublattice. If its residue is $`a`$ or $`-a`$, take twice the vector with the appropriate sign to get p.

It remains possible that the vector is divisible by three. Then $`3u`$ is interior for some primitive lattice vector u. Use u as the first basis vector. The vertical support of B is at least $`D/2`$ by the dual bound applied to the second coordinate. The horizontal section at height one has length at least

```math
6(1-2/D)>3
```

by joining the segment from $`-3u`$ to $`3u`$ to a top point. If a has zero second coordinate modulo three, one of $`u,-u`$ already works. Otherwise take a sign of a with second coordinate one modulo three. The open section contains an integer with the required first coordinate modulo three. Again we have a vector inside B with the desired residue up to sign. This proves the genus-two assertion.

## More handles

For general g use the [lattice estimate proved in the vertex-coloring study](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/hutchinson-richter-seymour/PERIODS.md) on V with its lattice L and shift $`a/3`$. The preceding dual bound applies to all nonzero dual vectors. The estimate gives $`z\in L`$ with

```math
\lVert a/3-z\rVert\le A(n)/D,
```

where $`A(n)=n^{3/2}`$ or $`A(n)=C_0n\log(2n)`$ for an absolute constant. Taking $`p=2(a-3z)`$ proves the claimed bounds. This use of the lattice estimate allows a single rounding step because group translations disappear on the edges.

## Reproducible check

Run `python3 -B check_heights.py` from this directory. The [checker](check_heights.py) joins two punctured tori along a triangle. One is a square grid with face centers, the other a triangular grid. In the first, the horizontal generator negates labels and sends t to $`3-t`$. In the second it translates labels by one modulo three and t by minus two. The common triangle has constant t of $`3/2`$. The checker uses exact integer arithmetic, including near rounding ties.

Subdivide each edge into k parts and use the regular triangular grid in each face, with $`k\equiv1\pmod3`$. At a point of integer barycentric weights summing to k, use the weighted sum of the labels modulo three and the weighted **average** of the t values. This preserves the two transformation laws. The last example has width at least ten. At a starting vertex of any walk of length at most nine that returns to its start, some original barycentric coordinate is at least one third. The coordinate of that fixed original vertex, extended by zero on nonincident faces, changes by at most $`1/16`$ per edge. Every visited vertex is within four steps of the start. The walk stays in the open star where the coordinate is positive and is contractible.

| k | Vertices | Edges | Triangles | Vertices with a tie |
| --- | ---: | ---: | ---: | ---: |
| 1 | 33 | 105 | 70 | 13 |
| 4 | 558 | 1,680 | 1,120 | 150 |
| 16 | 8,958 | 26,880 | 17,920 | 2,254 |

The checks cover orientability, links, Euler characteristic, even degrees, all six label permutations by propagation, agreement on shared edges and the three colors per face. These are tests of the construction. The general bounds use the written proof.
