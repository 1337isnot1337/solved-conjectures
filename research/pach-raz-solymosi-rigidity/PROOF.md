# Dense planar frameworks with no rigid part on three or more vertices

OpenAI Codex and Cinna Davis

A classical flexible framework puts the two classes of a complete bipartite graph on perpendicular lines. Each vertex then has all its neighbors on one line. Take a translated copy and join corresponding vertices. The new neighbor at each vertex lies off that line. Rotating the translation vector gives a second motion, which prevents a rigid part from spanning the two copies.

## The question

Let $`G=(V,E)`$ be a finite simple graph on $`n`$ vertices. A planar framework consists of $`G`$ and a placement $`p:V\to\mathbb R^2`$. Its bars are the edges of $`G`$. Two placements are equivalent if they agree on all bar lengths. They are congruent if they agree on the distances between all pairs of labeled vertices. The framework is rigid if every sufficiently close equivalent placement is congruent to $`p`$.

In *Erdős’s unit distance problem and rigidity*, Pach, Raz and Solymosi ask whether the following two conditions force a rigid subgraph on at least four vertices, with the placement inherited from $`p`$.

* The graph has $`\lvert E\rvert\gtrsim n^{7/6}`$.
* For every vertex $`v`$, there is no line containing all of $`p(N_G(v))`$.

See Definition 2 and Conjecture 7 in <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>. The placement in this question can have different bar lengths.

**Theorem.** For every integer $`m\ge 2`$ there is an injectively placed bipartite framework with

```math
n=4m,\qquad \lvert E\rvert=\frac{n^2}{8}+\frac n2
```

such that every neighborhood meets the second condition, no two bars at a vertex are parallel, and every subframework on at least three vertices is flexible.

The ratio of this edge count to $`n^{7/6}`$ tends to infinity. This disproves Conjecture 7. The same examples disprove Theorem 5 as stated in that paper, which assumes $`\lvert E\rvert=\Omega(n^{1+\alpha})`$ for fixed $`\alpha>1/2`$ and sufficiently large $`n`$. Take $`\alpha=3/4`$.

## How to exclude every rigid part

Suppose $`G`$ is triangle-free. Assume that for each nonedge $`uv`$ of $`G`$ there are placements arbitrarily close to $`p`$ that preserve every bar length and change the distance between $`u`$ and $`v`$.

Take any subgraph on at least three vertices. Among any three of its vertices there is a nonedge of the **whole graph**. Restrict placements that change this distance to the vertices of the subgraph. They are arbitrarily close and equivalent to its inherited placement, yet they change a pair distance. This rules out rigidity even if the subgraph omits some of the available edges. We may choose a different motion for each nonedge.

## Two copies and a matching

Write $`H=K_{m,m}`$ with classes $`a_1,\ldots,a_m`$ and $`b_1,\ldots,b_m`$. Use the Dixon mechanism of the first kind, described on page 4 of Hellmuth Stachel’s *On the Flexibility and Symmetry of Overconstrained Mechanisms*, <https://www.geometrie.tuwien.ac.at/stachel/royal_preprint.pdf#page=4>. For $`\lvert t\rvert\lt 1/2`$ set

```math
q_{a_i}(t)=(\sqrt{i^2+t},0),\qquad
q_{b_j}(t)=(0,\sqrt{j^2-t}).
```

The squared length of $`a_i b_j`$ is always $`i^2+j^2`$. In either class the distance between distinct indices $`i,j`$ is

```math
\frac{\lvert i^2-j^2\rvert}{\sqrt{i^2\pm t}+\sqrt{j^2\pm t}},
```

where both signs are positive for the first class and both negative for the second. The denominator is strictly monotone, so this motion changes every within-class distance.

For each label $`u`$ of $`H`$ put one vertex in each of two copies and join the two by a bar. Keep all edges of both copies. With $`d=(4m,4m)`$ and $`R_\theta`$ the rotation about the origin through angle $`\theta`$, place the two vertices at

```math
q_u(t),\qquad q_u(t)+R_\theta d.
```

At $`t=\theta=0`$ the copies lie in disjoint squares $`[0,m]^2`$ and $`[4m,5m]^2`$, with all vertices distinct. This is the specified placement. Small parameter changes preserve injectivity by continuity. Each matching bar has length $`\lVert d\rVert`$, and both copies retain every original bar length.

At each vertex the $`m`$ neighbors in its copy lie on the opposite axis of that copy. The matching neighbor lies in the other square, off that axis. Since $`m\ge 2`$, the neighbors cannot all lie on a line. At a fixed vertex the original bars have distinct negative slopes $`-j/i`$, and the matching bar has slope one.

The Dixon motion handles all nonedges within a copy. A nonedge across the copies joins different labels, say $`u`$ in the shifted copy and $`v`$ in the first. Fix $`t=0`$ and put $`c=q_u(0)-q_v(0)\ne 0`$. Its squared distance is

```math
\lVert c+R_\theta d\rVert^2
=\lVert c\rVert^2+\lVert d\rVert^2+2c\cdot R_\theta d.
```

The dot product is a sinusoid of amplitude $`\lVert c\rVert\lVert d\rVert>0`$. It changes arbitrarily close to zero angle, even if its derivative there vanishes.

Reversing the colors in the second copy gives a bipartition of the whole graph. The criterion above excludes every rigid part on three or more vertices. The two copies supply $`2m^2`$ edges and the matching supplies $`2m`$, proving the theorem.

## Spreading the neighbors over several lines

In the two-copy example all but one of the neighbors at each vertex lie on a line. One can also attain the conjectured exponent while keeping the fraction on any line at most $`1/6+o(1)`$.

Fix an integer $`k\ge 2`$. Take the Cartesian product of $`k`$ copies of $`H`$. Its vertices are tuples $`x=(x_0,\ldots,x_{k-1})`$ of labels of $`H`$. An edge changes just one label along an edge of $`H`$. The parity of the number of entries in the second class gives a bipartition. Counting choices of a coordinate and of a new label gives

```math
n=(2m)^k,\qquad \deg(x)=km,\qquad
\lvert E\rvert=\frac{kmn}{2}=\frac{k}{4}n^{1+1/k}.
```

Put $`B=10m`$ and use placements

```math
p_x=\sum_{h=0}^{k-1}B^h R_{\theta_h} q_{x_h}(t_h).
```

Initially all $`t_h=0`$. Choose the angles so that the $`2k`$ rotated axes have distinct directions modulo $`\pi`$. We can also avoid parallel incident bars from different coordinates. Indeed, for each new angle the earlier axes and the finitely many bar directions in earlier copies exclude only finitely many choices modulo $`\pi`$. Within a coordinate the incident directions are already distinct.

To compare two tuples, take any nonempty subset of the coordinates where they differ. If $`h`$ is its largest index, the contribution at $`h`$ to the placement difference has norm at least $`B^h`$, since distinct unscaled points at time zero are at least one unit apart. All lower contributions together have norm at most

```math
2m\sum_{j=0}^{h-1}B^j
=2m\frac{B^h-1}{B-1}\lt B^h.
```

Thus the sum over any such subset is nonzero. In particular the placement is injective.

Every bar difference has just one nonzero summand, so independent changes of the times and angles preserve its length. For a nonedge differing in just one coordinate the two labels there lie in the same class. Vary the time of that coordinate. If the tuples differ in at least two coordinates, rotate one differing summand while keeping the rest fixed. The remaining sum is nonzero by the subset estimate, so the same sinusoid calculation changes the distance. The triangle-free criterion applies again.

At any vertex, changing coordinate $`h`$ gives $`m`$ neighbors on a line parallel to one of the two rotated axes for $`h`$. These $`k`$ lines have distinct directions. A line can coincide with at most one of them and then meets each other line at most once. A line distinct from all of them contains at most $`k`$ neighbors. The maximum is therefore at most $`m+k-1`$, strictly less than $`km`$.

For $`k=6`$ this gives $`\tfrac32 n^{7/6}`$ edges and at most $`(m+5)/(6m)`$ of any neighborhood on one line.

## Scope

The earlier theorem of Raz and Solymosi assumes that no three vertices lie on a line, a hypothesis our examples violate for $`m\ge 3`$. See <https://doi.org/10.4230/LIPIcs.SoCG.2020.65> and <https://doi.org/10.1007/s00454-022-00477-7>.

In a unit embedding the distinct neighbors of a vertex lie on a circle about it, which a line meets in at most two points. The bars in our constructions have different lengths. These examples leave the unit-embedding version undecided and give no bound on the number of unit distances in a planar point set.
