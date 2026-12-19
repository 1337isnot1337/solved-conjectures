# A single cyclic transport is primitive on the fourteen directions

Let $`G`$ be a hypothetical solution to [Conway's 99-graph problem](https://alco.centre-mersenne.org/articles/10.5802/alco.418/), with parameters $`(99,14,1,2)`$. A line means a triangle. The fourteen neighbours of each vertex split into seven mate pairs along the lines. On crossing an edge $`xy`$ with line $`xyz`$, take the [fixed rule](../conway-99-transport/COVERS.md)

```math
 T_{xy}:N(x)\to N(y),\qquad y\mapsto z,\qquad z\mapsto x.
```

For every other neighbour $`u`$ of $`x`$, take $`T_{xy}(u)`$ to be the other common neighbour of $`u,y`$. Thus $`T_{yx}`$ is the inverse. Fix a base point. Let $`H`$ be the group on its neighbours obtained by composing these transports around closed walks.

**Theorem.** The action of $`H`$ is primitive. In particular every invariant equivalence relation on the fourteen directions is trivial.

The distinction from [Section 5 of the free-choice argument](../conway-99-transport/PROOF.md#5-two-consequences) is that we always use the same rule on the two exceptional directions. That proof can introduce a transposition by crossing an edge and returning with a different choice. Here every immediate return acts trivially.

## 1. A graph on ordered edges

Make a graph $`D`$ on all 1,386 ordered edges. Each $`(x,u)`$ has the neighbours $`(y,T_{xy}(u))`$ for $`y\sim x`$. It contains the opposite-edge moves of the [ordered connectivity theorem](../conway-99-transport/DIRECTED.md). Thus $`D`$ is connected, proving transitivity of $`H`$. Reversal $`R(x,u)=(u,x)`$ preserves adjacency in $`D`$. It does so for opposite sides of a square and also for the moves $`(x,y)\sim(y,z)`$ around a line.

An invariant partition can be transported to each vertex independently of the chosen path by invariance under all closed walks. The partitions are then carried exactly to one another by every $`T_{xy}`$. By transitivity the blocks have equal size. We must exclude two blocks of size seven and seven blocks of size two.

## 2. Two sevens

Choose a sign for each part at each vertex, giving a matrix $`X`$ with entries $`+1,-1`$ on the ordered edges, each seven times per row, and zero elsewhere. Each transport preserves or reverses signs throughout its row. Define a symmetric signing $`S`$ of the adjacency matrix $`A`$ by

```math
 X_{y,T_{xy}(u)}=S_{xy}X_{xu}
```

on edges. Around every triangle the product of the signs in $`S`$ is one since the initial forward direction is fixed by going round that triangle. We claim

```math
 SX=XA.
```

On the diagonal both sides vanish by the row sums since each $`T_{xy}`$ takes the mate of $`y`$ at $`x`$ to $`x`$. On an edge $`xy`$ with third vertex $`z`$ one has $`S_{xz}X_{zy}=X_{xz}`$. At a nonedge the two common neighbours exchange their roles under the two square moves.

Here is a variant of the [trace argument for covers](../conway-99-transport/COVERS.md#transferring-an-eigenspace). We impose no condition on the two signs of a mate pair. The spectrum of $`A`$ is $`14,3,-4`$ with multiplicities $`1,54,44`$, by $`A^2+A=12I+2J`$ and the trace. The map $`X`$ is injective on the 3-eigenspace. A nonzero kernel there would give a primitive integral $`v`$ with $`Av=3v`$ and $`Xv=0`$. Modulo two, $`X`$ agrees with $`A`$, forcing $`v=0`$ modulo two, a contradiction. Thus $`S`$ has at least 54 eigenvalues equal to 3.

The traces for $`S`$ and $`A`$ agree through degree three since all triangle products are positive. At degree four we just use the upper bound by the unsigned walk count. Therefore for $`p(t)=(t+4)^2(t-14)^2`$,

```math
 54p(3)\le \mathop{\mathrm{tr}}p(S)\le\mathop{\mathrm{tr}}p(A)=54p(3).
```

All remaining eigenvalues are $`-4`$ or 14, and trace zero gives one copy of 14. For an eigenvector $`g`$ there the sum of $`(g_x-S_{xy}g_y)^2`$ over edges vanishes. Scale $`g`$ to have entries in $`\{1,-1\}`$ by connectedness. Multiplying row $`x`$ of $`X`$ by $`g_x`$ now makes the signs constant on edges of $`D`$, impossible by its connectivity.

## 3. Pair blocks force grids

Suppose instead we have invariant matchings, with fixed-point-free involutions $`p_x`$ of $`N(x)`$ satisfying

```math
 T_{xy}p_x=p_yT_{xy}.
```

For a line, if at one of its points the other two points are paired, this holds at all three by transport. Call such a line straight and any other line mixed.

We use an elementary fact. If disjoint lines are matched by three edges, these are the only edges between them, by uniqueness of the triangle on each edge. If three lines are pairwise disjoint and matched, the matchings are consistent. Indeed unmatched points of two lines already have two common neighbours within the two lines. They cannot have a common neighbour on the third line. Such a triple of lines therefore makes a grid, the three-by-three rook graph. In a grid every pair already has the required number of common neighbours. A vertex outside it has at most one neighbour in the grid. Two lines meeting in a point determine at most one grid, by taking the other common neighbour of each pair across the lines outside the intersection.

Write a mixed line in cyclic order $`x_0,x_1,x_2`$, with indices modulo three. Put

```math
 y_i=p_{x_i}(x_{i+1}).
```

The $`y_i`$ lie off the line, in disjoint neighbourhoods. They form a second line because transport along $`x_ix_{i+1}`$ takes $`y_i`$ to $`y_{i+1}`$. Let $`z_i`$ be the third point of $`x_iy_i`$. Transport across $`x_iy_i`$ takes $`y_i`$ to $`z_i`$ and $`x_{i+1}`$ to $`y_{i+1}`$. It follows that

```math
 p_{y_i}(y_{i+1})=z_i.
```

Applying the first step to this second line shows that the $`z_i`$ form a third line. The three lines are disjoint since the $`y_i`$ have only one neighbour each in the first line and conversely. They form a grid by the preceding fact. Transport across $`y_iz_i`$ also gives $`p_{z_i}(z_{i+1})=x_i`$. Thus in grid coordinates each corner pairs its forward row direction with its forward column direction.

## 4. A second grid on a mixed line is impossible

Suppose a different grid contains the same line of $`x_i`$. Write its rows as $`x_{ij}`$ for fixed $`j`$, with $`x_{i0}=x_i`$. Its other rows are disjoint from the first grid. Indeed one more point of intersection would give the common transverse line through the corresponding $`x_i`$, forcing the grids equal.

For each $`j`$ put $`y_{ij}=p_{x_{ij}}(x_{i+1,j})`$. For $`j=1,2`$, transport along $`x_i x_{ij}`$ takes $`y_i`$ to the other common neighbour of $`y_i,x_{ij}`$. This is exactly $`y_{ij}`$ since the row step transports to the row step. Hence $`y_{ij}`$ lies outside both grids. A point of either grid distinct from $`x_i`$ cannot also be adjacent to the corresponding exterior point already adjacent to $`x_i`$. In particular each new row of the second grid is mixed. Section 3 gives $`z_{ij}`$ so that for fixed $`j`$ the three rows $`x_{ij},y_{ij},z_{ij}`$ form a grid. At $`j=0`$ these are the original points.

For fixed $`i`$ and distinct $`j,h`$, transport along $`x_{ij}x_{ih}`$ gives $`y_{ij}\sim y_{ih}`$. Indeed the row neighbour transports to the row neighbour and the paired direction is outside this column line. Now transport along $`y_{ij}y_{ih}`$, again using the square on the two row steps. The paired direction $`z_{ij}`$ is outside this column line since $`x_{ij}`$ is the third point of $`y_{ij}z_{ij}`$ and none of the three $`y`$ points in this column is $`x_{ij}`$. Thus $`z_{ij}\sim z_{ih}`$ too.

These are 27 distinct points. For $`j\ne0`$, both $`y_{ij}`$ and $`z_{ij}`$ are outside the first two grids. For $`z_{ij}`$ this follows by the same exterior-neighbour argument applied to $`z_i,x_{ij}`$. Each of the twelve new points is distinguished by its two neighbours in the original grids, one of $`y_i,z_i`$ in the first and $`x_{ij}`$ in the second.

We have all the edges of the Hamming graph $`H(3,3)`$ on triples over three symbols, adjacent when they differ in one coordinate. Pairs at distance two in it already have two common neighbours, so cannot be adjacent or have any further common neighbour. An extra edge between points at distance three would give a third common neighbour for a distance-two pair by taking one step of a shortest path. Thus the graph is induced.

There are $`27(14-6)=216`$ edges leaving it for 72 exterior points. Each such point sees at most three points of the Hamming graph, since these must differ pairwise in all coordinates. Hence every exterior point sees exactly three. But for two points at distance three there is only one possible third point differing in all coordinates from both. Their two common neighbours, necessarily exterior, must then have the same three neighbours, impossible.

## 5. Doubling the pairing in a grid

Apply Section 3 also in the reverse direction on a mixed line. By Section 4 the grid must be the same. At each corner the other row direction must pair with the other column direction, by disjointness of the pairs. Thus every mixed ordered edge belongs to a grid in which the four directions are paired in two pairs. After choosing the positive directions as in Section 3, the pairing exchanges $`+e_1`$ with $`+e_2`$ and $`-e_1`$ with $`-e_2`$ in ternary coordinates.

The map $`M(x,u)=(x,p_x(u))`$ is an automorphism of $`D`$ by transport invariance. So is $`F=(RM)^3`$, composing from right to left. It fixes every ordered edge of a straight line, since successive steps of $`RM`$ just go round that triangle. For an ordered edge in a mixed grid, each application of $`RM`$ moves its tail in one coordinate and points backwards along that coordinate. Thus the next move is in the other coordinate with opposite sign. After three moves the tail has changed by one of

```math
 \pm(2e_1-e_2),\qquad \pm(2e_2-e_1),
```

which are nonzero. The new tail is in the same grid.

There can be no edge of $`D`$ from a mixed ordered edge to one on a straight line. The tail of the latter would be adjacent to two distinct points of the grid, by applying $`F`$. So it lies inside the grid. But a move in $`D`$ from a grid edge with both tails in the grid stays within it, since all triangle and square completions are already there. And every line of this grid is mixed. This proves the assertion.

Connectedness of $`D`$ now leaves only two possibilities. If every line is mixed then at each point the seven lines partition into pairs, the two lines of each grid at that point, impossible. If every line is straight then $`p`$ pairs the mates everywhere, so every transport preserves mates. This would give a grid through any two intersecting lines, contrary to the [previous mate argument](../conway-99-transport/PROOF.md#transport-of-the-fourteen-neighbors). This excludes both possibilities and proves the theorem.

## 6. A consequence for prisms

By the degree-fourteen list of primitive permutation groups ([Sambale, *Gruppentheorie*, Table 3](https://sambale.be/teach/gt.pdf#page=111)), $`H`$ in its action is one of

```math
 \mathrm{PSL}(2,13),\quad \mathrm{PGL}(2,13),\quad A_{14},\quad S_{14}.
```

In particular it is doubly transitive. The first two possibilities are the actions by fractional linear transformations on the projective line over the field of thirteen elements.

**If two disjoint triangles are joined by a perfect matching, then $`H`$ contains $`A_{14}`$.** Indeed around a line the two directions on the line are fixed. Any triangular prism with that line as one of its ends gives another fixed direction, by following the other line under transport. In a projective linear action three fixed points force the identity. Every external direction would therefore close up, giving twelve prisms at that line. Each opposite-edge move from an edge of this line now reaches a line in one such prism. Applying the same argument on each line reached, ordered connectivity would give twelve prisms at every line. This would preserve mates under every transport. To see this, cross an edge $`xy`$ and consider any line through $`x`$ other than that on $`xy`$. Its prism in the direction of $`y`$ gives the paired images at $`y`$. The exceptional pair is preserved by definition. This was excluded in Section 5.

Consequently in either projective case there are no triangular prisms. The return around each triangle acts on the twelve external directions with cycles all of the same length in $`\{2,3,4,6,12\}`$. Send the two fixed directions to zero and infinity and the return is multiplication by a field unit other than one.

The [source audit and controls](README.md) give further context. This is a necessary condition for existence. No assumption of a graph automorphism was made.
