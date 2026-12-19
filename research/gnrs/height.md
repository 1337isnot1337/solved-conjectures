# Preserving a prescribed distance

All metrics are finite. A cut metric here allows zero distances and is a nonnegative combination of cut semimetrics. For a real function its absolute difference is a cut metric by sweeping thresholds. We freely average cut metrics. There are only finitely many nonconstant cuts, and each expected weight is finite if all expected distances are finite.

**Claim.** For each fixed orientable genus bound $`g`$ there is $`c_g>0`$ with the following property. In a connected positively weighted graph which becomes a disjoint union of graphs of genus at most $`g`$ upon deleting at most one vertex, prescribe two vertices $`s,t`$. There is a cut metric $`D`$ with

```math
c_g d\le D\le d,\qquad D(s,t)=d(s,t).
```

We first prove a local construction. All implicit constants below can depend on the genus bound. We use [uniform padding](audit.md) in the graph metric. At any scale $`R`$ we can sample a partition into sets of diameter at most $`R`$ in which each point has probability at least $`\pi>0`$ that its closed ball of radius $`\alpha R`$ stays in its part, with $`0\lt\alpha\le 1/8`$.

## 1. Putting a binary law inside a prescribed height

Fix a 1-Lipschitz function $`h`$. We seek metrics between $`|\Delta h|`$ and $`d`$, where differences refer to the pair being tested. For example, for any real 1-Lipschitz $`u`$ the average of the two absolute differences of $`h+u,h-u`$ is $`\max(|\Delta h|,|\Delta u|)`$.

Use any disjoint cells $`C`$ with associated scales $`R=R_C>0`$. Suppose that on each we have a random bit $`Y_x`$ for every $`x\in C`$, jointly sampled, with the following bounds for $`x,y\in C`$, $`h(x)\le h(y)`$, $`l=d(x,y)`$, $`b=h(y)-h(x)`$.

```math
\Pr[Y_x\ne Y_y]\ge \beta l/R,\qquad
\Pr[Y_x=1,Y_y=0]\le(l-b)/(2R),\qquad
\Pr[Y_x\ne Y_y]\le l/R .
```

Here $`\beta>0`$ is uniform. Cells that have no such law can be omitted. Put $`p_x=\mathbb E Y_x`$ and let

```math
w_x=\min(R,d(x,V\setminus C)),\qquad
F(x)=h(x)+\tfrac18 w_x(Y_x-p_x)
```

inside cells, with $`F=h`$ elsewhere. Distance to the empty set is infinite. The cut metric $`D_h(x,y)=\mathbb E|F(x)-F(y)|`$ dominates $`|\Delta h|`$. It is at most $`d`$. Indeed on one cell, set $`Z_x=w_x(Y_x-p_x)`$. In $`Z_x-Z_y`$ the term $`w_x(Y_x-Y_y)`$ leaves an error of magnitude at most $`2l`$, since $`w`$ is 1-Lipschitz there and $`|p_x-p_y|\le l/R`$. If $`b\le l/2`$, the triangle inequality gives $`D_h\le b+3l/8`$. Otherwise a positive $`F(x)-F(y)`$ requires the reverse change $`Y_x=1,Y_y=0`$ and is then at most $`R/8`$. Thus

```math
D_h=b+2\mathbb E(F(x)-F(y))_+\le b+(l-b)/8.
```

For a pair outside any common cell, each perturbation has magnitude at most $`l/8`$. Use the triangle inequality for $`b\le l/2`$ and the fixed sign otherwise.

If $`w_x\ge\alpha R`$ and $`l\le\alpha R/8`$, then $`D_h(x,y)\ge c l`$ for a uniform $`c>0`$. To see this, if $`b\ge\alpha R/32`$ use $`D_h\ge b`$ (use absolute height difference if the orientation is reversed). Otherwise, on a change of bit the centered term differs by at least $`\alpha R-2l`$, so $`|F(x)-F(y)|\ge\alpha R/16`$. Apply the lower probability bound. The estimate for the centered difference uses the padded endpoint as $`x`$, independently of the orientation.

### Obtaining the bits

Suppose nonnegative cut sets $`A_z`$ on a measure space satisfy, for all points in the cell,

```math
\mu(A_z)\le 4R,\qquad
\mu(A_y)-\mu(A_x)=h(y)-h(x),\qquad
\gamma d(x,y)\le\mu(A_x\triangle A_y)\le d(x,y).
```

Split their union into its finitely many membership atoms. Select each independently with probability $`1-\exp(-\mu(\text{atom})/R)`$, and set $`Y_z=1`$ if a selected atom lies in $`A_z`$. A reverse change requires a hit in $`A_x\setminus A_y`$, of mass at most $`(l-b)/2`$. Any change requires a hit in the symmetric difference. A hit in one difference with no hit in the opposite set has probability

```math
e^{-\mu(A_y)/R}(1-e^{-\mu(A_x\setminus A_y)/R})
\ge e^{-8}\mu(A_x\setminus A_y)/R .
```

Adding the other orientation gives the desired bounds. Complementing all bits handles the negative of the height. For constant height and an ordinary nonexpanding embedding with lower constant $`\gamma`$ on a cell of diameter at most $`R`$, orient its cuts away from one cell vertex. The resulting sets have mass at most $`R`$. Use the same experiment and flip all bits together by an independent fair coin. Reverse changes now have half the disagreement probability.

## 2. Choosing cells and dealing with the exceptional set

Let $`Z`$ be a nonempty set and $`r_x=d(x,Z)`$. For points off $`Z`$ choose a common uniform $`\lambda\in[0,1)`$ and group points by

```math
2^{j+\lambda}\le r_x\lt 2^{j+1+\lambda}.
```

Intersect each band with an independent padded partition of scale $`R=2^j/128`$. Thus $`128R\le r_x\lt512R`$. Each such $`x`$ has probability at least $`\pi/2`$ of having $`w_x\ge\alpha R`$ in its cell before omissions. Indeed the middle half of a logarithmic band occurs with probability one half and leaves more than this margin in the distance function. We may sample partitions in advance for each possible $`j`$.

For $`l=d(x,y)\le\alpha r_x/4096`$ this event gives the local estimate of Section 1, provided the cell has a suitable law. If a fixed finite list of heights is used and at least one works on each cell, average their constructions with equal weights. For each height use only the cells assigned to it. A constant fraction of the estimate survives.

For larger pairs set $`\tau=\alpha/4096`$. If $`l>\tau r_x`$ and $`r_x\ge l/10`$, use the same random bands, now with partition scale $`R'=\tau 2^j/2`$. On each resulting cell put a fresh uniform multiplier in $`[0,1]`$ times $`\min(R',d(z,V\setminus C))`$, and set the function to zero on $`Z`$. This nonnegative function $`u`$ is 1-Lipschitz, also across distinct cells since each value is at most the distance to the other point. The cell of $`x`$ misses $`y`$, and with probability at least $`\pi/2`$ the coefficient at $`x`$ has amplitude at least $`\alpha R'\ge\alpha\tau l/80`$. Integrating the uniform multiplier gives expected absolute difference at least a quarter of the amplitude on that event. Use the two sweeps $`h\pm u`$ from Section 1. If $`r_x\lt l/10`$ and $`r_y\ge l/5`$, use $`u=d(\cdot,Z)`$. The only case left has both endpoints within $`l/5`$ of $`Z`$.

## 3. Radial embeddings on surfaces

For a connected planar graph with prescribed root $`o`$, [the planar construction](audit.md) gives a cut metric between $`\gamma d`$ and $`d`$ with **all** distances to $`o`$ exact. To verify the last point, use $`o`$ in its Proposition 2.3. Every vertex is reached along a column from height zero. The two label systems each charge precisely the height difference on this interval, by nesting and the equal average of the two signed thresholds (Lemma 3.1 and the gluing of charts). For system A the refinement in Lemma 3.2 still charges one on a membership change and zero otherwise along that column. Take the average of A and B and of the schedules in Section 9, before the final expansion. Orient all cuts away from the root. The mass at each vertex is now its distance to the root.

The same radial assertion holds with a constant depending on $`g`$ on a surface of orientable genus at most $`g`$. In positive minimum genus take a cellular embedding and the [Lee–Sidiropoulos cut graph](audit.md) based at $`o`$. Its vertex set $`Z`$ is covered by at most $`4g`$ shortest paths starting at $`o`$. Cut open to a disk. Add a new root outside the disk joined to every boundary copy of $`z\in Z`$ by an edge of length $`h(z)=d(o,z)`$. These edges form a planar star. Contract zero edges. Every point outside $`Z`$ has its original height as distance to the new root. The lower bound follows by projecting the spokes to original shortest paths. For the upper bound use the last visit to $`Z`$ on a shortest path. Even when a cut edge is duplicated, every disk path projects to a walk of the same length. The planar metric therefore dominates original distances on points off $`Z`$, and agrees on each Section 2 cell since a shortest path between its points cannot reach $`Z`$.

On such a cell take $`m=\min_C h`$. In the planar graph contract the closed root ball of radius $`a=\max(0,m-2R)`$ to one point. Subdivide edges at the boundary of the ball in the geometric graph first. The ball is connected, distances to its image on the cell become $`h(z)-a\le 3R`$, and no cell distance decreases. If $`a>0`$, going through the contracted point would cost at least $`4R`$. For $`a=0`$ the graph is unchanged. Use the planar radial assertion there to get the sets in Section 1. This proves the local bound for $`h`$.

Use Section 2 for the other distances. If both points are near the cut graph, take a covering path $`P`$ within $`l/10`$ of $`x`$ as in the remaining case. If $`d(y,P)\ge l/5`$, use $`u=d(\cdot,P)`$. Otherwise nearest points on $`P`$ are at distance at least $`7l/10`$, exactly their height difference. Thus $`|h(x)-h(y)|\ge 4l/10`$. Average the finitely many metrics, including the tests for every covering path. Each lies between $`|\Delta h|`$ and $`d`$, giving radial equality and uniform lower comparison.

## 4. A single deleted vertex and a prescribed pair

Let $`a`$ be the exceptional vertex, $`Z=\{a\}`$, $`L=d(s,t)`$. If none is needed use Section 3 rooted at $`s`$. Define three 1-Lipschitz heights, each equal to zero at $`s`$ and $`L`$ at $`t`$,

```math
U(z)=d(s,z),\qquad V(z)=L-d(t,z),\qquad
W(z)=\max(V(z),\min(U(z),b_0)),
\qquad L-d(t,a)\le b_0\le d(s,a).
```

The interval is nonempty and $`V\le U`$. Every cell lies in one component of the graph without $`a`$ and has its original distances there. If $`U`$ agrees throughout the cell with the distance from $`s`$ in that component, use its radial embedding from Section 3 after the same ball contraction as above. Contraction preserves the genus bound. Similarly use $`V`$ and complement the bits if distance from $`t`$ agrees throughout.

If neither works, some point of the cell has a shortest path from $`s`$ through $`a`$, and some point has one from $`t`$ through $`a`$. This includes the cases of an endpoint equal to $`a`$ or in another component. Since $`r_z\ge128R`$ and the cell diameter is at most $`R`$, throughout the cell

```math
U(z)\ge d(s,a)+127R,\qquad V(z)\le L-d(t,a)-127R .
```

Hence $`W=b_0`$ there. Use the constant-height construction of Section 1 on this cell with the ordinary bounded-genus embedding. This accounts for all cells. Section 2 covers the larger pairs since two vertices within $`l/5`$ of the same point cannot be distance $`l`$ apart. Average all tests with fixed positive weights summing to one. Every test is nonexpanding and preserves the prescribed pair. This proves the claim.
