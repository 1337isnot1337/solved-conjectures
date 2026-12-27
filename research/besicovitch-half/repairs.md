# Using the realized diameter and two further points

The [published proof](https://github.com/1337isnot1337/solved-conjectures/blob/718ee3f30f088f2b516750fc74ff1367caced4ae/results/besicovitch-half/PROOF.md) gives 0.685 as a sufficient density for countable rectifiability. We describe two additional tests. Neither changes the problem or adds a hypothesis on the planar sets.

Suppose the infimum of sufficient thresholds is at least $`c/2`$, where $`c=1.365`$. By the first part of [the transfer argument](https://github.com/1337isnot1337/solved-conjectures/blob/b966f62c4f1c585e20e3154ce2a2b317d333e4ee/research/besicovitch-half/transfer.md), take a Radon measure $`\mu`$ whose support $`X`$ is split into two closed sets, red and blue, with closest points $`0,e=(1,0)`$ at distance one. For each $`x\in X`$, each positive $`r`$ and each bounded Borel set $`A`$,

```math
 \mu(B(x,r))\ge cr,\qquad \mu(A)\le\operatorname{diam} A .
```

Use open balls, counting their intersections with $`X`$. In a ball of radius at most one, this counts only points of the centre's own colour. Choose the two red children realizing the diameter $`L`$ of the red set in the closed unit disk at zero. Do this also in blue with diameter $`M`$. Both diameters are at least $`c`$. Every red point in the unit disk at zero is within $`L`$ of each red child, and likewise in blue.

We keep the notation, parametrizations and tests of the published proof, with one adjustment. Put $`h=c-1`$. We still have $`c^2>2(2-c)`$ and $`3c>4`$. The condition $`2hc>1`$ was used in the four-child test to bound each child-to-child distance across colours by $`3\lt2+h(L+M)`$. At the present value the checker instead tests each distance directly against $`2+h(L+M)`$ before using this test.

## A separate estimate for each opposite ball

Use one red edge $`p,f`$ of length $`l`$ against the canonical blue triangle $`y_j`$, with opposite sides $`b_j`$, semiperimeter $`R`$ and radii $`v_j=R-b_j`$. Put $`T=c(l+R)`$. Take radii $`s,x`$ adding to $`l`$ at $`p,f`$, with $`s>0`$ and $`x\ge0`$, obeying the caps of the earlier proof. Assume

```math
 2\max(l,M)\lt T,\qquad |f-y_i|+x+v_i\lt T\quad\text{for every }i .
```

Take the **actual** diameter $`D_0`$ of the union of the five counted pieces. The mass bounds give $`D_0\ge T`$. Take a realizing segment in the closure. Its ends must belong to the closures of the piece from $`p`$ and one of the blue pieces, say the one at $`y_j`$. Call the first endpoint $`z`$. We have

```math
 |z-p|\le s,\quad |z-y_j|\ge T-v_j=l+h(l+R)+b_j .
```

The index $`j`$ is unknown. We test all three possibilities. For each, take a lower bound $`D`$ on $`T-v_j`$ and an upper bound $`U`$ on $`|p-y_j|`$. Set $`a=D-U`$. Then $`|z-p|\ge a`$, so $`a>s`$ excludes this index. Otherwise put $`\delta=s-a`$. We have

```math
 D_0\le s+U+v_j\le T+\delta .
```

Choose $`g>0`$ such that

```math
 \begin{aligned}
 hg&>\delta,\qquad g\le\min(1,a),\qquad l-a+g\le V_f,
 \\ 2l+2g+\delta&\lt T+cg,\qquad 2M+g\le T\ \text{if }s>1 .
 \end{aligned}
```

Here $`V_f`$ is the earlier cap against the fixed blue radii. Suppose also $`|z-f|\ge l-a+2g`$. We test this by the weighted-mean estimate in the earlier section on forcing a particular pair, now using $`|z-y_j|\ge D`$.

Give $`p,f,z`$ the respective radii $`a-g,l-a+g,g`$. These balls are disjoint. They can be counted together with the blue pieces. Indeed the first two obey their caps. When $`s\le1`$, $`z`$ is red. For $`s>1`$, even if $`z`$ is blue, each $`|z-y_i|`$ is at least $`T-v_j-|y_i-y_j|\ge v_i+g`$ as in the earlier proof.

The new $`p`$ piece is contained in the old one and $`z`$ lies in its old closure. All distances from these two new pieces to any blue piece are bounded by $`D_0+g`$. This is why one estimate for the particular far endpoint suffices even when the other blue indices would give worse bounds. The $`f`$ piece has grown in radius by $`g+\delta`$, so its cross terms are below $`T+g+\delta`$. The terms within each group are at most $`\max(2M,2l+2g+\delta)`$, using $`|z-f|\le s+l`$. The union now has diameter strictly below $`T+cg`$ but mass at least $`T+cg`$. Thus this index is excluded. The checker uses this contradiction only if every possible index is excluded.

## A new pair in a disk

Set $`r=3/4`$. Take a pair of points of the support in the closed disk of radius $`r`$ about red child 2, with separation at least $`cr`$. Such a pair exists by compactness and the two mass bounds on the open ball. Both are red. Again colours may be interchanged.

The extra test subdivides two copies of the square $`[-r,r]^2`$ of offsets from that child. Each cell gives distance bounds to the six original points by Euclidean interval arithmetic, intersected with triangle bounds from red child 2 and the inter-colour gap. A cell beyond radius $`r`$ is discarded. If the entire permitted range of distance to the red root is below one, the bound $`L`$ on distances to either red child also applies. Intersect the mutual distance range with $`[cr,2r]`$. An empty intersection in any test excludes the cell or pair of cells. When the two cells are identical, subdivide both and omit one of the two orders of distinct children by symmetry. Otherwise subdivide one of maximal width.

We also exclude a cell, or a pair of cells, if some of these centres admit a disjoint packing of their supported pieces that contradicts the mass bounds. Here all radii are at most one. Thus we need to check disjointness only within each colour. Use any lower and upper bounds $`d^-_{ij},d^+_{ij}`$ on the distances, with zero on the diagonal. For the positive radii retained, the checker requires

```math
 \begin{aligned}
 &r_i\le1,\qquad r_i+r_j\le d^-_{ij}\quad(i\ne j\text{ of the same colour}),
 \\ &d^+_{ij}+r_i+r_j\le T\quad\text{for all }i,j,\qquad c\sum_i r_i>T .
 \end{aligned}
```

This suffices by the diameter bound. The code uses integer lengths in units of $`1/N`$, except for proposed radii in units of $`1/(2N)`$. An assignment algorithm suggests the radii and possible new trial values of $`T`$. None of its optimality properties is needed, since each successful packing is checked directly, including diagonal terms. A cutoff during subdivision of the new pair simply leaves the original box undecided and allows the outer subdivision to continue.
