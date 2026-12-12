# Bounded tree components in a minimum set of circular-flow contractions

Let $`G`$ be a smallest bridgeless cubic graph without a nowhere-zero five-flow. Suppose that contracting a forest $`F`$ gives circular flow number at most $`r<5`$, and that restoring any one edge of $`F`$ gives circular flow number at least five. Every tree component of $`F`$ has diameter at most $`L(W)`$, where

```math
 W=1+\left\lfloor\frac{r}{5-r}\right\rfloor,
 \qquad L(W)=\sum_{i=1}^{W}\binom{i+4}{4}\,2^{(4^i+4(-1)^i)/20}.
```

In particular, if $`F`$ is connected then its entire vertex support has size at most $`1+3(2^{L(W)}-1)`$. For disconnected $`F`$ this bounds each component separately. Such forests exist inside every perfect matching of $`G`$. Contracting the entire matching gives an Eulerian graph, and one can restore edges until the contraction set is inclusion-minimal for circular flow number below five. The margin between five and the value on that last quotient can depend on the graph.

## How much one restored edge can carry

Let $`F`$ be any forest in a finite connected multigraph $`G`$. Write $`Q=G/F`$, retaining loops outside the forest. Fix $`q>2`$ and suppose $`Q`$ has a circular flow of value $`r<q`$, while $`Q_e=G/(F-\{e\})`$ has circular flow number at least $`q`$ for every $`e\in F`$. In any orientation of $`Q`$ with a real circulation strictly between one and $`q-1`$, consider the whole circulation polytope in the closed box $`[1,q-1]`$. Splitting the two ends of $`e`$ and balancing its current defines a real linear coordinate $`x_e`$ on this polytope. Indeed, removing $`e`$ separates its tree into two pieces, and their outward sums of surviving incidences are opposite. Orient $`e`$ once to specify the sign.

**In this entire polytope, $`x_e`$ belongs to a single translate of $`[-1,1]`$ by a multiple of $`q`$.** If a strictly interior circulation gave $`x_e`$ at distance greater than one from $`q\mathbb Z`$, restoring it and reducing the values modulo $`q`$ would give a strictly interior circular flow on $`Q_e`$. Explicitly, choose representatives $`a_j\in(1,q-1)`$ on all its oriented edges. Their divergences are integer multiples of $`q`$. The fractional vector $`a/q`$ witnesses feasibility for those integer divergences in the unit box. By network integrality there is a zero-one vector $`b`$ with the same divergences. Then $`a-qb`$ is an ordinary real circulation with every absolute current strictly between one and $`q-1`$. Finiteness gives a circular value below $`q`$ by global rescaling. This contradicts the hypothesis on $`Q_e`$. The strict points form a convex set, and the forbidden-distance test leaves disjoint closed intervals since $`q>2`$. Taking the closure gives the claimed interval throughout the polytope.

Let $`\lambda_e`$ be the maximum number of edge-disjoint paths between the two restored ends in $`Q_e-e`$. Scale a circular $`r`$-flow on $`Q`$ by $`q/r`$. Its distance from every box boundary is at least $`\eta=q/r-1`$. Each of the $`\lambda_e`$ paths closes at the contracted vertex of $`Q`$. Give them each a signed circulation of size $`\eta`$ in the same direction between the restored ends. Adding all of them or subtracting all of them respects the closed box because the paths are edge-disjoint. The two inverse split values differ by $`2\lambda_e\eta`$. Consequently

```math
       \lambda_e\le\frac{r}{q-r}.                                      \tag{FC1}
```

An undirected minimum cut in $`Q_e-e`$ between the restored ends, with $`e`$ added back, lifts to a bond in $`G`$ of width $`1+\lambda_e`$ meeting $`F`$ exactly in $`e`$. To see connectedness, take a minimum terminal cut with both shores connected in $`Q_e`$, where the edge $`e`$ adds one to every candidate. Undoing the contractions replaces each vertex by a connected tree. In particular if $`G`$ is three-edge-connected, then $`\lambda_e\ge2`$ and $`r\ge2q/3`$.

There is a stronger bound at any degree-two vertex of $`F`$ that has degree three in $`G`$ and whose third incidence is outside $`F`$. Direct its two forest currents outward there and subtract their fixed multiples of $`q`$, writing the results as $`z_1,z_2\in[-1,1]`$. At every strict point the distance of $`z_1+z_2`$ from $`q\mathbb Z`$ is greater than one because it equals, up to sign and reduction modulo $`q`$, the current of the third edge. Thus either $`z_1+z_2>1`$ throughout the strict set or $`z_1+z_2<-1`$ throughout. Both coordinates have the same fixed sign, so each has range of length at most one on the closed polytope. For either incident forest edge this gives

```math
        \lambda_e\le\frac{r}{2(q-r)}.                                 \tag{FC2}
```

For example, in a three-edge-connected cubic graph, any component containing such a junction forces $`r\ge4q/5`$. At $`q=5`$ a strict descent below four must therefore use forest components with no degree-two junction. The estimate does not require the surviving graph $`G-F`$ to be connected.

## Nested physical bonds bound every tree path

Choose a path $`v_0,\ldots,v_k`$ in one tree component $`T`$ of $`F`$. For its $`i`$th edge $`e_i`$, let $`P_i`$ be the vertex set of the component of $`T-e_i`$ containing $`v_0`$. These are strictly increasing proper subsets of $`V(T)`$. Contract all other tree components first, and keep $`T`$ on its original vertices. For each $`i`$, choose the smallest source shore $`S_i`$ of minimum width that contains $`P_i`$ and excludes $`V(T)\setminus P_i`$. The two prescribed terminal sets are connected. Hence each optimal shore has connected sides, its cut contains exactly $`e_i`$ from $`T`$, and its width is $`1+\lambda_{e_i}`$. This is the same minimization as for the two restored ends after contracting both parts of $`T-e_i`$.

For $`i<j`$, the intersection $`S_i\cap S_j`$ is eligible for the $`i`$th minimization and the union $`S_i\cup S_j`$ for the $`j`$th. Cut submodularity forces both to be optimal. Source minimality implies $`S_i\subseteq S_j`$, and the newly prescribed tree vertices make this inclusion strict. Lifting to the original vertices preserves strict inclusion and every cut width. Thus the $`k`$ original shore orders are distinct, and all their widths are bounded by $`W`$ from (FC1), with $`q=5`$. The [isoperimetric profile bound IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) counts the orders of all nonempty proper shores of the original smallest counterexample at width at most $`W`$. It gives $`k\le L(W)`$. A tree of maximum degree three and diameter at most $`k`$ is contained in a ball with at most $`1+3(2^k-1)`$ vertices. If $`T`$ itself is a path with at least two edges, (FC2) allows $`W`$ to be replaced by $`1+\lfloor r/(2(5-r))\rfloor`$.

At any fixed margin below five, this bounds the size of each connected part of an inclusion-minimal contraction. The number of components, the sizes of the complementary pieces, and the margin at an arbitrary strict descent remain uncontrolled.
