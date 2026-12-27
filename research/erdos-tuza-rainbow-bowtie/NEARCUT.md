# Balanced colorings close to a cut and rainbow bowties

OpenAI Codex and Cinna Davis, 27 December 2026

This is part of the [bowtie question](https://github.com/1337isnot1337/solved-conjectures/issues/1809) in [Erdős and Tuza's Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), one case of [Erdős 811](https://www.erdosproblems.com/811).

At each vertex of a complete graph there are exactly $`d`$ edges of each of six colors. Hence there are $`6d+1`$ vertices and $`d`$ is even. Count pairs of triangles meeting at one vertex with all six edge colors distinct. Use $`R_i`$ for three of the colors and $`B_a`$ for the other three, with $`i,a\in\{0,1,2\}`$. We often write just the index when the family is understood. A cut prescribes $`R`$ within the parts and $`B`$ between them. An error is an edge in the wrong family.

**Theorem.** Suppose there is a cut with $`o(d)`$ errors at every vertex, uniformly as $`d\to\infty`$. Then there are $`\Omega(d^3)`$ rainbow bowties. This order is sharp.

There are no prescribed individual colors in the hypothesis. The [balanced cut obstruction](https://github.com/6l5uar/erdos-811/blob/7415007037d3020d07bf7f028701b367c470cc33/paper/erdos811.tex#L652-L688) of 6l5uar has no rainbow bowties in the limit, since a cycle uses an even number of crossing edges. At finite order the two parts cannot both have $`3d`$ vertices. The proof tracks an error at every vertex of the smaller part and derives a rigid structure on that part and across the cut. The last step uses exact degrees a second time. Sharpness follows from the [matching construction](https://github.com/1337isnot1337/solved-conjectures/blob/ace22284880e081a7144d639c091ae85a6a9dfaf/research/erdos-tuza-rainbow-bowtie/TWELVE.md), with bounded errors per vertex.

## Marking one error at a time

Suppose instead there is a sequence with $`o(d^3)`$ bowties. Let $`U`$ be the smaller part and $`V`$ the larger. Both have size $`3d+o(d)`$. As $`|V|\ge3d+1`$, at every $`x\in U`$ select $`y_x\in V`$ with $`xy_x`$ of color $`R_{f(x)}`$. The choices need not be distinct.

We describe the limit precisely. Use mass $`1/d`$ per vertex, rescaling each part to mass 3. In the limit the colors on $`U^2,V^2`$ belong to $`R`$, those on $`U\times V`$ to $`B`$, and each of the three colors available on a rectangle has degree one in it. Besides the vertex mark $`f(x)`$ retain on the ordered pair $`(x,z)`$ for $`x\in U`$ a mark $`s_x(z)`$ recording the actual color of $`y_x z`$. Thus on $`U`$ each $`s_x`$ has one unit of each $`B`$ color, and on $`V`$ one unit of each $`R`$ color. The undefined case $`z=y_x`$ has negligible mass. All these assertions about rows hold almost everywhere.

Here and below a graphon means a measurable probability distribution of the edge data for each pair of points in two intervals of length 3. Record the actual edge color and both directed marks together, with a dummy mark when the first endpoint is outside $`U`$. Reverse the marks on reversing an edge. Distinct unordered pairs in a sample are drawn independently conditional on the sampled points. A possible edge has positive conditional probability. All statements about points and possible edges in the limit are up to null sets.

For clarity, the compactness used here is the finite-color version of [decorated graph limits](https://arxiv.org/abs/1010.5155). We include the details needed for the directed marks. Start with the partition by side and vertex mark. At level $`m`$ refine the preceding partition until every indicator of joint edge data differs from its cell averages by at most $`1/m`$ in cut norm, the supremum of absolute integrals on measurable rectangles. If a rectangle violates the bound, split by its two sets. By orthogonality and Cauchy–Schwarz the sum of squared $`L^2`$ norms of the cell averages increases by at least $`1/(36m^2)`$, and is bounded by 36. Thus the sizes at every fixed level are uniformly bounded. Pass to a subsequence on which the refinement trees, cell sizes and averages converge at each fixed level, padding with empty cells. Realize the nested cells by intervals in common order. The limiting averages are a bounded martingale and converge in $`L^2`$ to a graphon, preserving the reversal rule. Ordering the original vertices by increasingly many levels now gives convergence in cut norm by the triangle inequality. Here one can use whole vertices in the rectangle test, since a bilinear form on two cubes attains its extrema at corners.

Counts of any fixed marked sample converge. Telescope over its edges, fixing the variables other than the two endpoints of the changed edge. The remaining factors depending on those endpoints separate, so the cut norm bounds the difference by layer integration, up to a constant depending on sample size. Repeated vertices in the finite samples have negligible mass. The row-degree statements also follow directly by testing against arbitrary sets of first coordinates. If a limit forces a color on a measurable rectangle, the corresponding finite rectangle has $`o(d^2)`$ exceptions. In using a fixed finite measurable partition we can assign whole vertices to its cells with $`o(d)`$ total mass in vertex units misassigned, by approximation by finite unions of intervals.

For a fixed point $`x`$ we sometimes divide the other points according to the colors and marks on their edges to $`x`$. This uses an independent uniform coordinate at each other point to sample that edge. On this enlarged space, the data between two other points still use the original kernel. This convention allows references to neighborhoods as sets even for a fractional kernel. If such a division gives a finite partition on which certain edge colors are forced, its conclusions transfer back as well. Equivalently one can subdivide the original vertex intervals in the prescribed proportions and round independently. The expected number of exceptional edges is $`o(d^2)`$ and the cell sizes differ by $`o(d)`$ with high probability by the variance bound. Pulling back a kernel to an enlarged space preserves cut norm, by averaging the two test sets over the extra coordinates.

### Missing entries

At a point $`x`$ on either side let $`F_x(i,b)`$ mean that the triangle palette consisting of $`R_i`$ and the two $`B`$ colors other than $`B_b`$ has positive density through $`x`$. An entry is missing if that density is zero. A row is full if all three entries are present. We use the same notation for the virtual point $`y_x`$ using the marks $`s_x`$ as its incident colors and the actual color on the opposite edge.

For $`x\in U`$ write $`i=f(x)`$ and use $`j,k`$ for the two other indices. If the actual edge $`xz`$ and the mark $`s_x(z)`$ have colors $`R_j,B_b`$ in either order, then
```math
 F_x(k,b),\quad F_{y_x}(k,b),\quad F_z(k,b)
 \quad\text{are all missing}.
 \tag{1}
```
Indeed, in the finite coloring, completing such a triangle $`xy_xz`$ by its complementary triangle at any one of its vertices gives a bowtie. Triangles with complementary palettes cannot share an edge. A bowtie is counted only a bounded number of times since its two triangles are fixed and there are just six ways to order the vertices of either. These marked configurations have four free vertices including $`x`$ and $`z`$, with $`y_x`$ prescribed, so their limiting density is zero. Conditional independence on different pairs gives (1). Repeated use of the same $`y_x`$ for different $`x`$ does not affect this bound.


## A comparison of two rows

For $`x,u`$ on the same side compare their colors to a common point of the opposite side. Let $`P_{ab}`$ be the mass with colors $`B_a,B_b`$ respectively, so $`P`$ is doubly stochastic. If $`xu`$ can have color $`R_l`$ and $`F_x(l,h)`$ or $`F_u(l,h)`$ is missing, the two entries interchanging the colors other than $`h`$ are zero. In this case $`P`$ is a mixture of the identity and the two transpositions that do not fix $`h`$. Indeed its row and column sums force it to be symmetric, and the two allowed off-diagonal pairs have weights summing to at most one. Two distinct forbidden interchanges therefore force the third label, outside the two missing column indices, to agree on the two rows. In this case their neighborhoods of that label are the same measurable set of mass one. Agreement holds with probability one, and the two edge draws are conditionally independent.

Let $`\omega=\exp(2\pi\mathrm i/3)`$ and let $`\phi_x(v)`$ be the conditional mean of $`\omega^a`$ for the edge $`xv`$ of color $`B_a`$. Put
```math
 K(x,u)=\tfrac13\int\phi_x\overline{\phi_u},\qquad
 H(x,u)=\tfrac13\int\phi_x\phi_u
```
over the opposite side. The identity contributes $`(1,0)`$ to $`(K,H)`$, and the transposition fixing $`h`$ contributes $`(0,\omega^{2h})`$. Thus when one interchange is forbidden,
```math
 K(x,u)\ge0\ \text{is real},\qquad K(x,u)+2|H(x,u)|\ge1 .
 \tag{2}
```
The latter inequality follows from the angle of $`120`$ degrees between the two possible roots. Also $`\int\phi_u\,du=0`$ pointwise almost everywhere by balance, so the integral of $`K(x,u)`$ in $`u`$ is zero.

At almost every $`x`$ having a nonfull row, $`K(x,\cdot)`$ cannot be real nonnegative almost everywhere. Otherwise it vanishes almost everywhere for each such $`x`$. On a positive-measure set of such points this forces $`\phi_x=0`$ almost everywhere there. Indeed pairwise orthogonality for almost every pair in that set implies that the integral of $`\phi_x`$ over each measurable subset has norm zero. Taking a countable dense set of test vectors in $`L^2`$ proves the assertion. But then $`H`$ vanishes too, contradicting (2) on the neighbors in a nonfull row.

It follows that almost every point has a full row. Also **every column has at least two entries** there. To see this, fix a column $`h`$ of degree at most one and let $`l`$ be its only possible row. For a point $`v`$ opposite $`x`$ seeing $`x`$ in $`B_a`$, $`a\ne h`$, all its $`B_b`$ edges back to the side of $`x`$, with $`b`$ the third label, must go to $`R_l`$ neighbors of $`x`$. Since both masses are one, these sets coincide. This also holds with $`a,b`$ exchanged. Thus for almost every $`R_l`$ neighbor $`u`$ of $`x`$ the comparison is the transposition fixing $`h`$, giving $`K(x,u)=0`$. For other neighbors (2) applies. This contradicts the preceding paragraph.

## The selected edges

For $`x\in U`$ put $`i=f(x)`$ and consider only $`z\in U`$ for now. Let $`D_j`$ be the set of $`B`$ labels used with positive mass by $`s_x`$ on the $`R_j`$ neighbors of $`x`$, and define $`D_k`$ likewise. Both are nonempty and (1) makes them disjoint by the column bound. Thus the only full row at $`x`$ is $`i`$. Moreover if $`xz`$ has color $`R_j`$, then $`f(z)\ne k`$, again by (1). Between two different classes
```math
 S_i=\{x\in U:f(x)=i\},\qquad S_j=\{x\in U:f(x)=j\}
```
only $`R_i`$ and $`R_j`$ can occur.

For points in distinct classes $`K`$ is real nonnegative by (2), since at least one endpoint has a nonfull row in the color of their edge. Integrating over $`S_i\times U`$ gives zero. The term on $`S_i^2`$ is a squared norm divided by three, so it vanishes as do all the other terms. Thus
```math
 \int_{S_i}\phi_x\,dx=0.
 \tag{3}
```
In particular each positive class sends the three $`B`$ colors in equal proportions to almost every opposite point.

There are two possibilities at $`x`$.

* **Permutation.** Both sets are singletons. Then on $`U`$ the mark $`s_x`$ is a permutation of the three actual colors at $`x`$ into the $`B`$ labels, by balance. No $`R_i`$ edge $`xu`$ has a common $`R_j`$ neighbor or a common $`R_k`$ neighbor. Indeed, an $`R_j`$ edge from an $`R_i`$ neighbor of $`x`$ to an $`R_j`$ neighbor would give at $`y_x`$ the palette forbidden by $`D_k`$ in (1), and likewise for $`R_k`$.
* **Split.** Interchanging $`j,k`$ if necessary, $`D_j=\{b\}`$ and $`D_k=\{a,c\}`$ with $`a,b,c`$ distinct. Put $`A=N_{R_j}(x)`$ in $`U`$ and $`A'=N_{B_b}(x)`$ in $`V`$. Then $`A`$ and $`A'`$ are $`R_j`$ cliques of mass one, with $`A\times A'`$ all $`B_b`$. Indeed the missing entries in row $`j`$ at $`x`$ force agreement on $`B_b`$ with its $`R_j`$ neighbors by the comparison argument. On $`U`$, the mark $`s_x`$ takes $`B_b`$ precisely on $`A`$. The same two missing entries at $`y_x`$ exclude $`R_j`$ from $`A`$ to its complement in $`U`$. The missing entries at $`x`$ similarly exclude $`R_j`$ from $`A'`$ to its complement in $`V`$. Balance gives the cliques. Every point of $`A`$ then misses columns $`a,c`$ in row $`j`$, since the only $`R_j`$ neighbors are in $`A`$ and $`R_j`$ never leaves $`A'`$ in $`V`$. It also misses column $`b`$ in row $`k`$ by (1). Hence $`A\subseteq S_i`$.

We claim that $`f`$ is constant almost everywhere. In the split case, all $`B_b`$ edges at points of $`A'`$ are exhausted by $`A`$, so (3) excludes any other positive class. Otherwise almost all points are in the permutation case. Almost every $`x\in S_i`$ has a positive mass of $`R_i`$ neighbors in $`S_i`$, since otherwise $`K(x,\cdot)`$ is real nonnegative almost everywhere, contrary to (2) and the argument following it. Take such an edge $`xu`$ and a point $`z\in S_j`$, $`j\ne i`$. If $`xz,uz`$ both have color $`R_j`$, this violates the common-neighbor restriction at $`x`$. If just one has that color, it violates the restriction at $`z`$. So both have color $`R_i`$. This forces almost every edge between the two classes to have color $`R_i`$, and by symmetry $`R_j`$, which is impossible.

Henceforth $`i`$ is fixed. We write $`i,j,k`$ on internal edges for $`R_i,R_j,R_k`$.


## Three cliques on the smaller side

We prove that after possibly exchanging $`j,k`$, the side $`U`$ consists of three $`j`$ cliques of mass one. Such cliques of the same color are identical or disjoint up to null sets, since they exhaust that color at their points.

A useful observation is that triangles in color $`i`$ with at least two permutation points have density zero. On each edge of such a triangle the common-neighbor restrictions would apply. The three $`j`$ neighborhoods would be pairwise disjoint and hence partition $`U`$, and likewise for $`k`$. Thus almost every further point sees exactly one endpoint by $`i`$, so each of the three edges has zero mass of common $`i`$ neighbors. Such edges account for zero triangle density by integration.

### When almost all points are permutation points

Fix a typical root $`x`$ of $`U`$ and partition its neighbors into $`I,J,K`$ by their colors $`i,j,k`$ to $`x`$. Each has mass one, and each has no internal $`i`$ edges by the triangle observation and the common-neighbor restrictions. Also $`I`$ to $`J`$ uses only $`i,k`$, and $`I`$ to $`K`$ only $`i,j`$. Each of the three pairs of parts has $`i`$ mass $`1/2`$ in one direction by the degree equations.

For $`z\in J`$ its $`i`$ neighbors in $`I`$ make a cut in $`I`$ with no $`k`$ edges across it. Indeed such an edge would give a common $`k`$ neighbor on an $`i`$ edge from $`z`$. Similarly for $`w\in K`$ the corresponding cut has no $`j`$ edges across it. Two nontrivial cuts of these opposite kinds are impossible, since two cuts into positive parts have positive mass of pairs separated by both, and $`I`$ uses only $`j,k`$ internally. For fractional rows, sample their two cuts on independent extra coordinates. Thus after a possible exchange almost every $`z\in J`$ sees all of $`I`$ in one color.

Split $`J`$ into $`H,H'`$ according as this color is $`i,k`$. Both have mass $`1/2`$. Every point of $`H'`$ must see all of $`K`$ in $`i`$, hence all of $`J`$ in $`j`$. Edges from $`H`$ to $`K`$ cannot be $`i`$ by saturation at $`H`$ or $`j`$ by the common-neighbor restriction on $`i`$ edges from $`H'`$ to $`K`$. Thus they are $`k`$ and $`J`$ is a $`j`$ clique.

Every point of $`K`$ has $`i`$ and $`j`$ degrees $`1/2`$ each to $`I`$, and conversely. Each point of $`I`$ has $`j`$ degree $`1/2`$ in $`I`$. Therefore a cut of $`I`$ given by a point of $`K`$ as above splits $`I`$ into two $`j`$ cliques of mass $`1/2`$, and every such cut is the same up to reversal. This divides $`K`$ into two halves according to which clique is seen in $`j`$. Between these halves $`j`$ is impossible by the common-neighbor restriction on $`i`$ edges from $`I`$ to $`K`$. Hence each half is internally $`j`$ by degree, and together with the clique it sees in $`j`$ forms a $`j`$ clique of mass one. This gives the assertion.

### When split points have positive mass

There is a $`j`$ clique $`A`$ of mass one from a split point, exchanging $`j,k`$ if necessary. If a second such clique exists the remaining set of mass one is also a $`j`$ clique by degree and we are done. Suppose $`A`$ is unique.

There cannot be a $`k`$ clique of mass one. It would be disjoint from $`A`$, so between the two cliques the color would be $`i`$. The remaining set of mass one would see $`A`$ in $`k`$, the other clique in $`j`$, and itself in $`i`$. Its points could not be split points since neither their $`j`$ nor their $`k`$ neighborhoods form cliques of the respective colors. This contradicts the common-neighbor restriction there. Thus almost all points of $`D=U\setminus A`$ are permutation points, since the $`j`$ neighbors of a split point must now be $`A`$, whose $`j`$ degrees are saturated inside.

Take a typical split point $`x\in A`$ and use the notation $`A',a,b,c`$ of the split case. Divide $`D`$ into $`I,K`$ by colors $`i,k`$ at $`x`$. Both sets have mass one. There are no $`i`$ edges within $`I`$ by the triangle observation, or within $`K`$ by the common-neighbor restriction. No $`k`$ edges run from $`I`$ to $`K`$, by that restriction on the $`i`$ edges from $`x`$ to $`I`$.

For $`z\in D`$ let $`\beta_z`$ be its $`k`$ degree into $`A`$, also its $`i`$ degree into $`D`$. If $`zu`$ has color $`i`$ with $`z\in I`$, $`u\in K`$, then $`\beta_z+\beta_u=1`$. Indeed in $`A`$ they have no common $`k`$ neighbors or common $`i`$ neighbors and there are only these two colors. Their $`j`$ neighborhoods are disjoint and partition $`D`$. The $`j`$ degrees of $`z,u`$ into $`I`$ are $`\beta_z,1-\beta_u`$, respectively, by the preceding forbidden edges. Thus $`\beta_z=\beta_u=1/2`$. It follows that $`\beta_z`$ is either zero or $`1/2`$ almost everywhere in $`D`$, and its average is $`1/2`$ by the $`k`$ degrees in $`A`$. So the latter value holds almost everywhere.

Write $`K_a,K_c`$ for the two positive parts of $`K`$ by $`s_x`$. Between them $`k`$ is impossible by the missing entry $`F_{y_x}(k,b)`$, so the color is $`j`$. Their points respectively miss $`F_z(j,a)`$ and $`F_z(j,c)`$ by (1). Consequently the two forbidden interchanges on every such pair force identical $`B_b`$ neighborhoods throughout $`K`$, say $`K'\subset V`$ of mass one. Balance now forces $`B_b`$ on $`I\times I'`$ with $`I'=V\setminus(A'\cup K')`$.

Each $`z\in K_a`$ has mass $`1/2`$ of $`j`$ neighbors in $`I`$. On such a pair the forbidden interchange fixing $`a`$ leaves just the identity and the transpositions fixing $`b,c`$ in the comparison. The first two are impossible by the disjoint $`B_b`$ neighborhoods. Thus we have the transposition fixing $`c`$, so $`z`$ sees $`I'`$ entirely in $`B_a`$ and $`A'`$ in $`B_c`$. The $`k`$ edge $`xz`$ and the absence of $`F_x(k,b)`$ force $`x`$ to see $`I'`$ in $`B_a`$ as well, since its $`B_b`$ is exhausted on $`A'`$. The same argument from $`K_c`$ forces $`B_c`$ there, a contradiction. This finishes the proof of the three cliques.


## Recovering the crossing colors

Write $`A,C,E`$ for the three $`j`$ cliques and use these names also in cyclic order. Between different groups the colors are $`i,k`$, with mass $`1/2`$ of each on each pair by regularity. A $`k`$ clique of mass one cannot exist, since it would meet some $`j`$ clique in positive mass. Thus at a split point the singleton is always $`D_j`$.

### A common missing column

Almost every $`x\in A`$ has exactly one missing column in row $`k`$. It has at least one by (1). If there were two on a positive set of such $`x`$, fix the two by further restriction. The comparison forces agreement on the remaining $`B`$ label between $`x`$ and all its $`k`$ neighbors. These neighbors lie outside $`A`$ and have total mass one. Thus on a set of opposite points of mass one they exhaust all the degree of that label, leaving no room for any positive mass from $`A`$. Formally the set in $`V`$ receiving a positive mass of this label from $`A`$ is fixed, and almost every $`x\in A`$ sends the label only to this set. This is a contradiction.

Since the mark $`s_x`$ takes its $`D_j`$ label throughout $`A`$, (1) propagates the missing entry to almost every point of $`A`$. Denote the common missing column in row $`k`$ by $`b_A`$. For the same reason, on $`V`$ the $`R_j`$ neighbors of $`y_x`$ are precisely the $`B_{b_A}`$ neighbors of $`x`$ by (1) and balance. All these neighbors also miss column $`b_A`$ in row $`k`$.

For each such $`x`$, the mark $`s_x`$ partitions $`C\cup E`$ into two equal sets by the other two $`B`$ labels. By the absence of $`F_{y_x}(k,b_A)`$ there is no $`k`$ across that partition. If the first label occupies mass $`r`$ of $`C`$ it occupies $`1-r`$ of $`E`$. Consequently the mass $`1/2`$ of color $`k`$ on $`C\times E`$ is at most $`2r(1-r)\le1/2`$. Equality forces $`r=1/2`$, and the $`k`$ edges are precisely two matched pairs of complete half-blocks. This partition of $`C,E`$ is unique up to swapping the two labels, since the $`k`$ neighborhoods distinguish the halves. The same holds for each of the three pairs, without assuming the cuts they induce in a given group coincide.

We show that $`b_A,b_C,b_E`$ are equal. If exactly two values occur, take $`A`$ to have the one differing from the other two. For each $`k`$ edge out of $`A`$ two distinct interchanges are forbidden, forcing agreement on the remaining label. This is impossible by the same degree argument as above.

If all three differ, no permutation point is possible. Indeed at such an $`x\in A`$ the single label of $`D_k`$ differs from $`b_A`$ and its missing entry in row $`j`$ propagates to $`k`$ neighbors in both $`C,E`$. By the column bound it therefore differs from $`b_C,b_E`$ as well. Hence every group has the paired $`j`$ clique on the other side from the split case. These opposite cliques are disjoint. For instance, if $`A'=C'`$, points there miss column $`b_A`$ in row $`k`$ by the propagation on $`V`$ above and also in row $`j`$ by the split case for $`C`$, contradicting the column bound. But disjoint cliques give a Latin square across the cut. The diagonal blocks have the three different labels and the other blocks must avoid both their row and column labels. Then both $`i,k`$ are full on $`U`$, since the colors on any two different rows give all three unordered pairs, and each of $`i,k`$ goes to other groups. This contradiction proves the assertion. Write $`b`$ for the common value and $`a,c`$ for the remaining labels.

### Three complete blocks

We claim that $`B_b`$ runs exactly between corresponding groups $`A,A'`$, $`C,C'`$, $`E,E'`$ of mass one. Suppose some group $`A`$ does not have a common $`B_b`$ neighborhood. Then almost every point in it misses just one column in row $`j`$. Indeed missing both $`a,c`$ on a positive set forces agreement on $`B_b`$ with all $`j`$ neighbors. Column $`b`$ is present by the column bound. Also the single missing column must be the same almost everywhere in $`A`$, since between different missing choices the comparison on the $`j`$ edge again forces agreement on $`B_b`$. Call this column $`a`$.

All these points are permutation points and (1) propagates their missing entry in row $`j`$ to all their $`k`$ neighbors. Hence almost every point of $`U`$ misses $`F_x(j,a)`$. Fix a typical $`v\in V`$. No group can send both $`B_b,B_c`$ to $`v`$ in positive proportions, by its $`j`$ edges. Thus $`B_c`$ reaches at most two groups from $`v`$. It cannot fill one group, since every point of the other two has $`k`$ neighbors in that group and so could not receive $`B_a`$ from $`v`$, by the missing column $`b`$ in row $`k`$. Therefore $`B_c`$ meets exactly two groups and $`B_b`$ fills the remaining one. This gives the claimed blocks by balance, contrary to the supposition.

Every point of $`A'`$ now misses $`F_v(k,b)`$ by the propagation on $`V`$. Consequently its labels on $`C,E`$ follow their matched half-blocks just as $`s_x`$ does for $`x\in A`$, up to a choice of which half receives $`B_a`$. In particular each such point sees half of each other group in each of $`B_a,B_c`$.

### Two alternatives for the signs

The two choices on $`A'`$ have proportions $`p_A`$ and $`1-p_A`$, defining $`p_C,p_E`$ similarly. The numbers $`|2p_A-1|,|2p_C-1|,|2p_E-1|`$ coincide. Indeed each $`x\in A`$ has $`B_a`$ degree one, split between $`C',E'`$ in amounts $`p_C`$ or $`1-p_C`$ and $`p_E`$ or $`1-p_E`$, and similarly in the other groups.

If the common number is less than one then each $`x\in A`$ sees both $`B_a,B_c`$ in each of $`C',E'`$ with uniformly positive proportions. Otherwise each $`x\in A`$ sees one group entirely in $`B_a`$ and the other entirely in $`B_c`$. In this latter case **every point is a split point**. To see this, suppose $`x`$ sees $`C'`$ in $`B_a`$ and $`E'`$ in $`B_c`$. Its $`k`$ neighbors in $`C`$ must see $`E'`$ in $`B_c`$ by the missing column $`b`$ in row $`k`$, so they see $`A'`$ in $`B_a`$. Similarly its $`k`$ neighbors in $`E`$ see $`A'`$ in $`B_c`$. Thus these two sets of neighbors lie in opposite halves of the matching on $`C,E`$. The mark $`s_x`$ uses opposite labels on them, giving the split assertion. In particular each of the two labels occurs on mass $`1/2`$ of the $`k`$ neighbors.


## Returning to the finite coloring

We now use the uniform error bound and exact degrees again. Keep the notation for the three groups and their opposite groups, each of size $`d+o(d)`$. The structure described above on $`U`$ and across the cut is constant on a finite partition, taking all the indicated halves and their intersections. It therefore holds with $`o(d^2)`$ exceptional edges, and with $`o(d)`$ exceptions per vertex outside $`o(d)`$ vertices. In particular almost all points of $`V`$ in each group see half of each other group of $`U`$ in each of $`B_a,B_c`$, up to $`o(d)`$ errors.

Call vertices in $`U`$ typical after discarding $`o(d)`$ vertices so that these individual estimates hold uniformly and each retained vertex is the center of $`o(d^2)`$ bowties. The latter follows from the total count. In the second alternative above require also that the chosen edge $`xy_x`$ at every typical $`x`$ has, for each $`t\in\{a,c\}`$, at least $`d/3`$ witnesses $`z\in U`$ with $`xz`$ of color $`k`$ and $`y_xz`$ of color $`B_t`$. This holds by the last paragraph of the limit argument and cut convergence of the marked degree functions. Indeed integration over the second coordinate gives convergence in $`L^1`$ by testing against sets of first coordinates.

Almost every point of $`U`$ has full row $`i`$ and both entries $`a,c`$ in row $`k`$. Thus for any fixed $`\epsilon>0`$ there is $`\delta>0`$ such that for large $`d`$, outside at most $`\epsilon d`$ vertices of $`U`$, each of the five palettes occurs at least $`\delta d^2`$ times. To justify this transfer, any product of normalized rooted triangle counts, averaged over their common root, converges by sampling disjoint further pairs of points. Polynomial approximation on a bounded box gives convergence for continuous test functions as well. The limiting minimum of the five counts after normalization is positive almost everywhere, giving the assertion.

In particular, on any one fixed edge, only $`o(d)`$ triangles with third vertex in $`U`$ can have a palette complementary to one of these five. Otherwise a positive fraction of these triangles would each have $`\Omega(d^2)`$ completions at that third vertex, contrary to the total count.

Every crossing edge of family $`R`$ must have color $`i`$. Indeed for such an edge $`xy`$ of color $`j`$ or $`k`$, with $`x\in U`$, use the other of $`j,k`$ on $`xz`$ for $`z\in U`$. There are $`d-o(d)`$ such choices with $`yz`$ of family $`B`$, contradicting the last observation for row $`i`$.

Now take **any** $`x\in U`$ with its chosen $`y=y_x`$. All but $`o(d)`$ of the $`j`$ neighbors of $`x`$ see $`y`$ in $`B_b`$ by the two entries in row $`k`$. Thus all but $`o(d)`$ of its $`k`$ neighbors see $`y`$ in $`B_a`$ or $`B_c`$ by balance. Let $`t`$ be the more frequent of these two labels there, and $`s`$ the other. The triangles on $`xy`$ just found give the following bounds for the actual numbers $`T_x(l,h)`$ of triangles on the palettes of $`F_x(l,h)`$.
```math
 T_x(k,b)=o(d^2),\qquad T_x(j,t)=o(d^2).
 \tag{4}
```
Indeed each of these palettes has at least $`d/3`$ triangles on its complement through $`x`$. For typical $`x`$ both bounds improve to $`o(d)`$ by its bound on centered bowties. In the second alternative this stronger bound for row $`j`$ holds for **both** $`t=a,c`$ at every typical $`x`$. All assertions are uniform, since a sequence of violations would contradict the same estimates.

We assign every $`x\in U`$ one group index, in such a way that its $`B_b`$ neighbors agree up to $`o(d)`$ vertices with the corresponding opposite group. Typical vertices then keep their original indices.

* In the second alternative take any typical $`j`$ neighbor $`z`$ of $`x`$, say in $`A`$. There is one since $`j`$ never crosses. Almost all of $`A'`$ sees $`z`$ in $`B_b`$. If a positive proportion saw $`x`$ in $`B_a`$ or $`B_c`$, then $`T_z(j,c)`$ or $`T_z(j,a)`$ would be of order at least $`d`$, impossible. Thus $`x`$ sends $`B_b`$ to almost all of $`A'`$.
* In the first alternative use (4) at $`x`$. If the $`j`$ neighbors of $`x`$ meet $`A`$ in positive proportion, then $`B_s`$ from $`x`$ reaches only $`o(d)`$ points of $`A'`$, by the block $`A\times A'`$ and the bound on $`T_x(j,t)`$. Here one may pass to a subsequence on which all proportions for $`x`$ converge. If two groups are met in positive proportion, $`B_s`$ must fill the remaining opposite group, say $`E'`$, up to $`o(d)`$ exceptions. Then almost all $`k`$ neighbors of $`x`$ must be in $`E`$, since typical vertices of $`A,C`$ see a uniformly positive fraction of $`E'`$ in $`B_t`$, contradicting the bound on $`T_x(k,b)`$ if used in positive proportion. But now the $`k`$ neighbors fill $`E`$, so $`x`$ cannot send $`B_t`$ in positive proportion to either $`A'`$ or $`C'`$. Indeed almost every vertex there sees half of $`E`$ in $`B_s`$. This is impossible by the degree of $`B_t`$. Hence the $`j`$ neighbors of $`x`$ fill just one group, say $`A`$. Since almost every point of $`C',E'`$ sees half of $`A`$ in $`B_s`$, the bound on $`T_x(j,t)`$ forces $`B_b`$ at $`x`$ to fill $`A'`$ as required.

Finally one assigned group in $`U`$ has size at most $`d`$, since $`|U|\le3d`$. Choose a typical $`x`$ there, which is possible since each group has $`d+o(d)`$ typical vertices. Some $`j`$ neighbor $`w`$ of $`x`$ lies in another assigned group, say $`C`$, by the exact degree and the absence of crossing edges in color $`j`$. Then $`w`$ sees almost all of $`C'`$ in $`B_b`$. In the first alternative $`x`$ sees a positive fraction of $`C'`$ in each of $`B_a,B_c`$, contradicting $`T_x(j,t)=o(d)`$. In the second it sees almost all of $`C'`$ in one of these two colors, contradicting one of the two bounds in that row. This proves the lower bound.


## Scope and review

This is a partial result. It leaves open the cases of exceptional vertices with a linear number of errors and colorings far from every cut. The argument uses no numerical search.

Three independent internal AI readers checked the entire lower bound at SHA-256 `a10f3e0c60b66d0862b997a726d59cc0d363777a7ed9de89490c448486d1d955` on 27 December 2026. They checked the marked limits and virtual centers, the complex inner products, the two routes to three cliques, the common column, the matched halves and both finite cases. None found a gap. The linked construction for sharpness was reviewed separately. The byline order, math formatting and this review note were updated after review. No external refereeing or Lean verification is claimed.
