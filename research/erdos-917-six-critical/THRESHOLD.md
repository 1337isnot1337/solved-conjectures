# The quarter bound at the three-part threshold

## Statement

Let $`G`$ run through a sequence of six-chromatic graphs for which deleting any edge lowers the chromatic number. Suppose there are three disjoint sets of size $`t\to\infty`$ with a total of $`o(t^2)`$ missing edges between distinct sets. Write $`S`$ for the remaining vertices.

1. We have $`|S|\ge t-o(t)`$.
2. If $`|S|=t+o(t)`$, then the **whole graph**, including the edges inside the three sets, has at most
   $`4t^2+o(t^2)=(1/4+o(1))|V(G)|^2`$ edges.

The second conclusion is a conditional case of [Erdős 917(ii)](https://www.erdosproblems.com/917). Neither the existence of the three sets nor the bound on the remaining order is known for a hypothetical counterexample.

## Two parts with many witnesses

Let $`M`$ be the total number of missing cross edges. Move to $`S`$ each ordinary vertex incident with more than $`\sqrt M`$ of them. This moves at most $`2\sqrt M=o(t)`$ vertices, with no moves if $`M=0`$. We continue to write $`S`$ for the enlarged set. Each of the three ordinary parts now has size $`t+o(t)`$. Set $`D=\lfloor\sqrt M\rfloor+1`$.

For every edge $`e`$ fix a five-coloring of $`G-e`$. The endpoints have the same color. In each such coloring a color used more than $`D`$ times in one ordinary part is *heavy* there and absent from the other two. Every ordinary part has a heavy color, even if $`e`$ is internal or meets $`S`$. If a part has just one heavy color, at most $`2D`$ of its vertices lack that color. For a **cross** deletion, the endpoint color cannot be heavy, so in that case there are three or four heavy colors in total.

Say an ordinary part has a small cover if its internal edges in $`G`$ have a vertex cover of size at most $`2D+1`$. A part with just one heavy color in any of the fixed colorings has such a cover. Take the vertices of the part lacking that color and, if necessary, an endpoint of the deleted edge. Hence at most one part fails to have a small cover, by looking at any cross deletion.

For each part $`I`$ with a small cover, fix such a cover $`K_I`$, let $`U_I=I\setminus K_I`$, and form the matrix with columns $`U_I`$ and rows

```math
{\bf 1}_{N(w)\cap U_I},\qquad
w\in K_I\cup S,\qquad |N(w)\cap U_I|\le 2D .
```

Write $`r_I`$ for its binary rank. In a cross deletion at $`x\in U_I`$ where $`I`$ has one heavy color, $`x`$ needs a neighbor $`w`$ of that color. Otherwise recoloring $`x`$ restores the edge. This neighbor lies in $`K_I\cup S`$, and all its neighbors in $`U_I`$ are light. Its row therefore occurs in the matrix.

**Claim.** Two parts, which we name $`A,B`$, have small covers and ranks $`t-o(t)`$.

If some part $`C`$ lacks a small cover, take either other part $`I`$ and fix $`y\in C`$. For every $`x\in U_I\cap N(y)`$, deletion of $`xy`$ leaves two heavy colors in $`C`$, one in each other part and just one light color. The row just found restricts to the unit vector of $`x`$ on $`U_I\cap N(y)`$. Indeed, its support has the light color of $`y`$. This gives $`r_I\ge t-o(t)`$ for both other parts.

If all three have small covers, take any pair $`I,J`$. In the bipartite graph on $`U_I,U_J`$, every edge is certified by the two row families in the [counting lemma](PROOF.md#counting-lemma). With four heavy colors use the single light color on the side with just one heavy color, as above. With three, the two rows give a rectangle using at most two light colors, so the deleted edge is a bridge. The count gives

```math
(|U_I|-r_I)(|U_J|-r_J)\le M=o(t^2).
```

Thus the second largest of the three rank deficits is at most $`\sqrt M`$. This proves the claim.

The two ranks are at most $`|S|+o(t)`$, proving assertion 1. Now assume $`|S|=t+o(t)`$. Removing the cover rows costs only $`o(t)`$ in rank. A nonsingular square minor has a nonzero permutation term. So into each of $`A,B`$ we have a matching from all but $`o(t)`$ vertices of $`S`$, using only the displayed short rows. In particular $`e(S,A)+e(S,B)=o(t^2)`$, since each matched vertex has at most $`2D`$ neighbors outside the corresponding cover in that part.

The internal edges of $`A,B`$ number $`o(t^2)`$. The three cross pairs contribute at most $`3t^2+o(t^2)`$. Calling the third part $`C`$, it remains to prove

```math
e(H)\le t^2+o(t^2),\qquad H=G[C\cup S].
```

## How the matchings restrict triangles

Fix one vertex $`a\in A`$. For $`c\in C\cap N(a)`$ consider the coloring after deleting $`ac`$. Put $`c`$ in $`P`$ if $`A,B`$ both have just one heavy color in this coloring. Write $`Q=C\setminus P`$ and $`k=|Q|`$.

For each $`c\in P`$ the graph induced by

```math
C\cup (S\cap N(c))
```

becomes bipartite on removing $`o(t)`$ vertices, uniformly in $`c`$. Indeed the heavy colors of $`A,B`$ are absent from $`C`$. They are also absent from all but $`o(t)`$ vertices of $`S`$, by the two matchings. The light color of $`a,c`$ occurs at most $`D`$ times in $`C`$ and nowhere in $`S\cap N(c)`$. Removing these exceptions leaves just two colors, and $`a`$ is outside the graph under consideration.

Consequently there are only $`o(t^3)`$ triangles with one vertex in $`P`$ and two in $`S`$. For an edge $`uv`$ inside $`S`$ put $`b_{uv}=|N(u)\cap N(v)\cap P|`$. The number of triangles in each displayed graph is $`o(t^3)`$, since every triangle uses an exception. Summing over $`c\in P`$ counts at least

```math
\sum_{uv\in E(G[S])} b_{uv}^2.
```

One common neighbor selects the displayed graph and the other completes the triangle in it. Thus the sum of squares is $`o(t^4)`$, proving the consequence by Cauchy–Schwarz.

## Case 1. The third part lacks a small cover

Now $`C`$ always has at least two heavy colors. In the cross deletions $`ac`$, there is room for just one each on $`A,B`$. Thus $`|Q|=o(t)`$. We show that $`H`$ has only $`o(t^3)`$ triangles meeting $`C`$.

Triangles entirely in $`C`$ are covered by any one of the displayed graphs. Triangles with two vertices in $`S`$ have already been counted, up to those meeting $`Q`$. For triangles with one vertex $`u\in S`$, put $`d_u=|N(u)\cap P|`$. If $`T_u`$ counts edges among those $`d_u`$ neighbors, then

```math
\sum_{u\in S} d_u T_u=o(t^4)
```

by summing the triangle counts of the displayed graphs again. Since $`T_u\le d_u^2`$, we have $`\sum T_u^{3/2}=o(t^4)`$ and hence $`\sum T_u=o(t^3)`$ by Hölder. This suffices since $`Q`$ is negligible.

On two sets of $`m`$ vertices each, with no triangle meeting the first set, there are at most $`m^2`$ edges. This is the case $`r=3,n=2m`$ of the [extension of Turán’s theorem by Allen, Böttcher, Hladký and Piguet](https://arxiv.org/abs/1403.3801). We include the short argument for this case.

To prove it, choose a vertex of maximum total degree among vertices of the first set. Replace all its nonneighbors in that set by independent copies of it, keeping the vertex itself. This cannot lose edges, since each replaced vertex gains at least its old degree and the old edges between replaced vertices were counted twice in their degree sum. No triangle meeting the first set is created. The remaining vertices of the first set are independent, since they neighbor the chosen vertex. If nonempty, replace them all by copies of one of them having largest degree. We now have two groups of sizes $`p,q`$ in the first set with $`p+q=m`$, joined completely to each other. Their neighbor sets in the second set are disjoint independent sets of sizes $`u,v`$. Use size zero for an absent group. The edge count is at most

```math
pq+pu+qv+\binom m2-\binom u2-\binom v2
\le pq+pu+qv+(m^2-u^2-v^2)/2
\le m^2.
```

The last step completes the squares at $`u=p,v=q`$.

For fixed $`m\ge 2`$ sample $`m`$ vertices uniformly without replacement from each of $`C,S`$, independently. The probability of seeing any triangle meeting $`C`$ is $`o(1)`$. The expected number of sampled edges is at most $`m^2+o(1)`$. Each edge has inclusion probability at least $`(m(m-1)-o(1))/t^2`$, so $`\limsup e(H)/t^2\le m/(m-1)`$. Let $`m`$ tend to infinity.

## Case 2. The third part has a small cover

We first show that $`S`$ has at least $`k-o(t)`$ vertices of degree at most $`D`$ into $`C`$. Ignore the $`o(t)`$ vertices of $`Q`$ in $`K_C`$ or outside $`N(a)`$. For each remaining $`c\in Q`$, one of $`A,B`$ has two heavy colors after deleting $`ac`$. Thus $`C`$ has one, and only one light color is available. A neighbor $`w`$ of $`c`$ with the heavy color of $`C`$ lies in $`K_C\cup S`$. Every neighbor of $`w`$ in $`C`$ has the single light color. There are at most $`D`$ of them, and $`c`$ is the only one adjacent to $`a`$. As $`a`$ is fixed, the witnesses are distinct. The $`o(t)`$ cover vertices can account for only $`o(t)`$ of them, as required.

Hence $`e(Q,S)\le k(t-k)+o(t^2)`$. For $`c\in P`$ let $`d_c=|N(c)\cap S|`$. Missing edges inside $`S`$ number at least $`\binom{d_c}{2}`$ minus the triangles through $`c`$ with two vertices in $`S`$. We have seen that these triangle counts sum to $`o(t^3)`$. Thus outside $`o(t)`$ vertices of $`P`$ they are uniformly $`o(t^2)`$. Take $`b`$ to be the maximum $`d_c`$ on this remaining set, or zero if it is empty. Since $`C`$ has only $`o(t^2)`$ internal edges,

```math
\begin{aligned}
e(H)&\le k(t-k)+(t-k)b+(t^2-b^2)/2+o(t^2)
\\&=t^2-k^2/2-(b-t+k)^2/2+o(t^2).
\end{aligned}
```

This finishes assertion 2.

## Unequal sizes with a small cover in the largest part

The following extension uses the [triangle removal lemma of Ruzsa and Szemerédi](https://arxiv.org/abs/1006.1300). Suppose the ordinary sets $`A,B,C`$ have sizes $`t,t,u`$ with $`(1+\delta)t\le u\le Lt`$ for fixed $`\delta\gt0`$ and $`L`$, that $`|S|=t+o(t)`$, and that $`M=o(t^2)`$ as above. Suppose also that the internal edges of $`C`$ admit a vertex cover of size $`o(t)`$. We claim

```math
e(G)\le 2t^2+2tu+o(t^2)
=\frac{n^2}{4}-\frac{(u-t)^2}{4}+o(t^2).
```

Perform the same trimming as before. Use a cover $`K_C`$ of size $`o(t)`$ in the row argument, allowing it to exceed $`2D+1`$. Neither $`A`$ nor $`B`$ can lack a small cover in the earlier sense. For then the fixed-neighbor argument for the other two parts would give $`r_C\ge u-o(t)`$, impossible since there are only $`t+o(t)`$ rows. For each of $`A,B`$, the product inequality paired with $`C`$ gives rank $`t-o(t)`$ since the deficit of $`C`$ is at least $`\delta t-o(t)`$. Hence we again have both matchings and $`e(S,A)+e(S,B)=o(t^2)`$.

Fix $`a\in A`$ and let $`X=(C\setminus K_C)\cap N(a)`$. Put $`X_v=X\cap N(v)`$. We show that, except for $`o(t^2)`$ incidences, each $`s\in S`$ and $`c\in X_s`$ admit a witness $`w\in S\setminus\{s\}`$ with

```math
X_s\cap X_w=\{c\}.
```

Ignore $`s`$ with $`|X_s|\le 2D+2`$. Use the coloring for deletion of $`ac`$. If either $`A`$ or $`B`$ has two heavy colors, $`C`$ has exactly one. As in Case 2, a neighbor $`w`$ of $`c`$ in that heavy color meets $`X`$ only at $`c`$, so it differs from $`s`$.

Otherwise $`A,B`$ each have a single heavy color. By the matchings, we may assume $`s`$ lacks both colors at a cost of $`o(t)`$ incidences per $`c`$. Also $`s`$ avoids the color shared by $`a,c`$. All vertices of $`X_s\setminus\{c\}`$ avoid these four colors, so they share a fifth color. A neighbor $`w`$ of $`c`$ in that fifth color must exist to block recoloring. It misses all of $`X_s\setminus\{c\}`$ and so cannot belong to $`A`$ or $`B`$ by the bound on cross defects. It differs from $`s`$.

In both cases $`w\in K_C\cup S`$, by independence of $`C\setminus K_C`$. Choose one witness for each remaining incidence. With $`s`$ fixed these witnesses are distinct, so ignoring choices in $`K_C`$ costs only $`o(t^2)`$ incidences in total. This proves the assertion.

Draw the arrow $`s\to w`$ for each retained incidence, labeling it by $`c`$. A pair used in both directions has the same label both ways. On $`S\cup X`$ form an auxiliary graph by keeping just these doubly used pairs and, for each such pair, the two edges to its label. To avoid triangles inside $`S`$, keep only pairs crossing a bipartition of $`S`$ that retains at least half the pairs, and keep the label edges just for these pairs. Such a partition exists by averaging.

The only triangles are the retained pairs together with their labels, by the singleton intersection. They are edge-disjoint, since each incidence $`(s,c)`$ has only one chosen witness. There are $`O(t^2)`$ triangles, so the triangle removal lemma says $`o(t^2)`$ edges suffice to meet them all. Thus there were only $`o(t^2)`$ doubly used pairs to begin with. We obtain

```math
e(S,C)=e(S,X)+o(t^2)\le\binom{|S|}{2}+o(t^2).
```

Adding the trivial bound on $`G[S]`$, the three cross-pair bounds and the negligible contributions proves the claim. The cover hypothesis on $`C`$ is used both to obtain the matchings and to charge almost all incidences to pairs within $`S`$.
