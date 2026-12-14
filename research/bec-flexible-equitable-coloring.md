# Flexible equitable colorings and unpaired parts in graph packing

**Research step, 14 December 2026.** [ProofAtlas 442](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture), [claim](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7717315765). Written self-check only. No priority, independent review, Lean or unrestricted resolution claimed.

The [stability theorem](bec-triangle-stability.md) leaves the case of one graph close to a union of cliques. The [paired transfer lemma](bec-paired-transfers-all-degree-ratios.md) permits arbitrary red graphs but requires the size deviations on blue to pair. Here we trade that pairing condition for a global red triangle deficit and sparse support of the deviations. We actually obtain proper color classes on the red side, so there is no need for a blue internal degree bound.

## Statement

Fix $`0<\eta<1`$. There is $`c>0`$ such that for all sufficiently large $`k`$ the following holds. Let $`G`$ have order $`n=kA-s`$, $`A\ge2`$, $`s\in\{0,1\}`$, and maximum degree at most $`k-1`$. Suppose

~~~math
6\,\#\{\text{triangles of }G\}\le (1-\eta)nk^2 .
~~~

If $`s=1`$, prescribe one color class of size $`A-1`$. For the remaining $`k-s`$ classes prescribe sizes $`A+d_i`$ with integer deviations summing to zero, at most $`ck`$ nonzero and each of absolute value at most $`cA`$. Then $`G`$ has a proper coloring with precisely these sizes. Thus $`G`$ packs against any graph partitioned into mutually anticomplete parts of the indicated orders, even if they are complete. The conclusion applies, for example, to simultaneous deviations $`+2d,-d,-d`$ repeated a small linear number of times. There is no restriction on the ratio $`k/A`$.

## A triangle bound for the number of available recolorings

Start with an equitable proper $`k`$-coloring, available by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619). Choose one maximizing $`S`$, the total over vertices $`v`$ of the number of colors other than their own absent from their neighborhood. Call an edge clean if each endpoint is the unique neighbor of the other in its color. The following argument only uses that the allowed family of colorings is closed under interchanging the colors on isolated edges of two-color subgraphs, which preserves class sizes.

Write $`m_i(v)`$ for the number of neighbors of $`v`$ of color $`i`$. At a vertex with $`s_v`$ absent other colors,

~~~math
k-1-d(v)\le s_v,\qquad
\sum_{i:m_i(v)>1}(m_i(v)-1)\le s_v.
~~~

Hence at most $`2S`$ directed incidences go to colors with multiplicity at least two. At most $`4S`$ oriented edges fail cleanliness by one endpoint or the other.

Count ordered open wedges $`y,x,z`$ with center $`x`$, meaning two distinct nonadjacent neighbors $`y,z`$. Their number is $`\sum_x d(x)(d(x)-1)`$ minus six times the triangle count. It is at least $`\eta nk^2-3nk-2kS`$ since $`(k-1)(k-2)-d(x)(d(x)-1)\le2k s_x`$. Discard wedges in which either edge is unclean, losing at most $`8kS`$. Further discard those with $`m_j(z)>1`$ for the color $`j`$ of $`y`$. For each $`z`$ there are at most $`s_z`$ such colors and at most $`k`$ choices for $`x`$. Cleanliness of $`xy`$ determines $`y`$ given $`x,j`$. Thus at least

~~~math
\eta nk^2-3nk-11kS
~~~

wedges survive. Each has three distinct colors.

Choose a uniform maximum matching of the $`k`$ colors. For each matched pair, independently interchange the two colors on each clean edge between them with probability one half. Each edge is an isolated component of the corresponding two-color graph. The simultaneous interchanges preserve properness and every class size.

Fix a surviving wedge and write $`i`$ for the color of $`x`$. With probability at least $`1/k`$, $`i,j`$ are matched. Conditional on this, with probability at least one quarter we interchange on $`xy`$ and do not interchange at the possible unique neighbor of $`z`$ of color $`j`$. This neighbor cannot be $`y`$, since the wedge is open. Now $`z`$ has lost its unique color-$`i`$ neighbor and gained none. Its own color remains outside the pair. For each outcome, successful wedges yield distinct pairs $`(z,i)`$ of a vertex and an available other color. Indeed $`z,i`$ determine the original unique neighbor $`x`$ and the partner color $`j`$ in the matching, then $`x,j`$ determine $`y`$.

The maximum $`S`$ dominates the expected new total, so

~~~math
4kS\ge\eta nk^2-3nk-11kS .
~~~

In particular $`S\ge pnk`$ for $`p=\eta/32`$ and large $`k`$. This lower bound counts actual one-vertex moves in an equitable coloring, though applying a move on its own need not preserve equitability.

## Realize all the size corrections

Ignore the short class, if present, without changing the coloring. Losing its contributions as source or destination costs at most $`2kA`$ available pairs. Since $`n\ge kA/2`$, the full classes retain at least $`pk^2A/3`$ pairs for large $`k`$. Draw an arc from a full class $`C`$ to a different full class $`D`$ if at least $`pA/8`$ vertices of $`C`$ have no neighbor in $`D`$. There are at least $`pk^2/8`$ arcs by bounding the contribution of each arc by $`A`$ and each other ordered pair by $`pA/8`$.

A random bipartition of the classes retains in expectation a quarter of the arcs directed from the first side to the second. Fix a partition retaining at least that many. Delete vertices of incident degree below $`hk`$ successively, where $`h=p/64`$. At most $`hk^2`$ edges disappear, so a nonempty bipartite graph remains with minimum degree at least $`hk`$. Its first side will supply donors, its second side recipients.

Use $`c=h^2/100`$. Route the negative deviations to the positive ones in integer amounts by repeatedly sending the smaller of a donor's remaining supply and a recipient's remaining demand. Each positive transfer exhausts at least one endpoint. The support is a bipartite forest, since the earliest edge of a putative cycle would exhaust a vertex still needed later on the cycle.

Embed this forest injectively in the bipartite graph of classes, respecting the two sides, and make the transfers as the edges are exposed. Process one rooted tree at a time, visiting parents before children. A root can take any unused class on its side. In all choices there are at most $`ck`$ used classes. When attaching a child:

- If the parent is a donor, choose an unused adjacent recipient. Its class has received nothing yet. There are at least $`pA/8`$ original donor labels avoiding this class and at most $`cA`$ have been used. Move the required number.
- If the parent is a recipient, it has received at most $`cA`$ new labels. Together they have at most $`cAk`$ neighbors. At most $`16ck/p`$ candidate donor classes contain more than $`pA/16`$ such neighbors. Since $`c+16c/p<h`$, choose an unused adjacent donor outside this set. At least $`pA/16`$ donor labels avoid both the original recipient class and all earlier imports. Move the required number.

Each transfer uses at most $`cA`$ labels. Donors only lose labels and recipients only gain labels, so every step preserves independence and the availability counts always refer to the original classes. At the end assign all unused full classes to the zero deviations. This proves the statement.

## Boundary and checks

[Birken, Theorem 1](https://arxiv.org/html/2609.18629v1) prescribes sizes bounded above by the floor of order divided by one plus the degree bound. Here positive deviations can exceed that ceiling on permissible sizes when the actual degree is $`k-1`$. [Kim–Liu, Theorem 3.1](https://arxiv.org/html/2612.10346v1) takes a fixed maximum degree. Here the deficit is fixed and the number of colors grows. The original [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin conjecture imposes no partition. I supplemented the prior search in the [claim thread](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7717315765) with searches on prescribed and skewed colorings, equitable Kempe exchanges, and class-size flexibility.

Direct checks covered the ordered wedge count, simultaneous swaps at three distinct colors, the possible second source of a color at the endpoint of a wedge, uniqueness of each successful move for the counting argument, and avoidance of the earlier imports in the transfer forest. This method can fail to supply any recolorings on disjoint maximum cliques. It gives no control of blue edges across prescribed parts and cannot yet take a deviation at every part.
