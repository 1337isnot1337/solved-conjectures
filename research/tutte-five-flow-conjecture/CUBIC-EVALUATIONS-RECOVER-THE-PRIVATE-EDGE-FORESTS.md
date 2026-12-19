# Cubic evaluations recover the physical edge forests

Let $`G`$ be a connected simple cubic graph. An edge-private witness for $`e`$ is an $`\mathbb F_5`$ circulation $`h_e`$ zero at $`e`$ and nonzero at every other edge. A hypothetical smallest five-flow counterexample has these witnesses for every physical edge. [Private-witness reduction](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md#5-the-simultaneous-critical-source-conditions).

**Forest theorem.** For any forest $`T`$ in $`G`$, choose one private witness for each edge of $`T`$. The degree-three Veronese vectors of the chosen witnesses are linearly independent. In particular, if one can fit the witnesses for even one spanning tree into a space of dimension $`r`$, then

```math
 |V(G)|\le 1+\binom{r+2}{3}.
```

Here the Veronese vector consists of all degree-three coordinate monomials, with repetitions of coordinates allowed. This gives a polynomial order bound at fixed witness rank. It uses every incidence of the original graph, without assuming that two-parameter or higher-arity shift packets pass a local occurrence test.

## A cubic on the three currents at a vertex

Orient the edges, order the three incidences at each vertex $`v`$, and read their currents $`a,b,c`$ as outgoing. They satisfy $`a+b+c=0`$. Define

```math
 D_v(h)=(a-b)(b-c)(c-a),\qquad D(h)=(D_v(h))_{v\in V(G)}.
```

If all three currents are nonzero, two agree. In fact three distinct elements of $`\mathbb F_5^*`$ sum to the negative of the omitted nonzero element. If exactly one current vanishes, the triple is a permutation of $`(0,t,-t)`$ with $`t\ne0`$, so its entries are distinct. If two currents vanish, all three do. Consequently $`D_v(h)\ne0`$ exactly at vertices incident with one zero edge. Reordering a star only changes the sign of its cubic.

For a connected graph a nonzero circulation has $`D(h)=0`$ exactly when it is nowhere-zero. Indeed, if a zero edge exists under these equations, its endpoints must have all three currents zero. The same conclusion propagates across every incident edge and hence the entire connected graph. Thus the full-cover condition says precisely that the homogeneous cubics $`D_v`$ have no common nonzero $`\mathbb F_5`$ point in the circulation space.

## The linear map and the rank bound on every edge set

For any edge set $`A`$ with chosen private witnesses, put $`W_A=\langle h_e:e\in A\rangle`$ and $`r_A=\dim W_A`$. In a basis of $`W_A`$, write $`\nu_3(x)`$ for the vector of its $`\binom{r_A+2}{3}`$ cubic monomials. Each $`D_v`$ is homogeneous of degree three, so there is a linear map taking $`\nu_3(x)`$ to $`D(x)`$. In particular $`\nu_3(h_e)`$ maps to a column with nonzero entries **exactly at the two endpoints of $`e`$**.

If a linear relation on the images is supported on a nonempty forest, a leaf row forces the coefficient of its unique incident edge to vanish. Iterating proves independence. The preimages in the Veronese space are independent as well. More generally, if $`c(A)`$ counts the components of $`(V(G),A)`$, including isolated vertices, then

```math
 |V(G)|-c(A)\le\mathop{\mathrm{rank}}\{\nu_3(h_e):e\in A\}\le\binom{r_A+2}{3}.
```

There is an exact refinement of the lower bound. Write $`b_{ve}=D_v(h_e)`$ at either endpoint. Traversing $`e=uv`$ from $`u`$ to $`v`$ gives the ratio $`-b_{ue}/b_{ve}`$, inverted under reversal. Call a component balanced if the product of these ratios around every cycle is one. Let $`c_{\rm bal}(A)`$ count balanced components, including isolated vertices. The image matrix has rank exactly $`|V(G)|-c_{\rm bal}(A)`$. Indeed, in its left kernel a choice of one vertex coefficient fixes every other coefficient in the component by the displayed ratios. A nonzero choice is consistent precisely when every cycle product is one. Thus each unbalanced component increases the preceding lower bound by one.

The critical graph satisfies a concrete local rank cutoff. Its girth is at least twelve by [Korcsok, Theorem 2.10](https://dspace.cuni.cz/bitstream/handle/20.500.11956/62557/DPTX_2013_2_11320_0_392261_0_148932.pdf?isAllowed=y&sequence=1#page=20). At either endpoint of any edge, grow all nonbacktracking paths of length at most five without using that edge as the first step. Within either rooted tree, a collision would produce a cycle of length at most ten. A collision between the two trees would give a cycle of length at most eleven using the central edge, by taking first meeting paths. Thus the two rooted trees and the central edge form a tree on $`2(1+2+4+8+16+32)=126`$ vertices. Possible additional edges between the leaves do not enter the tree. Its 125 private witnesses have rank at least nine, since $`\binom{8+2}{3}=120`$. This applies around **every** original edge and, by the order bound, also to the private witnesses of every spanning tree.

## The graph is visible among the smallest nonzero outputs

Suppose additionally that $`G`$ is three-edge-connected. Let $`h\ne0`$, let $`B`$ be the support of $`D(h)`$, and let $`S`$ be the vertices at which all incident currents vanish. Every edge leaving $`S`$ ends at a vertex of $`B`$, and each vertex of $`B`$ has only one zero edge. Therefore $`|\delta(S)|\le |B|`$. If $`|B|\le2`$, then $`S`$ is empty by three-edge connectivity, since $`h\ne0`$ excludes $`S=V(G)`$. In that case the zero edges form a matching with endpoint set $`B`$. There is no output of weight one, and an output of weight two comes exactly from a circulation with a single zero edge.

If $`W`$ contains private witnesses for all edges, the supports of the weight-two outputs of $`D|_W`$ are consequently **exactly the edge set of $`G`$**. This recovers the adjacency on the labelled vertex coordinates. If the graph has no five-flow, every nonzero circulation has a nonzero output, and the least output weight is two.

In the cyclically six-edge-connected critical graph there is also a description through weight five. If $`1\le |B|\le5`$ the induced graph on $`S`$ is a forest. Otherwise its cyclic component and a cycle in the nonzero support are separated by $`\delta(S)`$. The nonzero support contains a cycle because each of its vertices has at least two nonzero incidences. If $`s=|S|`$, $`j`$ is the number of tree components of $`G[S]`$, and $`p`$ counts zero edges with both endpoints in $`B`$, then

```math
 |B|=s+2j+2p.
```

This follows from the cubic degree sum $`|\delta(S)|=s+2j`$. All other zero edges at $`B`$ are exactly the $`p`$ disjoint pairs. The cyclic connectivity used here is the conclusion of [Kochol's reduction](https://www.sciencedirect.com/science/article/pii/S0095895603000807).

## Lower degrees when fewer minority types occur

Fix a full private family spanning an $`r`$-dimensional space. For each $`v`$ let $`t_v`$ be the number of different equal pairs among the all-nonzero local triples in that family. A nonzero triple has exactly one equal pair, since $`3a=0`$ forces $`a=0`$ over this field. Thus $`1\le t_v\le3`$ in the original simple cubic graph. For $`j=1,2,3`$ let $`S_j=\{v:t_v\le j\}`$. Then

```math
 |S_j|-\mathbf1_{\{S_j=V(G)\}}\le\binom{r+j-1}{j}.
```

At each vertex in $`S_j`$ take the product of the $`t_v`$ difference forms for its observed equal pairs, repeating one of them as needed to reach degree $`j`$. On the private family the product vanishes off the three rows indexed by incident edges, and it is nonzero at all three of those rows. The evaluation matrix therefore has the same incidence pattern there. A kernel vector on the selected vertex columns must propagate along every graph edge; at an omitted vertex the coefficient is zero. Connectedness gives column independence on a proper set $`S_j`$, and kernel dimension at most one for the full set. Degree-$`j`$ monomial evaluation gives the claimed upper bound. The degree-two case controls vertices exhibiting at most two minority types, extending the previous [one-type bound](HOMOGENEOUS-PRIVATE-ROW-FOREST.md).

## Rank three is attained at the maximum even order

For $`r=3`$ the bound gives $`|V|\le11`$. Cubic graphs have even order, so at most ten vertices are possible. The Petersen graph attains ten with a three-dimensional subspace of its six-dimensional circulation space. To specify it, index the outer pentagon edges $`i\to i+1`$, spokes $`i\to5+i`$, and inner pentagram edges $`5+i\to5+((i+2)\bmod5)`$ in three consecutive blocks numbered from zero, with outer subscripts taken modulo five. The six chord edges have indices $`4,10,11,12,13,14`$. Their complement is a tree, so chord currents determine a unique circulation. Use the three rows of chord currents

```math
 \begin{pmatrix}1&3&2&4&4&1\\1&1&2&2&2&3\\0&1&1&4&3&3\end{pmatrix}.
```

For the tree edges $`0,1,2,4,5,8,10,12,14`$, respectively, private witnesses in this span have the following coefficient triples in the displayed row order:

```math
 (1,3,1),\ (1,0,1),\ (1,0,0),\ (0,0,1),\ (1,3,3),\ (0,1,0),\ (1,2,0),\ (1,2,3),\ (1,1,2).
```

Conservation on the complementary tree determines each remaining edge value. The [standalone Python check](verify_cubic_private_forest.py) checks all 125 coefficient triples, their vertex equations and cubic outputs, identifies the precise nine private edges and verifies that they form a spanning tree. This is a sharpness example for the private-rank bound; Petersen itself admits a five-flow.

## What a finite-core proof still needs

For a tree's witnesses let $`k`$ be the size of a maximum cut's internal matching and let $`s`$ be the dimension of the subspace of their span having zero current on that matching. Restriction to those $`k`$ coordinates gives $`r\le k+s`$. A universal bound on the private-witness rank of some spanning tree would now give a universal order bound. The criticality and gain equations proved here do not yet supply that rank bound. No finite list of potential counterexamples or nowhere-zero circulation on an arbitrary bridgeless graph follows presently.
