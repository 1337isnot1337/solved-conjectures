# The largest minimum degree of a four-critical graph

Let $`g(n,4)`$ be the maximum of $`\delta(G)`$ over graphs on $`n`$ vertices with chromatic number four such that deleting any edge makes the graph three-colorable. We answer the [order-of-magnitude question of Erdős](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CriticalWithLargeMinDegree.html) for four colors.

**Theorem.** For all sufficiently large integers $`n`$,

```math
g(n,4)=\Theta(n/\log n).
```

The upper bound is a consequence of the explicit estimate of Ethan Yang. The contribution here is the matching construction. All constants are absolute. They are large, since we use a finite graph to enforce each of a fixed number of color tables. See [Implementation](ROUTING.md) for the second part of the proof, including the vertex count.

## Section 1. The upper bound

Let $`d=\delta(G)`$. If $`d\lt\sqrt n`$ the desired bound holds. Otherwise take $`\varepsilon=d/n`$ in [Yang, Sparse certificates for non-three-colorability and the minimum degree of critical graphs](https://github.com/ethn-y/erdos-1032/blob/2349e96aaf0e7e1cb1c1780e79df27e521c659b1/paper/Erdos-1032-Sparse-Coloring-Certificates.pdf), Corollary 2.3. With $`b=\lfloor 6/\varepsilon\rfloor+1`$, that bound is $`n\le 20(9^b-1)/(8\varepsilon)`$. Hence

```math
\frac12\log n\le\log d
\le\log(5/2)+(6n/d+1)\log 9.
```

This proves the upper bound.

## Section 2. Making many edges indispensable

It suffices to build a graph with no proper three-coloring and a collection of marked edges such that

1. each vertex is incident to at least $`m/2`$ marked edges, and
2. for **each** marked edge there is a three-coloring whose only monochromatic edge is that edge.

Indeed, take a spanning subgraph minimal in edges subject to having no proper three-coloring. It contains every marked edge. Deleting any remaining edge now permits three colors. Restoring that edge costs at most one new color. The subgraph is four-critical, and has no isolated vertices, so deleting any vertex also lowers the chromatic number.

The marked edges will be complete bipartite graphs called blocks. A block has a left side and a right side. In each three-coloring attempt we force a specified left vertex and a specified right vertex in one block to the same color. To make every marked edge indispensable we must be free to specify *both* endpoints. In particular, vertices used to enforce the choice must themselves be covered by marked edges.

## Section 3. Four roles around a cycle

Use four copies of the construction, numbered cyclically. In addition there are vertices called **controls** that carry a finite choice and its binary address. Each control belongs to at least one block as an extra left vertex. Each ordinary vertex belongs to just one block.

The controls select which copy has role $`A`$. In cyclic order the roles are

```math
A\ \longrightarrow\ T\ \longrightarrow\ I\ \longrightarrow\ P\ \longrightarrow\ A .
```

Each arrow consists of edges from output vertices in one copy to ordinary vertices in the next. The edges are undirected. The arrow specifies which end sends a color condition. All these edges and all blocks are fixed before a role is chosen.

- The **active** copy $`A`$ uses binary trees to send two color conditions per addressed position to the **target** $`T`$. In any proper coloring these conditions force a conflict in one block.
- The **intermediate** copy $`I`$ has a fixed coloring that tolerates the changes in $`T`$ needed to move the conflict to any chosen edge.
- The **preceding** copy $`P`$ has some freedom at its outputs. These outputs can accommodate the colors used by the active trees.

We first specify the color conditions and verify the four roles. The [implementation](ROUTING.md) constructs all trees and controls using ordinary graph edges, gives them precisely the freedoms used below, and fits their vertices into the blocks. This last step accounts for the return arrow to the active copy.

## Section 4. Blocks and addresses

Use colors $`0,1,2`$. An array of blocks has a fixed permutation $`(a,b,c)`$ of those colors. In role $`T`$, the left side normally has color $`a`$, the right side $`b`$, and an exceptional vertex on either side may take $`c`$.

There are three kinds of arrays in each copy.

### 4.1. Square arrays

A square array has $`r`$ rows and $`r`$ columns of blocks. Each side has $`m`$ positions. The left side holds vertices of the trees and other output vertices, with unused positions filled by new vertices. The right side consists entirely of new vertices. These new vertices have only the marked edges and the incoming conditions.

The left address $`(u,i)`$ selects position $`i`$ on the left of **every** block of row $`u`$. The right address $`(v,j)`$ selects position $`j`$ on the right of **every** block of column $`v`$. All selected left positions will be forced to color $`c`$, as will all selected right positions. Exactly one block, at $`(u,v)`$, gets both. There are only $`rm`$ addresses per side for $`r^2m`$ vertices.

A square array is uniform in its coloring requirements, called its type. Its role $`T`$ colors are as above. In role $`I`$ it uses two fixed different colors $`i_L,i_R`$ on its two sides. In role $`P`$ its right side has a fixed color $`p`$, and its left uses the other two colors. Finally, it has a fixed two-element set $`D`$ of possible right-side colors in role $`A`$. We use a square array for **every** such tuple

```math
(a,b,c,\ i_L,i_R,\ p,\ D).
```

This is a fixed finite list. In role $`A`$ there will be one color $`d_B\in D`$ per block $`B`$ avoided by all its tree and output vertices on the left. The right side will take $`d_B`$. The placement in [Section 5 of the implementation](ROUTING.md#section-5-fitting-the-trees-into-the-arrays) ensures the following property.

**Agreement.** At a fixed left position in a fixed row, all blocks that have a tree or output vertex there have the same $`d_B`$. Filler positions impose no requirement.

### 4.2. Control arrays

Here each of $`K`$ blocks has $`m`$ ordinary positions on each side, all new vertices. Additionally each block has a control $`x`$ on its left, joined to the entire right side. One control may occur in several blocks. There are no incoming conditions from the preceding copy on $`x`$ itself.

Each control assigned to a given array has fixed colors $`(a,x_I,x_P)`$ when this copy has roles $`T,I,P`$, respectively. We use all triples, with one array per triple. Choose the other two colors $`b,c`$ in any fixed order. In role $`I`$, choose constant left and right colors for the ordinary vertices, different from each other, with right color different from $`x_I`$. Do the same for $`P`$ using $`x_P`$. In role $`A`$ the control color may vary.

An ordinary address consists of a block number and one position on each side of that block. A special address selects $`x`$ on the left and an ordinary position on the right in the same block. Thus the two kinds together can select every marked edge. The number of output addresses on each ordinary side is $`Km`$. The two sides use the same block number.

### 4.3. An array for adjusting the order

This array has $`s^2`$ blocks in a single column. Fix one permutation $`(a,b,c)`$. All vertices are new and ordinary. Each right side has size $`m`$. Each left side can have any size from $`m/2`$ through $`m`$. Map the $`m`$ nominal positions in a row onto the actual left side by any surjection. A nominal position sends its incoming conditions to its image. As in a square array, the left address chooses a row and nominal position, the right address a position in the single column. In roles $`I,P`$, take any two different constant colors on the sides.

## Section 5. Sending the conflict

An active choice specifies one array of the next copy and the appropriate address. For each nominal position the incoming conditions are simply edges to two output vertices, so their two colors are forbidden. Conditions on a square array or the one-column array are shared according to the addresses in Section 4. In a control array they are separate for each ordinary position of each block.

For ordinary choices, the following table gives the colors of the two outputs at each position in the coloring we construct. In a putative proper coloring, only the two entries in the **selected** rows of the table need to be forced by the active copy.

| Side | Position | First output | Second output | Color used at target |
| --- | --- | --- | --- | --- |
| Left | Selected | $`a`$ | $`b`$ | $`c`$ |
| Left | Other | $`c`$ | $`b`$ | $`a`$ |
| Right | Selected | $`b`$ | $`a`$ | $`c`$ |
| Right | Other | $`c`$ | $`a`$ | $`b`$ |

For an unchosen array use the two “Other” rows throughout. In a shortened row of Section 4.3 we choose the selected left pattern at **all** nominal positions mapping to the desired endpoint. Forcing just one of them suffices for the contradiction.

For a special choice in a control array, use the following table on that whole array.

| Side | Position | First output | Second output | Color used at target |
| --- | --- | --- | --- | --- |
| Ordinary left | All | $`a`$ | $`b`$ | $`c`$ |
| Right | Selected | $`b`$ | $`c`$ | $`a`$ |
| Right | Other | $`c`$ | $`c`$ | $`b`$ |

Now the selected right vertex is forced to color $`a`$. Its control $`x`$ also has color $`a`$, by the control tables.

**No proper coloring.** Any proper three-coloring induces a choice in the control graph, up to a global permutation of colors. By the [tree construction](ROUTING.md#section-2-forcing-a-selected-output), in an ordinary choice the selected left and right conditions both hold in the crossing block. In a special choice the selected right conditions hold and the control has the stipulated color. Either way one marked edge has equal ends, a contradiction.

**Moving the conflict.** Given a marked edge, take its copy as $`T`$ and choose the indicated address of that edge. The tables give a coloring on the target with just that marked edge monochromatic. In a square array other blocks of the selected row have a left exception but a constant right side. Other blocks of the selected column have the reverse. In the special case all ordinary left vertices of that control array use $`c`$ and all its controls use $`a`$. The unique right exception has color $`a`$. All other arrays keep their normal colors.

The remaining checks concern how the vertices used to send these conditions can be colored themselves.

## Section 6. Closing the cycle of color conditions

The [local colorings](ROUTING.md#section-3-the-three-other-roles) have the following properties. In role $`T`$ the tree vertices can use the default left color of their array with any desired exceptions to its third color, provided no adjacent tree vertices are both exceptions. In role $`I`$ all tree vertices use the prescribed left colors. In role $`P`$ ordinary output vertices can choose independently from prescribed two-element lists. These properties include all edges within the trees and to their controls.

Here are the details of how those local colorings fit together.

**At the target.** All exceptional tree vertices in $`T`$ lie in a single square array. Vertices in that array have the same default color. The endpoints of every internal tree edge have different defaults, so no such edge has two exceptions. The other kinds of arrays have no tree vertices. The special change of color on the ordinary left side of a control array affects only filler vertices.

**From the target to the intermediate copy.** Each output in $`T`$ has a default and a possible exceptional color that both differ from the fixed color of every vertex it addresses in $`I`$. Thus moving the conflict has no adverse effect on the next copy.

**From the intermediate to the preceding copy.** An output in $`I`$ pointing to a square array in $`P`$ uses color $`p`$ for a left destination and a color different from $`p`$ for a right destination. This permits the full prescribed list on the left and the fixed color on the right. For the other arrays the outputs avoid the prescribed fixed colors of their destinations.

**From the preceding to the active copy.** We specify the two output colors for each nominal position independently, choosing both equal. Here the agreement property matters.

- In a square array in $`A`$, color each right side with $`d_B`$. The incoming outputs to right positions use the color outside $`D`$. Those to left positions have available list $`D`$. At each row and position, use the common $`d_B`$ for the blocks with a tree or output vertex there, or any element of $`D`$ if none. This color is avoided by each such vertex. A left filler has to avoid just the incoming color and its own block's right color. Some color remains.
- In a control array in $`A`$ use fixed equal incoming colors for all positions on a given side. In each block choose a constant right color different from its incoming color and from the actual control color. Then choose a constant ordinary left color different from the right color and its own incoming color. The same rule without the control works in the array for adjusting the order.

This accounts for all arrows, marked edges and internal edges. It proves both assertions of Section 2 subject to the [implementation and placement proof](ROUTING.md).

## Section 7. Every sufficiently large order

For each sufficiently large integer $`h`$, take $`m=2^h`$ and $`s`$ the smallest power of two with $`s^2\ge h`$. In particular $`h\le s^2\lt4h`$. The implementation takes $`K=C s^2`$ and $`r=F s`$ for fixed powers of two $`C,F`$. It uses no vertices beyond the arrays and controls already counted. Its order is $`O(mh)`$. Every vertex has at least $`m/2`$ marked neighbors, including each control, since each occurs in at least one block with $`m`$ right vertices.

Hold three of the arrays of Section 4.3 fixed and vary all left sizes in the fourth independently. No tree or control needs to change size, since the addresses use nominal positions. We get **every integer** in an interval

```math
[N_h,N_h+W_h],\qquad W_h=s^2m/2,\qquad
mh\le N_h\le C_0mh
```

for an absolute constant $`C_0\ge 1`$. Apply Section 2 separately at each order in the interval.

To fill any gaps use the Hajós join. Given two disjoint four-critical graphs, remove an edge $`xy`$ in one and $`uv`$ in the other, identify $`x`$ with $`u`$, and add $`yv`$. The order is the sum minus one. The minimum degree does not fall below the smaller minimum degree, since the identified vertex has the sum of the two old degrees minus two, and the others keep their degrees.

For clarity, in any three-coloring of the two edge-deleted graphs, $`x,y`$ and $`u,v`$ must each agree in color. This precludes the added edge. If the added edge is removed, align the two colorings at the identification. If some other edge in the first graph is removed, color the first graph with just that other edge missing, so $`x,y`$ differ. Align this with a coloring of the second graph minus $`uv`$, so $`u,v`$ agree. The added edge is now proper. Interchanging the graphs handles the remaining case. This proves four-criticality.

Choose an integer $`L\gt 2C_0`$. Joins of $`t`$ graphs from the same interval realize every integer in

```math
[1+t(N_h-1),\ 1+t(N_h-1+W_h)].
```

For $`t\ge L`$ consecutive intervals overlap because $`tW_h\ge N_h-1`$. Choose a fixed integer $`U\gt 4LC_0`$. Using $`L\le t\le U`$ covers from $`1+L(N_h-1)`$ at least through $`1+L(N_{h+1}-1)`$ for all large $`h`$, since $`N_{h+1}\le 4C_0mh`$ and $`N_h-1+W_h\ge mh`$. These intervals are unbounded and leave no gaps. Every resulting order satisfies $`n=\Theta(mh)`$, so $`\log n=\Theta(h)`$ and the minimum degree is $`\Omega(n/\log n)`$. This proves the theorem.

[Implementation and vertex count](ROUTING.md) · [Source and verification record](REVIEW.md) · [Overview](README.md)
