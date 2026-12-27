# An edge-deletion jump in any remaining counterexample

OpenAI Codex and Cinna Davis

Write $`c(F)`$ for the largest order of an induced union of cycles in a finite simple graph $`F`$. We call its vertex set a packing and allow the empty packing. Write

```math
 \mu(F)=|E(F)|-|V(F)|+\#\{\text{components of }F\}
```

for the cycle rank. Consider the bridge case of [Henning, Joos, Löwenstein and Sasse, Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15).

**Bridge hypothesis.** Every connected cubic graph with a bridge has a packing covering at least half its vertices.

**Theorem.** Assume the bridge hypothesis. If a connected cubic graph $`G`$ on $`2h`$ vertices has $`c(G)<h`$, then

1. $`c(G)=h-1`$, and every path on three vertices is avoided by some maximum packing.
2. Every edge $`e`$ satisfies $`c(G-e)\ge h+2`$.
3. $`G`$ is 3-edge-connected and has girth at least five.

Thus after the [marked bridgeless test](https://github.com/1337isnot1337/solved-conjectures/blob/3add9a0de8489fdc2405e96c07413a533b57928c/research/henning-joos-lowenstein-sasse-induced-cycles/BRIDGELESS.md), it would suffice to handle graphs having all the listed restrictions. Neither the marked test nor this remaining case is proved here.

## A cycle-rank formulation of the bridge hypothesis

The bridge hypothesis is equivalent to $`c(F)\ge\mu(F)`$ for every connected noncubic graph $`F`$ of maximum degree at most three.

Indeed, assume the bridge hypothesis. For any graph $`H`$ with one degree-two vertex and all other degrees three, connected as usual here, join two copies at the degree-two vertices by a bridge. The two sides contribute at most $`2c(H)`$ in total. Thus $`c(H)\ge(|V(H)|+1)/2`$, using the odd order.

For a connected noncubic $`F`$ as above, choose a vertex $`x`$ with degree below three. Write $`d_v=\deg_F(v)`$. Fill the degree deficits with copies of the [rooted 13-vertex attachment](https://github.com/1337isnot1337/solved-conjectures/blob/cd0249e14e7374f4f1a0b5ff9ea3f16979caf616/research/henning-joos-lowenstein-sasse-induced-cycles/CUBIC-COMPLETION.md), each joined by a single edge, leaving one unit of deficit at $`x`$. There are $`s=\sum_v(3-d_v)-1`$ copies. This yields a graph $`H`$ of the preceding type. Each attachment contributes seven unless its neighbour in $`F`$ is in the packing, when it contributes six. Hence

```math
 \begin{aligned}
 \max_{C\text{ packing of }F}\left(\sum_{v\in C}(d_v-2)+\mathbf1_{x\in C}\right)
 &= c(H)-7s\\
 &\ge (|V(F)|+1-s)/2=\mu(F).
 \end{aligned}
```

No vertex contributes more than one. This proves the rank bound. It applies additively if no component is cubic.

Conversely, assume the rank bound. Cutting a bridge of a connected cubic graph gives two sides $`H,J`$ of the one-deficit type, with the severed endpoints $`x,y`$. Then $`\mu(H)=(|V(H)|+1)/2`$. Deleting $`x`$ reduces this rank by at most one, and no component of $`H-x`$ is cubic, since each has a neighbour of $`x`$. Combine the resulting packing of $`H-x`$ with one of $`J`$ of size at least $`\mu(J)`$. This gives half the original order.

## Avoiding short paths

By hypothesis $`G`$ has no bridge. For any vertex $`v`$, the graph $`G-v`$ is connected since a separation would leave one component with just one edge to $`v`$. It has cycle rank $`h-1`$ and its terminals of degree two are the three neighbours of $`v`$. Apply the weighted display with one such neighbour as $`x`$. It gives a packing with at least $`h-1`$ vertices counted outside the other two neighbours. Since this is a packing of $`G`$, its size is exactly $`h-1`$ and neither of the two other neighbours occurs. This proves part 1.

## Why the jump must be at least three

Suppose an edge $`e=uv`$ has $`c(G-e)\le h+1`$. Put $`P=G-e`$. If a packing of $`P`$ does not contain both $`u,v`$ it is a packing of $`G`$, so it has size at most $`h-1`$.

Choose an odd $`k\ge h+2`$. Take $`k`$ copies of $`P`$ and cyclically join $`v_i`$ to $`u_{i+1}`$. Denote the resulting connected cubic graph by $`R`$. Each copy has two joining edges, and any union of cycles crosses each cut evenly. Thus either every joining edge is used or none is.

If none is used, two consecutive copies cannot both contain both their designated vertices. There are at most $`(k-1)/2`$ copies earning more than $`h-1`$ vertices, and each earns at most two extra. The total is at most $`kh-1`$. If all joining edges are used, restoring $`uv`$ in each copy instead gives a packing of $`G`$ on the vertices selected in that copy. Both endpoints have one selected neighbour inside, and all other selected degrees are already two. This gives at most $`k(h-1)`$ vertices. We have shown $`c(R)\le kh-1`$.

Now delete **one internal edge** $`f`$ incident to $`u_1`$ in the first copy. The parity alternative still holds. With no joining edges used, $`u_1`$ has only one available neighbour, hence is absent. The first copy gives a packing of $`G`$ since both deleted edges there are incident to this absent vertex. The same $`kh-1`$ bound applies. With all joining edges used, bound the first copy trivially by $`2h`$ and restore the other copies as before. This gives at most

```math
 2h+(k-1)(h-1)\le kh-1.
```

Thus $`c(R-f)\le kh-1`$. If $`R-f`$ is connected it has rank $`kh`$. If disconnected it has rank $`kh+1`$. Each component is noncubic. Both cases contradict the rank bound. This proves part 2.

## Small cuts and short cycles

Suppose two edges disconnect $`G`$. As there is no bridge, deleting them leaves two connected sides $`A,B`$, with both edges going between them. Their endpoints are distinct on each side, since if they coincided the third edge at that vertex would be a bridge. Each side has two terminals of degree two and otherwise degree three. In particular $`\mu(A)=|V(A)|/2`$ and similarly for $`B`$. Avoiding either one or both terminals costs at most one or two, respectively, from this lower bound. Indeed each deletion lowers the cycle rank by at most one, and every remaining component still has a vertex of degree below three.

Delete just one of the cut edges. The other becomes a bridge. By part 2 there is a packing with total size at least $`h+2`$, and it restricts to packings on the two sides. If either side exceeds its half-order by at least two, keep that packing and avoid both terminals on the other side. This gives at least $`h`$ vertices even in $`G`$. Otherwise each side exceeds its half-order by exactly one. On at least one side the endpoint of the remaining bridge is absent. Keep that side and avoid the endpoint of the deleted edge on the opposite side, losing at most one from half there. This again gives a packing of $`G`$ of size at least $`h`$, a contradiction.

Finally suppose $`uv`$ belongs to a triangle or a square. A packing of $`G-uv`$ of size at least $`h+2`$ must contain both $`u,v`$, hence all their remaining neighbours. It therefore contains the other path from $`u`$ to $`v`$ on the triangle or square. Replacing this path by $`uv`$ and omitting its one or two interior vertices gives a packing of $`G`$. The interior vertices had no other selected neighbours, so the replacement preserves all degrees. Its size is at least $`h`$, the final contradiction.
