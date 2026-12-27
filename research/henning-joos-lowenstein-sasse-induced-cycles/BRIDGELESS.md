# A bridgeless test for all cubic graphs with bridges

OpenAI Codex and Cinna Davis

All graphs are finite and simple. A **packing** is a set of vertices inducing a 2-regular graph, possibly empty. Write $`c(G)`$ for the maximum packing size. The [previous bridge reduction](https://github.com/1337isnot1337/solved-conjectures/blob/49b5a51db2977fbcb54320f3b6191589f0d22886/research/henning-joos-lowenstein-sasse-induced-cycles/README.md) uses graphs with one vertex of degree two and all others of degree three. Their interiors can themselves have bridges. We give an equivalent test entirely on bridgeless graphs.

Consider connected bridgeless graphs $`F`$ with all degrees two or three. Call their degree-three vertices branches, with set $`B(F)`$ of size $`b(F)`$, and their degree-two vertices terminals. Let $`x`$ be any one terminal.

**Theorem.** The following statements are equivalent.

1. Every connected cubic graph $`G`$ with a bridge satisfies $`c(G)\ge |V(G)|/2`$.
2. Every such marked $`(F,x)`$ has a packing $`C`$ with
   $`|C\cap B(F)|+\mathbf1_{x\in C}\ge b(F)/2+1`$.

In condition 2, one may restrict to subdivisions of connected bridgeless loopless cubic multigraphs, with at most one subdivision vertex per edge. In each parallel class, keep just enough subdivision vertices to ensure simplicity and retain the mark. In particular, where the underlying cubic graph is simple, only one edge needs to be subdivided.

The theorem concerns the bridge case of [Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15). The marked bound and the unrestricted bridgeless cubic case remain open here.

## From a failed test to a counterexample

Write $`b=b(F)`$ and let $`t`$ count the terminals. The number $`b`$ is even by degree parity. Use the [13-vertex rooted graph](https://github.com/1337isnot1337/solved-conjectures/blob/cd0249e14e7374f4f1a0b5ff9ea3f16979caf616/research/henning-joos-lowenstein-sasse-induced-cycles/CUBIC-COMPLETION.md) with maximum packing size seven, or six when its root is forbidden. Attach one fresh copy by a single edge to each terminal except $`x`$. The resulting graph $`H`$ has order $`b+14(t-1)+1`$ and only $`x`$ has degree two.

A bridge cannot lie on a cycle, so a packing cannot select both ends of a bridge. Each attached copy contributes seven minus the indicator that its terminal in $`F`$ was selected, with all these optima simultaneously achievable. Consequently

```math
c(H)=7(t-1)+\max_C \left(|C\cap B(F)|+\mathbf1_{x\in C}\right),
```

where $`C`$ ranges over packings of $`F`$. If condition 2 fails then $`2c(H)\le |V(H)|-1`$. Join two copies of $`H`$ by an edge between the marked vertices. The resulting connected cubic graph has packing size at most $`2c(H)`$ and violates condition 1.

## Avoiding a terminal

Assume condition 2. We first prove a companion assertion. For every marked $`(F,x)`$ there is a packing **avoiding** $`x`$ that covers at least $`b(F)/2`$ branches. Use induction on $`b(F)`$. The empty set suffices for $`b(F)=0`$.

Otherwise $`x`$ lies inside a chain with branch ends $`u,v`$ and only terminals in its interior. The ends are distinct, since a returning chain would leave the remaining incident edge at its branch as a bridge. Delete the entire interior of this chain to obtain $`S`$. It is connected because the chain lies on a cycle. Its new terminals are $`u,v`$. Every bridge of $`S`$ separates $`u`$ from $`v`$, since putting the chain back removes every bridge.

Delete all bridges of $`S`$. Contracting the resulting components in $`S`$ yields a tree, and every tree edge lies on the path from the component of $`u`$ to that of $`v`$. Thus the components occur in a line. Each nonsingleton component is bridgeless with minimum degree two, since every remaining edge still lies on a cycle. A singleton can only occur internally, by the minimum degree of $`S`$. It then has degree two in $`S`$ and is an old terminal. Indeed neither $`u`$ nor $`v`$ can be in such an internal component.

List the nonsingleton components as $`F_1,\ldots,F_k`$ in order. Mark the left and right ends $`l_i,r_i`$ of each, using its incident bridge endpoints, with $`l_1=u`$ and $`r_k=v`$. These are distinct terminals in each $`F_i`$. Two incident bridges at the same vertex would leave internal degree at most one, and $`u,v`$ have degree two already in $`S`$. All these marked ends were branches in $`F`$. The other branches are exactly those still of degree three in their components. Thus, for $`b_i=b(F_i)`$,

```math
b(F)=2k+\sum_{i=1}^k b_i.
```

Take $`z_0=0`$. Choose packings $`C_i`$ from left to right and set $`z_i=\mathbf1_{r_i\in C_i}`$. If $`z_{i-1}=0`$, use condition 2 with mark $`l_i`$. If $`z_{i-1}=1`$, apply the inductive assertion to avoid $`l_i`$, which is valid since $`b_i<b(F)`$. In both cases

```math
 |C_i\cap B(F_i)|+\mathbf1_{l_i\in C_i}+z_i
 \ \ge\ b_i/2+1-z_{i-1}+z_i.
```

No bridge has both ends selected, even if we leave all singleton components empty. The union is a packing of $`F`$ avoiding the deleted chain. Summing the display gives at least $`b(F)/2+z_k`$ branches, as required.

## Reassembling the cubic graph

Delete the bridges of a connected cubic graph $`G`$ with at least one bridge. Again the components are either singletons or bridgeless graphs of minimum degree two. Root the component tree on either side of a chosen bridge, regarding that bridge as the parent edge for each side. In a subtree let $`h`$ denote the total number of vertices and let $`x`$ be the vertex incident with the parent edge. We prove from the leaves up that the subtree admits

- a packing of size at least $`(h+1)/2`$ without any restriction, and
- a packing of size at least $`(h-1)/2`$ avoiding $`x`$.

If the component at the top is a singleton, it has two children. Leave the singleton out and take the unrestricted choices in both children, already giving $`(h+1)/2`$.

Otherwise the top component $`F`$ has $`b`$ branches, the parent terminal $`x`$ and $`d`$ child terminals. For any packing $`C`$ of $`F`$ use the avoiding choice in each child whose terminal in $`F`$ is selected, and the unrestricted choice in every other child. If the child orders are $`h_j`$, the size obtained is at least

```math
 \sum_{j=1}^d (h_j+1)/2+ |C\cap B(F)|+\mathbf1_{x\in C}.
```

Since $`h=b+d+1+\sum_j h_j`$, condition 2 gives the unrestricted bound and the companion assertion gives the avoiding bound. Finally combine the unrestricted choice on one side of the initial bridge with the avoiding choice on the other. This gives $`|V(G)|/2`$ or more, proving condition 1.

## How many subdivisions need testing?

A connected bridgeless graph with no branches is a cycle and passes the marked test. Otherwise suppress its terminal chains. The result is a connected bridgeless cubic multigraph without loops by the returning-chain argument above. On the edge carrying $`x`$, retain just $`x`$ in the interior. Retain one terminal on each other edge needed to keep the graph simple, suppressing all remaining terminals. For a parallel class leave at most one edge unsubdivided, choosing an already unsubdivided edge if present. Never suppress the mark.

A packing in the shortened graph lifts through any further subdivisions. Subdivide a used edge in the packing along with the graph, and leave the new vertices of an unused edge out. This preserves inducedness and the selected branches and mark. Hence the restricted tests suffice.
