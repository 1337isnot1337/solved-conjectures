# Induced trees in finite unions of shift subgraphs

This is a presentation of [Cinna Davis's 24 November argument](https://github.com/1337isnot1337/solved-conjectures/blob/fffbd411f9499503a0b8330db517ac3ca7af1160/research/gyarfas-sumner/finite-shift-unions.md).
See the [source comparison and audit](AUDIT.md).

## Statement

Work with finite simple graphs. Represent a vertex of a shift graph by
a pair $`(x,y)`$ of labels with $`x\lt y`$ in a linearly ordered set.
Use distinct pairs for distinct vertices. The shift arcs are
$`(x,y)\to(y,z)`$. Forgetting their directions gives a shift graph.
A **shift subgraph** may keep any subset of these edges.

**Theorem.** For each tree $`T`$ and integer $`k\ge1`$ there is a
constant $`C=C(T,k)`$ with the following property. Let $`G`$ be the
union of $`k`$ shift subgraphs. If any one constituent has chromatic
number greater than $`C`$, then $`G`$ contains an induced copy of
$`T`$. In particular, $`\chi(G)\gt C^k`$ suffices. Neither the vertex
sets nor the labelings need coincide.

This answers [Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev,
Problems 1.13 and 1.14](https://arxiv.org/pdf/2607.23754v2#page=8)
with $`k=1`$ and $`k=2`$, respectively. In the second question
both constituents are shift graphs of high chromatic number.

## Reduction to pairs

A canonical shift graph in dimension $`d\ge2`$ uses increasing
$`d`$-tuples. An arc identifies the suffix of length $`d-1`$ with
the next prefix of that length. Replace each tuple by the pair of
lexicographic ranks of its prefix and suffix in a common list of
$`(d-1)`$-tuples. The ranks increase and together determine the
original tuple. Arcs correspond exactly. Thus the same constant works
in **all** dimensions, which can differ between constituents. Compare
[Fact 3.2(3)](https://arxiv.org/abs/2607.23754v2).

Pad missing vertices in each constituent with isolated pairs using
distinct new labels. A tuple of proper colorings of the constituents
colors the union properly, giving the last assertion of the theorem
from the first. Fix one constituent as **red** and call the other
$`b=k-1`$ constituents the extra colors. We will bound the red
chromatic number if the union has no induced $`T`$.

## Constants and restrictions

A single vertex is immediate. Let $`t=|V(T)|\ge2`$ and root the
tree with height $`h`$ measured in edges. Set

```math
\begin{aligned}
 H &= \sum_{r=0}^{h-1}(b+1)^r, &
 q &= t + b\,t(t-1) + 2,
 \\ Q &= q(2^H)^{H+1},&
 N &= \sum_{r=0}^{H} Q^r,
 \\ M &= 1+2kN, &
 P &= 4b(M-1).
\end{aligned}
```

Here $`N`$ counts the vertices in a complete $`Q`$-ary rooted
tree of height $`H`$. We call such a tree a host. Children are
out-neighbors of their parents in the red shift orientation.

We work in a red subgraph $`K`$ obtained by restricting vertices
and edges. The original union, including all discarded red edges,
still determines inducedness. An extra-color coordinate is **pinned**
in $`K`$ if for every $`v`$ it is constant on the red out-neighbors
of $`v`$ in $`K`$. Its value can depend on $`v`$. Restrictions
preserve pins. If both coordinates of one extra color are pinned,
injectivity bounds red outdegree by one. Reverse topological greedy
coloring then uses at most two colors.

Assume there is no such fully pinned color. For a vertex $`w`$, let
$`L(w)`$ contain the labels of its unpinned extra coordinates, tagged
by color. Two labels of the same color count as equal even if they
occur in different coordinates.

## Grow a host or obtain more pins

Put $`A_0=V(K)`$. Include $`v`$ in $`A_{r+1}`$ if it has $`M`$
distinct red out-neighbors in $`A_r`$ with pairwise disjoint sets
$`L(w)`$. With no extra colors only the number of neighbors matters.
These sets $`A_r`$ are nested by monotonicity of the rule.

**Suppose $`A_H`$ is empty.** The layers
$`A_r\setminus A_{r+1}`$ for $`0\le r\lt H`$ partition the vertices.
For $`b=0`$ each layer has red outdegree less than $`M`$. Disjoint
palettes and reverse topological order give at most $`HM`$ colors.

For $`b\ge1`$, in a layer, at each source $`v`$ take a maximal family
of its red out-neighbors in that layer with pairwise disjoint
$`L(w)`$. It has size at most $`M-1`$. Its labels meet $`L(w)`$ for
every such neighbor, including selected ones since these sets are
nonempty. For each extra color list its covering labels at $`v`$ in
order. There are at most $`2(M-1)`$ of them.

For each layer arc $`v\to w`$ choose a covering label in $`L(w)`$.
Record the color, index in that color's list at $`v`$ and unpinned
coordinate of $`w`$ witnessing membership. This partitions the layer
edges into at most $`P`$ subgraphs. Within each subgraph the specified
coordinate is now pinned. If each subgraph admits $`D`$ colors,
the layer admits $`D^P`$ by the tuple coloring. The whole of $`K`$
then admits $`HD^P`$ colors.

**Suppose $`A_H`$ is nonempty.** Grow a host from any vertex in
$`A_H`$ in parent-before-child order. At depth $`r`$ use vertices in
$`A_{H-r}`$. At each step choose a child among the $`M`$ candidates
given by its parent's membership. Require its red second label to be
new among **all** earlier red labels. In each extra color require
each unpinned label to be new among **all** earlier labels of that
color, even the earlier pinned ones.

The candidates have the same red first label, hence distinct red
second labels. Their tagged sets are disjoint. Each old label therefore
excludes at most one candidate in its color. At most $`2k(N-1)\lt M`$
labels have occurred. This proves existence at every step, and fresh
red second labels give distinct vertices.

Even in the original canonical red graph on these vertices the only
edges are the host edges. Indeed, a new child can have no earlier
red predecessor except its parent because red second labels are
distinct. It cannot precede an earlier vertex since its red second
label is fresh. The parent edge belongs to $`K`$.

For each extra color we may arrange that its second coordinate is
unpinned. If necessary swap that color's coordinates everywhere and
reverse the label order. This preserves the undirected graph and
reverses its shift orientation. In the resulting orientation each
host vertex has at most one predecessor in that color, since second
labels are distinct. No arc points to an earlier-added vertex, since
second labels were chosen fresh. Thus the extra arcs on the host
have total indegree at most $`b`$ at each vertex and always point
forward in the construction order.

## Remove extra edges

Mark each host vertex by the set of positive distances to its
strict host ancestors joined to it by an extra edge. Each mark
contains at most $`b`$ distances. Prune to a complete $`q`$-ary host
with the same root and height such that every level has a common mark.

Indeed, proceed from the leaves upward. After pruning below each of
the $`Q`$ children of a vertex, each child's retained subtree has a
list of at most $`H+1`$ level marks. At that depth the list length
is fixed and there are at most $`(2^H)^{H+1}`$ possible lists.
Keep $`q`$ children with identical lists and their pruned subtrees.
Every retained vertex keeps all its ancestors.

On depths $`0,\ldots,H`$ put all consecutive forward arcs, and put
$`i-a\to i`$ whenever the mark at depth $`i`$ contains $`a`$.
Every level reaches $`H`$. Indegree is at most $`b+1`$, so at most
$`\sum_{r=0}^{h-1}(b+1)^r=H`$ levels can reach $`H`$ in fewer than
$`h`$ steps. From a remaining level take a shortest path to $`H`$.
Every arc goes forward, so any chord would shorten this path.
Take $`h+1`$ successive vertices on the path, at depths
$`\ell_0\lt\cdots\lt\ell_h`$.

Place the root of $`T`$ at any vertex at depth $`\ell_0`$. Place the
children of an image at depth $`\ell_j`$ below it at depth
$`\ell_{j+1}`$, in distinct immediate branches. This preserves and
reflects ancestry. For comparable images, adjacency is exactly
adjacency of their depths in the depth graph, by the marks and red
inducedness. Therefore comparable pairs have precisely the desired
edges, even when the path skips host levels.

It remains to avoid extra edges between incomparable images. At every
target parent assign its children to immediate branches by a uniform
random injection, independently for different parents. In an assigned
branch use its first vertex at the required depth in a fixed ordering.

For an ordered incomparable target pair $`u,v`$, expose only the
placements along the root-to-$`v`$ path, including the branch used at
their last common ancestor $`z`$ toward $`v`$. At most $`b`$
vertices of the pruned host can be extra predecessors of the image of
$`v`$. Each is in at most one other immediate branch of the image of
$`z`$. The branch used toward $`u`$ is still uniform among the
$`q-1`$ other branches. Indeed, later choices along the exposed path
only use the branch toward $`v`$ and fresh injections. Thus the
conditional probability of an extra arc from the image of $`u`$ to
that of $`v`$ is at most $`b/(q-1)`$. The union bound gives total
failure probability at most $`t(t-1)b/(q-1)\lt1`$. Some placement
is induced.

## Finish

If $`G`$ avoids the induced tree then the host case is impossible at
every restriction. When $`b=0`$, take $`C=HM`$. For $`b\ge1`$ put

```math
D_0=2,\qquad D_{s+1}=H D_s^P,\qquad C=D_{2b}.
```

Induct on the number $`s`$ of unpinned extra coordinates to bound
$`\chi(K)`$ by $`D_s`$. A fully pinned color gives the bound two.
Otherwise the layer argument uses edge subgraphs with at most
$`s-1`$ unpinned coordinates and the sequence is nondecreasing.
This proves the theorem.

**Two consequences.** For a fixed nonempty forest, join its components
into a tree by length-two paths with fresh interior vertices. The
original forest remains induced. Also, suppose each constituent merely
has a homomorphism to a shift graph with each fiber of size at most
$`L`$. Number the vertices separately within each fiber and partition
by the tuple of these numbers over all colors. In each of at most
$`L^k`$ parts the maps are injective. Disjoint palettes bound the
chromatic number of an induced-$`T`$-free union by $`L^k C^k`$.
This last bound depends on $`L`$.
