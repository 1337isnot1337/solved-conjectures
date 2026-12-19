# Shift labels with an error allowance

This lemma is used to count private neighbors in the
[ladder argument](README.md). The proof adapts the choice of a host
and the fixing of coordinates in Cinna Davis's
[finite shift-union proof](../../shift-audit/PROOF.md).
Here the labels may be inaccurate. The hypothesis on the orientation
makes the final embedding step shorter.

## A covering lemma

Suppose a finite graph has an acyclic orientation with no bypass
and $`k\ge1`$ pairs of labels $`I_j(x),O_j(x)`$ per vertex. The
two labels in a pair lie in a common metric space with distance
$`d_j`$. Fix a radius $`r\ge 0`$. Suppose that, in **each** pair,
distinct vertices have label pairs separated by more than $`8r`$
in the maximum metric. Suppose every arc $`x\to y`$ has some $`j`$
with

```math
 d_j(O_j(x),I_j(y))\le r .
```

**Lemma.** For each tree $`T`$, if the graph excludes an induced
$`T`$ then its chromatic number is bounded in terms of $`k,T`$ only.

Give each arc one witnessing color. It is enough to bound the
chromatic number of any chosen color, called red, by taking the
tuple of the colorings. We may restrict the red digraph $`K`$ by
deleting vertices and arcs. Throughout, inducedness refers to
the full original graph.

Let $`t=|V(T)|\ge2`$ and root $`T`$ at height $`h`$, the maximum
distance to the root. For any of the $`b=k-1`$ other colors, a
coordinate is fixed if it has been required, at all red children
of each $`x`$ in $`K`$, to lie in a ball of radius $`4r`$ whose
center can depend on $`x`$. These requirements persist under
restriction. Initially impose none. If both coordinates of any
one color are fixed, $`K`$ has outdegree at most one by separation.
It is two-colorable in reverse topological order.

Assume this does not happen. List at each vertex its unfixed
coordinates, retaining the color tags. Two lists are separated if
all entries of one are more than $`4r`$ from all entries of the
other with the same tag. Put

```math
 q=t+b\,t(t-1)+2,\qquad N=\sum_{i=0}^h q^i,\qquad M=1+2kN .
```

Start with the vertices of $`K`$. At each round retain just those
remaining vertices having $`M`$ red out-neighbors in the remaining
set with pairwise separated lists.

If no vertices survive $`h`$ rounds, consider each of the at most
$`h`$ removal layers separately. In a layer without extra colors
the red outdegree is at most $`M-1`$, giving $`M`$ colors. Otherwise,
at each $`x`$ take a maximal separated family of its red out-neighbors
within the layer. The at most $`2b(M-1)`$ tagged entries of the
family come within $`4r`$ in matching color of some unfixed entry
of every red out-neighbor there. This includes family members
because every list is nonempty. Partition the red arcs of the layer
by index in this list at $`x`$ and the coordinate at the head that
it covers. In each of boundedly many parts one more coordinate is
fixed. Induction on the number of unfixed coordinates now bounds
the chromatic number. Use product colorings for arc partitions and
disjoint palettes for layers.

## If a vertex survives

Grow a full $`q`$-ary tree of height $`h`$ from that vertex along
red arcs, using for each new child one of the $`M`$ candidates
guaranteed by the preceding round. Grow in parent-before-child order.
Require the red output and every unfixed extra entry of the child
to be more than $`2r`$ from **every** earlier entry of its color.
For red, the candidate inputs have diameter at most $`2r`$, so the
outputs are more than $`8r`$ apart. For other colors the lists
are separated. Each earlier entry therefore rules out at most one
candidate. There are fewer than $`2kN`$ such entries. This gives
distinct vertices, and distinct red outputs at pairwise distances
greater than $`2r`$.

No new vertex can have a red arc to an earlier vertex. It has at
most one earlier red predecessor, necessarily its parent. In each
other color, if necessary reverse the arcs and swap the two roles
of the labels to make the output unfixed. The same distance argument
shows that every vertex has at most one incoming arc of that color
in the host, all arcs going forward in construction order. The
original orientation forbids edges to nonparent ancestors in the
host, since the red host paths are directed in that orientation.

Embed $`T`$ in the host by independent uniform injections of children
at each node, preserving the root. For an ordered incomparable pair
$`u,v`$ of tree vertices, expose the root path through the image of
$`v`$. The first branch toward $`u`$ at the split is uniform among
the other $`q-1`$ branches. At most $`b`$ of them contain a possible
extra predecessor of the image of $`v`$. The union bound over the
ordered pairs is at most $`t(t-1)b/(q-1)\lt1`$. Thus some embedding
is induced, a contradiction. The one-vertex case is immediate.

## A separated set of high chromatic number

We also need the following elementary fact for any finite triangle-free
graph $`G`$. Fix a nonnegative integer $`a`$ and take a maximal set
$`S`$ such that any two distinct members have open neighborhoods in
$`G`$ differing on more than $`a`$ vertices. Then

```math
 \chi(G)\le (2a+1)(2a^2+4a+2)\chi(G[S]).
```

Choose a representative $`s(x)\in S`$ differing from $`x`$ on at
most $`a`$ neighbors. For an edge $`xy`$, if $`s(x)`$ misses $`y`$,
charge this edge to $`x`$. Use the symmetric rule for $`y`$ and
break ties. There are at most $`a`$ charges per vertex. These edges
have a $`(2a+1)`$-coloring by the average degree bound in each
induced subgraph.

An uncharged edge $`xy`$ has $`x`$ adjacent to $`s(y)`$ and
$`y`$ adjacent to $`s(x)`$. The two representatives are distinct
by triangle-freeness. Color also by a color of the representative
in $`G[S]`$. We only have to separate uncharged edges between
classes $`C_s,C_t`$ of **nonadjacent** representatives $`s,t`$.

Use separate palettes for classes of size at most $`2a`$ and
larger classes. Among the small ones, a vertex $`x\in C_s`$
sees at most $`a`$ relevant classes since their representatives
belong to $`N(x)\setminus N(s)`$. Thus $`2a^2+1`$ colors suffice.

For large classes join two representatives if some such uncharged
edge joins their classes. Fix $`s`$ and let $`d`$ be its degree
in this auxiliary graph. For each of the $`d`$ representatives
$`t`$, choose $`y_t\in C_t\cap N(s)`$ from the witnessing edge.
For each $`x\in C_s`$, at most $`a`$ of these $`y_t`$ miss $`x`$,
and at most $`a`$ of the $`t`$ meet $`x`$. Every remaining pair
$`(x,t)`$ has $`x\in N(y_t)\setminus N(t)`$, with at most $`a`$
such vertices for each $`t`$. Hence

```math
 d\,|C_s|\le 2a\,|C_s|+a d .
```

Since $`|C_s|\gt2a`$, this gives $`d\le4a`$ and a palette of
$`4a+1`$ colors on the large classes. Multiplying the three
color bounds proves the assertion. The count for large classes
is necessary because the exceptional representatives at two
vertices of one class can differ.
