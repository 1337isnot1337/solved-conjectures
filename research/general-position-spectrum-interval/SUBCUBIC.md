# Full spectra for traceable triangle-free graphs of maximum degree three

Write $`G`$ for a finite simple graph of order at least two and $`c(G)`$ for the largest order of an induced comparability subgraph. This is the maximum general position number over orientations. In a triangle-free graph a transitive orientation is exactly one with no directed two-edge path. Therefore in this case $`c(G)`$ is the largest order of an induced bipartite subgraph.

**Theorem.** Every triangle-free graph $`G`$ of maximum degree at most three with a Hamilton path has spectrum $`[2,c(G)]`$.

More generally, in **any** graph with a Hamilton path, suppose a terminal segment $`S`$ induces a triangle-free graph of maximum degree at most three. Then every score in $`[2,c(G[S])]`$ occurs in $`G`$. The preceding path and its edges to $`S`$ are unrestricted. In particular, the full interval follows if $`c(G[S])\ge c(G)-2`$. For a noncomplete graph with a Hamilton path this uses the [score just below the maximum](BRIDGE.md), since such a graph has an induced three-vertex path. For a complete graph the [comparability suffix theorem](COMPARABILITY.md) applies.

This partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) includes a finite search. It allows five-cycles and imposes no bound on the number of vertices needed to meet every odd cycle.

## Reduction to a leaf

Suppose some $`t\in[2,c(G[S])]`$ is missing. As in the [triangle-free argument](TRIANGLE-FREE.md), take the shortest suffix inducing $`H`$ with $`c(H)=t`$. It lies within $`S`$. Write $`h=|V(H)|`$ and let $`x`$ be the first vertex of the suffix. By minimality $`c(H-x)=t-1`$. The [small-score computation](TRIANGLE-FREE.md#enumeration) gives $`t\ge9`$ and $`h\ge12`$. Here that computation applies to the suffix itself. Its enumeration and Hamilton-order bound concern only subgraphs of the suffix. The preceding path is oriented as a geodesic with its cut directed into the suffix, so the sink test is unchanged even in the presence of earlier triangles. The [scores through five](FIVE-CYCLE.md) already hold for arbitrary traceable graphs.

The [missing-score argument](BRIDGE.md#using-a-missing-score) requires that in **every** linear order of $`H`$ some $`t-1`$ vertices induce a transitive orientation when edges point forward. Since $`H`$ is triangle-free, transitivity here means absence of a directed two-edge path. This requirement therefore persists upon deleting arbitrary edges.

Delete all chords incident to $`x`$, keeping the Hamilton path. Call the resulting graph $`J`$. The new leaf $`x`$ can always be restored to an induced bipartite subgraph of $`J-x=H-x`$, so

```math
c(J)=1+c(H-x)=t.
```

Thus in every order of $`J`$ there must be a forward transitive subset of size $`c(J)-1`$. In particular $`J`$ has no two three-vertex paths at distance at least three. Otherwise the [order losing two vertices](SEPARATED.md#an-order-losing-two-vertices) rules out such a subset.

It suffices to exclude all such graphs $`J`$ of maximum degree at most three, with a Hamilton path starting at a leaf. The additional computation in [check_subcubic.cpp](check_subcubic.cpp) has no graph-order cutoff in its conclusion.

## Why at most twenty vertices remain

Label the Hamilton path of $`J`$ by $`0,\ldots,h-1`$, starting at its leaf. Put $`P=\{0,1,2\}`$. Let $`B`$ consist of the vertices within distance two of $`P`$. It contains the first five labels. Beyond these, a path of length at most two from $`P`$ can reach only the following vertices.

* At most one additional neighbour of 3.
* At most two endpoints of chords from 1 or 2, together with their neighbours.

An internal endpoint of such a chord contributes at most the three consecutive labels centred there. Its chord already uses its third edge. If a chord goes to the last vertex, that endpoint contributes the final two labels and at most one more vertex. Thus $`|B|\le 5+1+3+3=12`$.

These pieces form at most four intervals of path labels including the initial interval. If a chord hits the last vertex we allow five intervals, but then both ends belong to $`B`$. In either case the complement of $`B`$ has at most four runs of consecutive labels. A run of length three or more would contain a three-vertex path at distance at least three from $`P`$. Hence $`h\le12+4\cdot2=20`$.

## Search for mandatory edges

Start with the stated path edges. At each node a new edge is available if it is not forbidden by earlier decisions, both endpoints have degree to spare, and it gives neither a loop, a duplicate edge nor a triangle. The degree limits are one at zero and three elsewhere.

Consider two three-vertex paths with vertex sets $`P,Q`$ inside the labelled path vertices. They may use chords. If their current closed neighbourhoods $`N[P],N[Q]`$ are disjoint, any admissible completion needs at least one edge from the following list.

* An available edge joining $`P`$ to $`N[Q]`$ or $`Q`$ to $`N[P]`$.
* An available edge joining $`P`$ to a vertex $`w`$ outside both closed neighbourhoods, where $`w`$ has at least two unused degree slots and also has an available edge to $`Q`$.

Indeed any link of length one, or of length two using an existing edge, is covered by the first item. A new common neighbour of $`P,Q`$ outside both closed neighbourhoods needs two new edges. The second item lists the first of these. If a link uses two new edges through a vertex already in one closed neighbourhood, its other edge is covered by the first item.

Choose a pair with the fewest listed edges. An empty list closes the branch. Otherwise branch on the **first** listed edge included in the completion, adding that edge and forbidding all earlier choices in the list. Every admissible completion follows one of these branches.

If no such pair remains, test the current graph. Also continue with all strict supersets, using the first additional available edge to partition the branches. This is necessary since new edges can create new triples as well as shorten distances.

## Testing the surviving orders

For each graph tested, let $`f`$ be the largest order of a forward transitive subset in Hamilton order. A candidate subset cannot contain three consecutive positions. The exact test is that no selected vertex has both an earlier and a later selected neighbour. Since $`t-1\ge8`$, discard the case if $`f<8`$.

Deleting the leaf $`x`$ reduces the capacity by exactly one, since it can always be restored to a bipartite set. If $`J-x`$ has a bipartite set of size $`f+1`$, then $`t-1=c(J-x)>f`$ and the Hamilton order already gives the required contradiction. Otherwise compute $`c(J-x)`$ by testing subsets in decreasing sizes starting at $`f`$, stopping if the answer is below eight. For each remaining graph try orders obtained from Hamilton order by one or two transpositions. Every such graph has an order excluding all forward transitive subsets of size $`c(J-x)`$. This last test can restrict attention to bipartite subsets of that size. Thus no case survives, proving the theorem.

## Reproduction

Run the prerequisite computation described in [the triangle-free result](TRIANGLE-FREE.md#reproduction). From this directory run the additional check with a C++20 compiler.

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -pedantic check_subcubic.cpp -o "$work/check_subcubic"
"$work/check_subcubic"
```

Across 121,077 search nodes, the checker tests 50,274 ordered graphs with no separated paths. Only 63 require another order, and five require a second transposition.

```text
path nodes tested reordered twice
12 5779 4919 10 5
13 12752 9522 29 0
14 22229 13620 20 0
15 28135 13008 0 0
16 25053 7149 4 0
17 15960 1852 0 0
18 7363 162 0 0
19 2719 37 0 0
20 1087 5 0 0
```

An independent enumeration by path endpoints reproduced the 50,274 labelled graphs and the counts requiring one or two swaps. All 63 new orders and every single swap in the five two-swap cases were checked separately. Both this enumeration and the prerequisite small-score computation are computer-assisted proofs.
