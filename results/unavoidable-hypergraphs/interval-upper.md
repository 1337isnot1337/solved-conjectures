# Bounding an unavoidable pattern by its ordered edges

Use the [interval notation](interval.md) and assume $`r\ge7`$. Fix any unavoidable H and discard isolated vertices. It occurs in every n-vertex host with **at least** e edges by trimming. All constants below may depend on r.

## An order with bounded backward degree

The graph G of pairs lying in edges of H has bounded degeneracy. To prove this, take a random graph on n points with edge probability $`n^{-c}`$, where $`c=1/(2\binom r2)`$. Its r-cliques form a host with expected size $`\asymp n^{r-1/2}`$. The variance divided by the squared mean is
```math
 O\left(\sum_{j=2}^r n^{-j+c\binom j2}\right)=o(1)
```
by counting pairs of cliques by their intersection. Thus the random graph contains G with probability tending to one, uniformly in H. Any fixed subgraph of G with v vertices and m edges occurs with probability at most $`n^{v-cm}`$, by counting injections. Since $`1/c`$ is integral, even a single subgraph with $`cm>v`$ would contradict this. All subgraphs consequently have average degree at most $`2/c`$.

Delete vertices of degree at most $`2/c`$ and reverse the deletion order. Each vertex has boundedly many earlier neighbours, so is the last vertex of boundedly many edges of H. Moving one prescribed vertex to the front adds at most one earlier neighbour per vertex.

## Local bounds from polynomial blocks

For $`1\le j\le5`$, every fixed j-set belongs to $`O(K_j)`$ edges of H. Take a power of two B comparable to $`\eta n^{t_j}`$, rounding down, where $`\eta>0`$ is small in terms of r. In each of r disjoint vertex classes make B groups of size $`\lfloor n/(rB)\rfloor\asymp K_j`$. This works even at $`t_j=1`$. Label groups in each class by the field of order B. Choose r different field elements as evaluation points. For each polynomial of degree below j, take the complete r-partite block on the groups given by its values there.

Two different words agree on fewer than j coordinates. Edges of different blocks are disjoint as sets of edges. The host size
```math
 B^j\lfloor n/(rB)\rfloor^r\ge (2r)^{-r} n^r B^{j-r}
```
is at least e for small enough $`\eta`$. Any j vertices in one edge determine its block. Hence all H edges through the prescribed j-set use only $`O(K_j)`$ vertices, and their number is of the same order at most by the backward degree bound. This uses the polynomial construction also used in [the simultaneous decomposition examples](https://github.com/1337isnot1337/solved-conjectures/blob/5e71c92c387c8528ef74799471fb759c7780eb39/research/ulam-triple-decompositions/multiple/examples.md).

We may assume $`e\le\binom{n-1}{r-1}`$. Otherwise the [dense theorem](README.md) gives the required $`O(K_1)`$ bound since $`e\asymp n^{r-1}`$ and $`d/2>t_3-t_1`$ for large n. A full star now forces a common vertex of H. Put it first in the order above and write each H edge in increasing order. In particular $`|H|\ll K_1`$. Fixing the vertex in any position i gives boundedly many choices of its predecessors, so imposes the $`O(K_j)`$ bound for every $`j\le\min(i,5)`$.

If $`d/2\ge t_3-t_1`$ this suffices. Henceforth $`d/2\lt t_3-t_1`$. In particular $`d\lt1`$ with a fixed margin, since $`t_3-t_1=2\lambda/((r-3)(r-1))`$ and $`r\ge7`$.

## Three restrictions on pairs

For each of the graphs below, on $`o(n)`$ special vertices, form a host by taking every graph edge together with every choice of $`r-2`$ vertices outside the special set. Choose constants so the graph has at least $`C_r n^d`$ edges with $`C_r`$ large, giving enough host edges. In every embedding exactly two vertices of each H edge are special. Different graphs may give different embeddings, but the order in H stays fixed.

First use a matching of $`\lceil C_r n^d\rceil`$ pairs. If the common vertex is special, its mate is common too and the bound $`O(K_2)`$ suffices. Otherwise split H into boundedly many classes by the positions $`2\le i\lt j`$ of these two vertices. In each class the vertex in position i determines its mate in j. Therefore for every position $`h\ge i`$, fixing its vertex leaves boundedly many possibilities for the first j vertices if $`h\ge j`$ or $`j=i+1`$. More generally, fixing a position at least $`j-1`$ determines the first j vertices up to bounded choice by the same reasoning.

* For $`j\ge5`$ the matching itself gives $`O(n^d K_5)`$ edges, which is $`O(n^{d/2}K_3)`$ since $`t_5-t_3>t_3-t_1>d/2`$.
* For $`j=3`$ instead consider an embedding into the host from a clique on $`O(n^{d/2})`$ special vertices. Some position at least two is special in every edge. In this class any such vertex in its position leaves boundedly many choices for the first three. This gives $`O(n^{d/2}K_3)`$ edges.
* For $`j=4`$ the matching gives $`O(n^d K_4)`$. This is $`O(K_2)`$ if $`d\le t_4-t_2`$. Otherwise put $`u=(d+t_4-t_2)/2`$. Use a graph on $`O(n^u)`$ special vertices of maximum degree $`O(n^{d-u})`$ with enough edges, for instance disjoint complete bipartite graphs with both parts of size $`\lceil n^{d-u}\rceil`$, in number $`\lceil C_r n^{2u-d}\rceil`$. If the common vertex is special, the other special vertex is one of its neighbours, giving $`O(n^{d-u}K_2)`$ edges. Otherwise at least one special vertex has position at least three. In this class it determines the first four vertices up to bounded choice, giving $`O(n^u K_4)`$. Both bounds are
```math
 O\left(n^{d/2}\sqrt{K_2K_4}\right)=O(n^{d/2}K_3)
```
  since $`t_2+t_4\ge2t_3`$.

Summing the boundedly many classes proves the upper bound.
