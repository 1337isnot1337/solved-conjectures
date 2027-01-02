# A minimum three-flow counterexample contains two vertex-disjoint odd cycles

If a four-edge-connected graph without a nowhere-zero three-flow exists, choose a loopless multigraph $`G`$ of minimum order among all such examples, then of minimum size at that order. This simple quintic graph contains **two vertex-disjoint odd cycles**. The conclusion also holds if every nontrivial edge cut has size at least seven. [Choice of the minimum](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md).

More generally, **every four-vertex-connected simple regular graph of odd degree at least five with no two vertex-disjoint odd cycles is bipartite**. In degree five this gives a nowhere-zero three-flow by a perfect matching.

## From a vertex separator to an edge cut

Let $`D,Z,C`$ partition the vertices of a finite loopless graph, with $`D,C`$ nonempty and no edge from $`D`$ to $`C`$. Then there is some $`U\subseteq Z`$ for which

```math
 d(D\cup U)\le\sum_{z\in Z}\left\lfloor\frac{\deg(z)}{2}\right\rfloor .
```

Identify all of $`D`$ to one terminal and all of $`C`$ to another, discarding loops. Every simple path between the terminals passes through $`Z`$. Assign each path of an edge-disjoint family to the first vertex $`z\in Z`$ it visits. Each assigned path uses two distinct edges at $`z`$, giving the displayed upper bound on the family size. Edge max-flow/min-cut then supplies the claimed two-terminal cut. This argument allows arbitrary edges among separator vertices and arbitrary numbers of components in the interiors.

Now take the chosen minimum $`G`$ and $`|Z|\le3`$. Both $`D`$ and $`C`$ have at least three vertices, since each of their vertices has five distinct neighbors and can use at most three in $`Z`$. The displayed cut has size at most six, with both shores nontrivial. Four-edge connectivity and the [four- and five-cut theorem](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md) and [six-cut theorem](BIPARTITE-SIX-PORT-SHORES-AND-ODD-CYCLE-PACKING.md) imply an odd cycle on each shore. Thus **any proper vertex separation of order at most three already exhibits two disjoint odd cycles**. One lies in $`D\cup U`$ and the other in $`C\cup(Z\setminus U)`$. In particular, a bipartite induced subgraph on $`D\cup Z`$ cannot form one side of such a separation, however large its interior.

## Four-vertex-connected regular graphs

More generally, a four-vertex-connected simple regular graph of odd degree $`k\ge5`$ is either bipartite or contains two vertex-disjoint odd cycles. To prove this, assume there is no disjoint pair. Four-vertex connectivity implies the internal four-connectivity required by the Lovász classification proved by Kawarabayashi and Ozeki. The classification says that deleting a vertex or deleting the three edges of a triangle makes the graph bipartite, the graph has at most five vertices, or it has a projective-plane embedding with every face boundary even. [Kawarabayashi–Ozeki, Theorem 1](https://tgt.ynu.ac.jp/ozeki/2010KO.pdf#page=2).

If deleting $`v`$ gives bipartition $`A,B`$, counting its neighbors in each class gives

```math
 k(|A|-|B|)=d_A(v)-d_B(v),\qquad d_A(v)+d_B(v)=k.
```

The order of the original graph is even since $`k`$ is odd. Thus $`|A|-|B|`$ is odd and the two equalities force $`d_A(v)=k`$ or $`d_B(v)=k`$. Color $`v`$ opposite its neighbors to obtain a bipartition of the whole graph.

If deleting the edges of a triangle gives bipartition $`A,B`$, the restored triangle has either one or three monochromatic edges, all in one color class. The signed degree sum would give $`k(|A|-|B|)\in\{-6,-2,2,6\}`$, impossible for odd $`k\ge5`$. The order is at least $`k+1\ge6`$ by simplicity, excluding the small-order alternative.

For the embedding alternative, write $`n,m,f`$ for the numbers of vertices, edges, and complementary regions. Every even face boundary has length at least four in a simple graph of minimum degree five. A two-edge boundary walk would need parallel edges or an immediate reversal at a vertex of degree one. Counting edge sides gives $`4f\le2m`$. The projective plane has Euler characteristic one, hence $`1\le n-m+f`$. This inequality also covers noncellular embeddings, since each complementary surface with boundary has Euler characteristic at most one. It follows that $`m\le2n-2`$, whereas $`m=kn/2`$.

In the quintic case a bipartite graph has a perfect matching by Hall's theorem. Orient its matching from $`B`$ to $`A`$ and the other edges from $`A`$ to $`B`$. The divergences are $`+3`$ on $`A`$ and $`-3`$ on $`B`$, giving a nowhere-zero three-flow. Thus the four-vertex-connected minimum must contain the disjoint pair as well. The packing theorem leaves open the orders of counterexamples containing such a pair.
