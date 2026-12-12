# Strong colorings and a growing number of unrestricted types

This gives a sufficient condition for [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5). A type is a collection of edges of size at least two with no pair meeting in exactly one vertex. A proper coloring forbids monochromatic edges. A matching supports a type if every edge of the type contains one of its pairs.

**Theorem.** Let $k\ge 6$ be even and $r\ge 1$ with $2^r\le k$. In a union of $k$ types, suppose each of some $k-r$ types has a supporting matching. Then the hypergraph admits a proper $k$-coloring.

There is no bound on the sizes, numbers of edges or component orders of the other $r$ types. This permits three fully unrestricted types starting at $k=8$, four at $k=16$ and so on. The [earlier two-type argument](two-unrestricted.md) used an elimination of almost complete graphs. Here a separate coloring lemma suffices after its sliding argument.

## Strong coloring lemma

Suppose vertices are divided into blocks of size at most $b$ and the edges are covered by $r$ types. If $b\ge 2^r$, there is a proper $b$-coloring with distinct colors within every block.

Pad blocks to size $b$ with isolated vertices. For $r=0$ there are no edges and distinct colors can be assigned in each block. Suppose $r>0$. First take $b=2^r$. Split each block into arbitrary pairs. The first type together with the matching of pairs has a bipartite one-intersection graph. By [Blázsik and Lemons, Theorem 1.4](https://arxiv.org/pdf/2406.12118v1#page=2) it has a proper two-coloring. In the edgeless one-intersection case the same conclusion follows by greedy coloring. Each block splits in half. On each side discard the first type and keep only edges entirely in that side. Apply the lemma recursively with $r-1$ and separate palettes, starting at $r=0$ with one color. Edges crossing the split are already proper. This proves the power-of-two case.

If $b>2^r$, take $2^r$ positions in each block. Apply the case just proved to the induced hypergraph there. One color gives an independent transversal, a set containing exactly one vertex per block and no edge. Give it its own color and remove it. Induction on $b$ finishes. In particular $b$ need not be divisible by $2^r$.

## Applying the lemma

Replace the specified types by their supporting matchings and remove repeated edges, keeping just one type for each. Coloring the resulting hypergraph suffices because every replaced edge contains a matched pair. Suppose a counterexample with $q=k-r$ matchings and $r$ other types exists, and take one with fewest vertices. All vertices can serve as the single uncolored vertex of a proper partial coloring. Indeed, deleting the vertex together with every incident edge preserves the covering hypothesis. In the partial coloring each color is blocked by an edge whose remaining vertices have that color. Different colors have different blocking types since the corresponding edges meet just at that vertex. Thus each matching is perfect. Their union is a simple $q$-regular graph and $q\ge3$.

By the [pair-component and sliding argument](two-unrestricted.md#the-pair-components), each component of this graph is two-connected and has even order. To recall why, deleting a vertex in a component leaves exactly one odd component, into which all its perfect-matching partners must fall. Every component after deletion has such a neighbor. With the hole in the original component, slide along any pair. The pair blocks the moving color. Blockers for the other $k-1$ colors therefore use all the other types. Any blocker of the moving color must belong to the pair’s matching and contain the moving vertex, so the move is legal. By [Wilson's graph puzzle theorem, Theorem 2](https://dmf.unicatt.it/paolini/lincei/2019/wilson.pdf#page=4), returning the hole to its starting point allows at least the alternating group on the other positions. The degree excludes cycles and the parity excludes the seven-vertex exception.

Consequently the component has at most $k+1$ vertices. Otherwise two equal colors could be moved to adjacent positions away from the hole, adjusting parity on two unused positions. Even order reduces this bound to $k$. Now take the components as blocks. The strong coloring lemma for the other $r$ types gives a proper $k$-coloring which separates every pair in every matching. This is a contradiction.

## Scope and a lower bound for the method

A universal strong coloring lemma for $r$ types cannot have a threshold below $2r$. For $r\ge 2$ take the complete bipartite graph with $r$ points per side. The edges split into $r$ matchings by the cyclic differences of the indices in the two parts. Use the left side as the first $r$ entries of a block, and take the right side as the first $r$ entries of another. Fill those blocks to size $2r-1$ with new isolated points. Each side needs $r$ distinct colors and the two sets of colors are disjoint.

The strong coloring bound by itself leaves a gap for large $r$. The theorem resolves neither the unrestricted [even-color problem](https://github.com/1337isnot1337/solved-conjectures/issues/842) nor the sharp threshold question for blocks. This is a written argument with author checks only.
