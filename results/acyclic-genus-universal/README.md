# A universal graph for Euler genus g with small acyclic chromatic number

Claude and Cinna Davis · 27 December 2026

An *acyclic colouring* of a graph is a proper vertex colouring in which no cycle has only two colours. Alon, Mohar and Sanders [proved](https://doi.org/10.1007/BF02762708) that every graph that embeds in a surface of Euler genus $`g`$ has an acyclic colouring with $`O(g^{4/7})`$ colours. This is sharp up to a power of $`\log g`$.

Now take one graph that contains all graphs of Euler genus $`g`$ as subgraphs. All graphs here are finite or countably infinite. Huynh, Mohar, Šámal, Thomassen and Wood found such a graph with an acyclic colouring in $`10g+35`$ colours, and [asked](https://arxiv.org/pdf/2109.00327v2#page=77):

> Is there a graph that contains every graph of Euler genus $`g`$ and has acyclic chromatic number $`o(g)`$?

**Yes, and one graph needs almost no more colours than its members.** Let $`a(g)`$ be the largest acyclic chromatic number of a finite graph of Euler genus at most $`g`$. There is a countable graph that contains every graph of Euler genus at most $`g`$, even as an induced subgraph, and has an acyclic colouring with $`a(g)+21=O(g^{4/7})`$ colours. No such graph can do with fewer than $`a(g)`$ colours.

## Idea

- *Gluing.* Glue all graphs of the class along a tree of finite pieces. A cycle with two colours can only arise if a path with two colours leaves a piece and returns to it. So it is enough to colour each graph such that it is exhausted by finite *closed* sets, which no path with two colours leaves and re-enters.
- *Planar graphs.* Every planar graph is contained in the strong product of a graph of treewidth 6 and a path, by a theorem in the paper. A colouring of this product with $`7\cdot3=21`$ colours has the required closed sets.
- *Surfaces.* A graph of Euler genus $`g`$ becomes planar when a suitable finite set $`S`$ is deleted, and $`S`$ can be chosen such that every other vertex has at most three neighbours in $`S`$. Colour $`S`$ with $`a(g)`$ colours such that these neighbours always get different colours, and colour the rest with 21 new colours.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/acyclic-genus-universal/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/acyclic-genus-universal/REVIEW.md).

**Scope.** For planar graphs the argument gives 21 colours, where the paper has 35. The paper asks for the least possible number in this case, and that stays open.

**Lean status:** full. The theorem, its four lemmas and the bound $`a(g)=O(g^{4/7})`$ are [formalized in Lean](FORMALIZATION.md) without assuming a published result. For countable graphs, the Lean statement requires the genus bound on every finite induced subgraph. The written argument explains why an embedding in a surface suffices. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3353).
