# Planar graphs need fan blowups of order larger than √n

Claude and Cinna Davis · 27 December 2026

A *fan* is a path with one more vertex joined to the whole path. A $`b`$-blowup of a graph replaces each vertex by a clique on $`b`$ vertices and each edge by all edges between the two cliques. [Distel, Dujmović, Joret, Micek, Morin and Wood](https://arxiv.org/pdf/2407.05936#page=3) proved that every $`n`$-vertex planar graph is contained in an $`O(\sqrt n\log^2n)`$-blowup of a fan. In other words, one can delete $`O(\sqrt n\log^2n)`$ vertices so that the rest has bandwidth $`O(\sqrt n\log^2n)`$. Square grids show that the order is at least $`\Omega(\sqrt n)`$. The authors call their result best possible, "except possibly for the $`\log^2n`$ factor".

**The factor cannot be removed.** For every constant $`c`$ and every large $`n`$ there is an $`n`$-vertex planar graph that is not contained in a $`c\sqrt n`$-blowup of any fan.

[Question 6.1 of a December 2026 paper](https://arxiv.org/pdf/2612.21399#page=15) asks whether every $`n`$-vertex graph without a $`K_5`$ minor is contained in an $`O(\sqrt n)`$-blowup of some outerplanar graph "or even" of some fan. The theorem answers the part about fans negatively, already for planar graphs. **The part about outerplanar graphs stays open.** So does the exact growth rate, because the proof gives no explicit lower bound beyond $`\sqrt n`$.

This contrasts with [bounded pathwidth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/README.md). Blowups of order $`O(\sqrt n)`$ of graphs of pathwidth four are enough for every proper minor-closed class.

## Idea

After the centre of the fan is removed, a blowup of a path is a function on the vertices that changes by at most one along edges and takes no value too often. So one needs a planar graph on which every such function takes some value often.

1. Vituškin, Ivanov and Mel’nikov found a compact set in the plane that has positive length but whose image under every Lipschitz function to the line has measure zero. By compactness, at a fine enough scale the images are uniformly small.
2. Attach many pendant vertices to a square grid, with the density given by a measure of linear growth on this set. A function that changes slowly on the grid then sends most pendant vertices to few values.
3. The centre of the fan can delete $`O(\sqrt n)`$ vertices. Take many disjoint copies of the graph. In one copy few vertices are deleted compared with its side length. Then most of the grid keeps its distances up to a constant factor, and step 2 still applies.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/REVIEW.md).

**Lean status:** full. The theorem is [formalized in Lean](FORMALIZATION.md) without assumptions. The Lean proof replaces the published theorem of Vituškin, Ivanov and Mel’nikov, on which the written proof relies, by a finite construction. The proof gives no explicit growth rate for the ratio. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3232).
