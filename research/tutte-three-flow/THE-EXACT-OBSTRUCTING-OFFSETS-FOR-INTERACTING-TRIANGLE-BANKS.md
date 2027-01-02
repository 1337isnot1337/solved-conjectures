# The exact obstructing offsets for interacting triangle banks

At each vertex $`v`$ of a finite connected loopless multigraph $`J`$, fix an offset $`b_v`$ in $`\mathbb F_3`$. Fix a nonzero coefficient $`a_{ve}`$ at each edge end. Seek signs $`x_e\in\{1,-1\}`$ such that every sum $`b_v+\sum_{e\ni v}a_{ve}x_e`$ is nonzero. A positive cycle, with edge signs $`a_{ue}a_{ve}`$, admits every offset by the cycle closing argument. Otherwise $`J`$ is a cactus, since the three cycle products of a theta multiply to one. [Signed incidence theorem and cactus algorithm](A-THETA-SUBGRAPH-LIFTS-MATCHED-CIRCUIT-CURRENTS.md#2-a-positive-theorem-for-signed-incidence-sums)

**If every cycle is negative, the exact number of obstructing offsets is two to the number of bridges.** Orient each bridge arbitrarily from $`u`$ to $`v`$, and let $`\mathbf{e}_u`$ denote the corresponding coordinate vector. The entire set of obstructing offsets is

```math
 \left\{\sum_{e=uv\ \mathrm{bridge}}\epsilon_e
 (a_{ue}\mathbf{e}_u-a_{ve}\mathbf{e}_v)
 \ :\ \epsilon_e\in\{1,-1\}\right\}.
```

Peel a leaf block at its attachment. On a leaf bridge an offset zero at the leaf leaves both signs available. The bridge can therefore be the last free sign after solving a spanning tree toward the attachment. A nonzero leaf offset forces $`a_{ue}x_e=b_u`$. Removing the leaf adds $`a_{ve}x_e`$ to the parent offset. Undoing this substitution adds exactly the displayed bridge column, signed by $`x_e`$.

On a negative leaf cycle with all nonattachment offsets zero, the two incidence contributions at each nonattachment site must agree. Propagation gives opposite contributions at the attachment. The cycle therefore adds zero regardless of which initial sign is used. If a nonattachment offset is nonzero, that site's allowed binary relation contains three of the four sign pairs. Every other site admits a bijection between its incoming and outgoing signs. Composing these bijections with the three pairs yields at least three possible pairs at the attachment and hence at least two distinct ternary totals. Solve a spanning tree of the remainder towards the attachment, then select a total which keeps the attachment nonzero. The argument includes a two-edge cycle. Pruning ends at a singleton, whose only obstructing offset is zero. This proves the formula. The bridge columns are independent by leaf elimination in the forest consisting of the bridges and all vertices, so all the displayed sign choices give different offsets.

There is an equivalent cut test. Within each component of this forest choose signs $`w_v`$ with $`w_u a_{ue}=w_v a_{ve}`$ on each bridge. After multiplying row $`v`$ by $`w_v`$ the bridge columns become signed ordinary incidence columns. Thus failure requires and suffices that **the weighted offset sum vanishes on every tree and is nonzero on either side of every edge within its tree**. The side sums determine the unique coefficients. Isolated forest vertices are included. In particular, having just one fixed nonzero input to one tree guarantees a solution, regardless of all inputs to the other trees. Direct enumeration of 35,877 coefficient and offset combinations in eight signed-graph fixtures finds all 153 predicted failures. [Direct signing replay](verify_signed_bridge_offset_obstructions.py)

## A three-flow with one-sided wire pairs

Consider a simple four-clique-free quintic graph partitioned into diamonds. Pair its exterior wires between the same banks, with distinct owners at each end. Use opposite currents on each pair. Its variable contributes to the proper-colour moment at an end exactly when the owners there have different colours. Form $`J`$ from pairs active at both ends. A pair active at just one end supplies a signed input to its receiving bank and has a silent donor. [Physical diamond repairs and the forest transversal](A-THREE-FLOW-ACROSS-INTERACTING-TRIANGLE-BANKS-WITH-PAIRED-WIRES.md#all-simple-four-clique-free-diamond-networks-with-homogeneous-pairs)

For the components receiving no input use the preceding physical construction. A positive cycle or a bridge gives nonzero moments throughout. A chain of negative doubled edges in the remaining bridgeless cactus case can be repaired for every fixed prescription on its ear pairs. In each other such cactus choose one degree-two root so that the pairs silent at both ends between chosen roots induce a forest. Such a choice exists by the same forest-transversal theorem: the root parts have at least three candidates, and each candidate has at most three incident silent pairs, including any pairs silent only at that end.

**The original graph has a three-flow if for every component receiving inputs at least one of the following conditions holds.**

- It has a positive cycle.
- Some incoming pair's silent donor is outside the chosen roots.
- A tree of its bridge-only forest receives exactly one input, counted among all the one-sided pairs incident to its vertices.

Fix initial signs, reserving one free incoming variable for each component using the second condition. Repair the chosen roots in forest order. Each root has three ear dipoles. At most one joins an earlier root, so two remain available to cancel one face coordinate. Changes to the signs of one-sided pairs here only affect moments at input receivers, to be processed later. No reserved input is incident to a chosen root at its donor. Nonroot sites in the no-input components retain their nonzero moments.

Now treat each receiving component. Its positive cycle accepts every fixed offset. A reserved input serves as a free half-edge and completes the usual rooted spanning-tree solution. Under the third condition, the single input on the indicated tree has nonzero weighted sum for either of its signs, so the cut test gives nonzero moments everywhere. Finally solve the doubled chains for their final ear signs and fill all triangle banks. Twice-active variables of different components are disjoint, and changing a reserved input has no effect on the donor moment. This supplies a physical flow on every original edge.

In particular the number of components receiving one input is arbitrary, and these components require no restriction on their donors. For a bridgeless receiving component, a single bank receiving exactly one input suffices even when arbitrarily many inputs reach other banks in that component.
