# Induced cycles that retain every direct edge between branch vertices

Let $S$ be a finite connected simple graph with all degrees two or three and $b>0$ vertices of degree three, called branch vertices. Suppress the degree-two vertices to get a cubic multigraph $M$ on the branch vertices. A **short** edge of $M$ is an edge of $S$ between two branch vertices. A **long** edge represents a chain with at least one internal degree-two vertex. This includes a chain returning to its starting vertex. A loop counts twice toward degree.

Keep all $b$ vertices and just the long edges to form $L$. Count isolated vertices among its $c$ components.

**Criterion.** There is an induced union of cycles in $S$ containing every short edge if and only if every component of $L$ has even order. When this holds, such a union can cover at least $b/2+c$ branch vertices. In fact the maximum number covered subject to retaining all short edges is

```math
\frac{3b}{2}-\tau,
```

where $\tau$ is the minimum number of edges of $L$ giving odd degree at every branch vertex.

For the cubic graph $G$ constructed by the [exact completion](CUBIC-COMPLETION.md) of $S$, that note's identity subtracts $b/2$ from the unrestricted maximum branch coverage to give the gap above half the order. Thus the even-component condition implies

```math
c_{\rm ind}(G)\ge |V(G)|/2+c.
```

This treats a family of completions in [#933](https://github.com/1337isnot1337/solved-conjectures/issues/933). Failure of the criterion only rules out retaining all short edges. The [general cubic conjecture](https://arxiv.org/pdf/1406.0606#page=15) remains open here.

## Passing between cycles and edge sets

An induced union of cycles using an internal vertex of any chain must use that entire chain, since each internal vertex needs both neighbours. Mark the edges of $M$ used by the cycles. At a branch vertex the marked degree is two if covered and zero otherwise. If every short edge is marked, the unmarked edges form a spanning subgraph $D$ of $L$ with degrees one or three. The sum of the degrees of $D$ in each component of $L$ is even, so the component has even order.

Conversely, take any spanning subgraph $D$ of $L$ with odd degrees. Its complement in $M$ has degrees two or zero. Select every vertex on the chains of the complement, including their endpoints. Each omitted chain is long and all its internal vertices are absent. Hence no edge of an omitted chain joins two selected vertices. The induced graph is exactly the union of the retained chains and is 2-regular. It includes every short edge.

If $h$ vertices have degree three in $D$, then $2|E(D)|=b+2h$. The number covered is therefore $b-h=3b/2-|E(D)|$. Both directions of the correspondence give the formula for the constrained maximum.

## A forest suffices

Suppose every component of $L$ has even order. Root a spanning tree in each component. Put a parent edge in $D$ precisely when the child subtree has odd order. At a non-root, the subtree order is one plus the sum of the child subtree orders. Thus the parent edge and the selected child edges together have odd degree there. At each root the same sum is odd because the whole tree has even order. This constructs $D$ with at most $b-c$ edges, proving the lower bound.

The bound is sharp even without requiring the short edges. In $K_4$ subdivide each of the three edges at one vertex once. Here $b=4$ and $L$ is a star. The unsubdivided triangle covers three branch vertices. Selecting all four would give the three triangle vertices their full degree in the triangle, preventing the centre from having any selected neighbour.

## Reproduction

Run `python3 -I -B research/henning-joos-lowenstein-sasse-induced-cycles/check_long_edges.py` from the repository root. The [checker](check_long_edges.py) tries every choice of edges to subdivide once in every labelled simple cubic graph on four and six vertices. It compares direct enumeration of induced vertex sets retaining the short edges with the parity criterion and the exact maximum. It also checks the degrees and coverage from the forest construction.

Of 35,904 cases, 17,061 satisfy the criterion. In 937 of these the constrained maximum is exactly $b/2+c$. Separate checks cover loops and parallel edges after suppression and the unrestricted star example. These are finite checks of a written proof.
