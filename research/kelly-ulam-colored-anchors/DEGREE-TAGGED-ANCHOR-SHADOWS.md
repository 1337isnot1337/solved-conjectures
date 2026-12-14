# Kelly–Ulam: reconstructing graphs with degree-distinguished repeated anchor shadows

**Status:** proved a sufficient ordinary-deck reconstruction criterion. This is a restricted step in the anchor campaign, not a resolution for all graphs with three degree values or for Kelly–Ulam. Direct written audit, no independent review, formal certification, or priority claim.

## 1. Name vertices by shadow and original degree

Suppose $G$ has at most three distinct degree values and contains an induced graph $A$ occurring on exactly one vertex set and having trivial automorphism group. Assume there are at least three vertices outside $A$, so extensions of $A$ by one or two vertices are proper induced subgraphs. A shadow $P$ is the precise neighborhood in $A$ of an outside vertex, identified on a fixed copy of the asymmetric anchor. Assume every pair $(P,d)$ of a shadow and original degree occurs at most once outside $A$. This allows repeated shadows.

The anchor and uniqueness can be verified by proper induced-subgraph counting. Every larger induced card containing $A$ contains its unique copy, and identification of that copy with the fixed anchor is canonical by asymmetry. From the [all-level degree-tag theorem](THREE-DEGREE-ALL-LEVEL-TAGS.md), for each exact card type the ordinary deck gives the original degree multiset of its survivors: subtract the omitted multiset from the parent degree multiset. The unique anchor supplies its one original degree multiset. For an anchor extension by one or two vertices, subtract this common anchor multiset to get the original degree multiset of the extension vertices alone. It matters that occurrences and their tags are retained jointly in that theorem; pooling original degrees across different card types would not suffice.

In particular the one-vertex extensions name exactly the outside vertices $u_{P,d}$. Their incident edges to $A$ are already known. The two-vertex extensions give the edge bit jointly with the two shadows and the unordered pair of original degrees. If the shadows coincide, this identifies the pair of names. The same is true if their degrees coincide. For distinct shadows $P,Q$ and distinct degrees $d,e$, there are at most two candidates for pairing shadows and degrees:
$$
 \{u_{P,d},u_{Q,e}\},\qquad \{u_{P,e},u_{Q,d}\}.
$$
If only one exists, its bit is known. If both exist, the two-vertex extension data give the sum of their edge bits; both bits are forced when that sum is zero or two. Otherwise exactly one of the two edges is present. Call this an ambiguous block, indexed by the unordered shadow pair and degree pair. These blocks use disjoint sets of outside edges.

## 2. Exact residual-degree equations

Subtract from each known original degree its incidences to the anchor and all forced outside-edge incidences. In an ambiguous block fix orders $P<Q$ and $d<e$; use binary variable $x$ for the choice of edge $u_{P,d}u_{Q,e}$, with the opposite edge then having bit $1-x$. Relative to choosing all opposite edges, the residual degree contribution of this variable is the column
$$
 (\mathbf e_P-\mathbf e_Q)\otimes(\mathbf e_d-\mathbf e_e).
$$
Rows for missing names $(P,d)$ can be omitted, as no ambiguous block can involve one. Thus all deck-compatible completions lie in an explicit system $Mx=b$ with one binary variable per ambiguous block. Conversely each binary solution preserves the anchor, every degree, and all tagged one- and two-vertex extensions of the anchor. This last statement is not equivalence to full deck equality: larger proper cards can impose more constraints.

**Reconstruction criterion.** If the system has a unique binary solution, the graph is reconstructible from its ordinary deck. It suffices that its columns be independent over the rationals. If multiple solutions can all be shown isomorphic as complete graphs, this also suffices, but uniqueness is the simple test used here. An equal-deck competitor must exhibit the recognized unique anchor and the same shadow-degree names, so it belongs to this system regardless of whether it was initially presented with an anchor.

## 3. Two usable structural cases

**Two original degrees.** There is only one degree pair. In a graph whose vertices are the shadows and whose edges are the ambiguous blocks, orient each edge toward the shadow contributing the larger-degree endpoint (away from the shadow contributing the smaller-degree endpoint). The observed residual degrees prescribe the outdegrees. Every feasible orientation automatically satisfies the large-degree rows if the original data are consistent: at each shadow that contribution is its ambiguity-graph degree minus its outdegree. Thus feasible completions are exactly the prescribed-outdegree orientations. This remains valid at shadows with just one degree because such shadows have no ambiguous block.

If one feasible orientation has no directed cycle, it is unique. In fact any other feasible orientation would differ on a nonempty set of edges whose orientations in the first solution are balanced at each vertex (equal indegree and outdegree), so that set contains a directed cycle. Conversely reversing a directed cycle preserves all outdegrees and yields another feasible completion of these constraints. In particular any forest of ambiguous shadows certifies ordinary reconstruction. A directed cycle is an obstruction for the pair-extension and degree constraints, not a claim that the two full ordinary decks coincide.

**Three original degrees.** Suppose the simple graph on shadows obtained by retaining each ambiguous shadow pair once is a forest, and for each retained pair there are at most two ambiguous degree pairs. Then the columns are independent. In a linear dependence, choose a leaf shadow of that simple graph. Its row block isolates the columns for its unique neighboring shadow, leaving a combination of at most two distinct degree-difference vectors. Any two such vectors in the three-degree space are independent. Therefore the associated coefficients vanish. Remove that shadow pair and repeat. This covers some shadow pairs with all three degrees represented on both sides, provided one of the three swaps is not ambiguous. More generally the displayed tensor matrix gives a direct certificate without the forest hypothesis.

As a special simple consequence in either case, if just one shadow is repeated, no ambiguous block is possible and all outside edges are immediately recovered. Classical distinct-shadow reconstruction would not apply to that pattern directly. The binary and tensor criteria also permit many repeated shadows; no lower bound on the difference between distinct original degrees is needed.

## Prior work and audit

The unique subgraph anchor and shadow approach is due to [Farhadian](https://arxiv.org/abs/1611.01609) (see also [*A Simple Explanation for the Reconstruction of Graphs*](https://arxiv.org/abs/1704.01454)). [Semi-Random Graphs, Robust Asymmetry, and Reconstruction](https://doi.org/10.4230/LIPIcs.ITCS.2026.12) uses uniqueness and asymmetry of induced anchors in a probabilistic setting. The earlier anchor results in this repository use actual colored neighborhood decks when anchors are recognizable on the relevant cards. The step here uses the all-level omitted-degree multiset invariant on exact anchor extensions, then resolves lost degree-to-shadow matching by residual degree equations rather than presupposing inherited color labels on those cards. Exact priority remains uncertain. Direct audit checked existence and uniqueness of the anchor copy in extensions, cancellation of the anchor degree multiset, the two competing edge slots for each ambiguity block, the sign of the tensor column, and the distinction between an orientation trade and true deck equality.
