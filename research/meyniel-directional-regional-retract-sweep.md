# Meyniel's conjecture: powered pursuit with one-way regional retractions

2026-12-27 research checkpoint. Self-audited, not independently reviewed. This is a family bound on ordinary cop number, not a universal square-root result. No priority claim.

The [global retract-cover sweep](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8120981866) assumes retractions from the entire host onto each region used as a guard. In a rooted search the robber's remaining region shrinks. The following result only requires a retraction from that remaining region, and tolerates shortcuts outside it.

## Regional sweep theorem

Let \(H\) be connected, let \(p\ge1\), and take a finite rooted tree of vertex sets \(U_t\) with a nonempty guard set \(R_t\subseteq U_t\) at each node. Assume:

1. \(U_{\mathrm{root}}=V(H)\), and child scopes are contained in parent scopes.
2. Every edge with one endpoint in \(U_t\) and one outside has its inside endpoint in \(R_t\).
3. Every component of \(H[U_t-R_t]\) lies entirely in at least one child scope.
4. There is a retraction \(\rho_t:H[U_t]\to H[R_t]\) (adjacent vertices may map to the same vertex).

Let \(k_t=c((H[R_t])^p)\), computed by powering the intrinsic guard graph, not by taking the induced subgraph of \(H^p\). Then
\[
k_{\mathrm{root}}\le c(H^p)\le
\max\{k_{\mathrm{root}},\,1+\max_{t\ne\mathrm{root}}k_t\},
\]
where the second term is omitted if the hierarchy has only the root.

**Regional shadow audit.** Suppose at the end of a cop turn the robber is at \(x\in U_t\) and a cop occupies \(\rho_t(x)\). On a robber reply to \(y\), if a base route of length at most \(p\) to \(y\) touches \(R_t\) before leaving \(U_t\), the cop can move to \(y\) and capture next turn: project the route prefix up to its first guard vertex and then append the original suffix. The prefix lies in \(H[U_t]\), so the local retraction suffices. Every route that exits \(U_t\) must touch \(R_t\) beforehand by condition 2. Likewise a route that stays inside but changes components of \(H[U_t-R_t]\) must touch \(R_t\). Unless next-turn capture is available, the robber remains in its old component and a path witnessing the move exists wholly inside that component. The shadow can update by projecting such a route. This argument requires only endpoint observations.

**Sweep.** At the root use \(k_{\mathrm{root}}\) cops in the intrinsic powered guard graph to capture the projected robber. This is a legal simulation since the root scope is the full graph. If only the projection is caught, retain that capturing cop as the root shadow and release the others. It confines the robber to a component inside some child scope \(U_u\). Keep the parent shadow while \(k_u\) free cops relocate to winning starts in \((H[R_u])^p\) and simulate against \(\rho_u\) of the current robber. Any reply not already giving the parent shadow a capture has a length-\(\le p\) route in the parent component, hence in \(U_u\), making the simulation valid even if there are shorter routes outside the child scope. A projected coincidence right after a robber move can be made into a new shadow by holding the capturing position on the following cop turn. After acquiring the child shadow, release the old one: the new regional shadow prevents escape from \(U_u\) and controls the next descent. A leaf has no residual component by condition 3, so the process terminates. The root retraction extends to a retraction of powers and gives the lower bound.

## Two realizations of the hypotheses

* For a rooted tree decomposition of the base host, take \(R_t\) to be the bag and \(U_t\) the union of bags below and including \(t\). Running intersection gives condition 2 (an inside vertex of a crossing edge occurs also outside the subtree) and condition 3 (distinct child branches can share vertices or attach only via the parent bag). Thus it suffices for each bag to be a retract of its own subtree-induced host, not of the whole graph.
* In a partition into connected induced layers whose contact graph is a tree, take \(R_t\) as one layer and \(U_t\) as its descendant layers. For an oriented child-to-parent edge \(i\to j\), it suffices to have a graph map \(f_{ij}:H[R_i]\to H[R_j]\) such that for every interlayer edge \(xy\), with \(x\) in \(i\) and \(y\) in \(j\), the vertices \(f_{ij}(x)\) and \(y\) are equal or adjacent in \(R_j\). Compose the maps toward an ancestor to get its regional retraction: an edge inside a layer is respected all the way, and a cross edge becomes compatible at the first map joining its two sides, after which both endpoints follow the same maps. Conversely, a regional retraction for each layer, restricted to each immediate child, supplies precisely those one-way maps. Two-way maps are not needed.

For a tree of layers whose available directions are already known, this also supplies a root test. An incidence edge with neither direction possible rules out every root. If only \(i\to j\) is possible, the root must be on the \(j\)-side of that edge. Intersect these side constraints; they describe all admissible roots, not just a necessary condition. In particular a uniquely most expensive layer that is an admissible root gives exact cop number without the overhead, even when a cheaper layer is not a global retract.

## Strict example at every powered exponent

Fix \(p\ge1\), take root layer \(G=C_{2p+2}\), and attach a disjoint path on \(p+3\) vertices, making every vertex of the path adjacent to the same chosen root vertex \(s\). The child collapses to \(s\) for the root retraction, and the child itself trivially retracts in its own scope. The root power is a complete graph minus a perfect matching and has cop number two (a robber can stay at one cop's unique nonneighbor, while two distinct cops dominate). The child power is cop-win by successive endpoint folds. Thus the host power has exactly two cops by the regional theorem.

The child is not a retract of the whole base graph: its endpoints are at distance \(p+2>2\) inside it but at distance two in the host via \(s\), impossible under a retraction. For \(p\ge2\), in the host power the path endpoints are already adjacent, but in the intrinsic child power they are not. This explicitly separates the regional setting from the earlier global retract-cover bound. The example does not assert any lower bound on how many cops are needed to guard that child if a different strategy is allowed.

## Prior art and scope

[Bonato–Clarke–Finbow–Fitzpatrick–Messinger](https://arxiv.org/pdf/1308.2839) give retract guards and tree-decomposition handoffs in ordinary pursuit; those methods are prior art. The refinement here is that the retraction domain can shrink with the search region while retaining transit control under powered moves. Targeted searches for rooted or one-sided retract decompositions did not establish priority. [Erde v2](https://arxiv.org/html/2611.36721v2) concerns weak Meyniel. No claim is made that arbitrary graphs admit a favorable regional hierarchy.
