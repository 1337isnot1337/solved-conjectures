# Vertex-connectivity retained after induced path removal in wide blow-ups

15 December 2026. A scoped complement to the [paired spanning-path result](https://github.com/1337isnot1337/solved-conjectures/pull/2518) in the [Chvátal research campaign #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). The retained invariant here is vertex-connectivity, not spanning Hamiltonicity. Written self-audit and bounded replay only, with no independent review, Lean verification, or priority claim.

## Connectivity retention in an inhomogeneous scaffold

Let X be the independent blow-up of a connected simple quotient J with at least two vertices, replacing v by an independent fibre of size b(v). From X, delete edges to obtain Y. For each fibre v, suppose every clone from any adjacent fibre has at most d(v) missing neighbors in fibre v. This is a bound into one named fibre, not on a clone's total missing degree. Now delete at most r(v) clones from each fibre of Y and call the result Y'. If b(v)−r(v)≥2d(v)+1 for every v, then
~~~math
\kappa(Y')\ge \theta\,\kappa(X)\ge\theta\,\kappa(Y),
\qquad
\theta=\min_v\frac{b(v)-r(v)-2d(v)}{b(v)}.
~~~
Use the convention that vertex-connectivity minimizes deletions that disconnect or leave at most one vertex, with value zero for disconnected graphs. The minima and assumptions are over all quotient fibres.

To prove the first inequality, take any residual vertex cut S of Y'. A fibre is called thin here if at most 2d(v) clones survive after both deletions. Let D be the set of thin fibres; the other fibres are thick. For v in D, the number of deleted clones charged to S in that fibre is at least b(v)−r(v)−2d(v)≥θ b(v). Thus deleting all original fibres on D from X costs at most |S|/θ.

If no thick clone survives, deleting D already deletes all of X. Otherwise look first at the subgraph on surviving thick clones. Each quotient edge between two thick fibres gives a connected join in this subgraph: any two clones on one side have a common neighbor on the other side because that side has more than twice its missing-neighbor bound. Every clone has a neighbor across each such thick interface. It follows that in each nonsingleton thick quotient component all surviving clones belong to one graph component; clones at a singleton thick quotient vertex are isolated. If the thick subgraph is disconnected, deleting D in X also disconnects it: restoring the sizes of thick fibres and their complete joins does not join distinct quotient components or join clones within an isolated quotient vertex.

If S leaves at most one vertex in Y' and the thick subgraph is nonempty and connected, it comes from a single fibre. After deleting D, the original scaffold then has only an independent set, which is either disconnected or has at most one vertex. This is again a permitted cut.

In the remaining case the thick subgraph is connected and some survivor belongs to a component of Y'−S disjoint from it. The fibre v of that survivor is thin and has no thick neighboring fibre in the quotient: if it had one, its clone would have an edge to a surviving member there because that fibre has more than d(w) surviving clones. Thus every neighboring fibre of v lies in D. Removing those neighboring fibres in X leaves an isolated clone at v and at least one vertex of a thick fibre. This is a separating cut of cost at most |S|/θ. The cases cover every S. The second inequality follows by adding edges to get X.

## Simultaneous induced path removals

For any p≥1 prescribed terminal pairs with all 2p terminals distinct, assume b(v)−2p≥2d(v)+1 in every fibre. There exist p vertex-disjoint induced paths in Y joining the prescribed pairs such that, after deleting every path vertex,
~~~math
\kappa\left(Y-\bigcup_{i=1}^{p}V(P_i)\right)
\ge \min_v\frac{b(v)-2p-2d(v)}{b(v)}\;\kappa(Y).
~~~
To construct the paths, reserve all terminals. In nonadjacent different fibres lift a shortest quotient path, choosing each new clone adjacent to its predecessor and, on the final internal step, to the last terminal. In adjacent fibres use the terminal edge when present, and otherwise alternate between the two fibres in three edges; the absent terminal edge is the only possible chord. In the same fibre use a common neighbor in a neighboring fibre. Each route uses at most two clones in any fibre. Immediately before any internal assignment there are at least b(v)−2p+1 free clones in that fibre, since the pending occurrence is included in the bound of 2p reserved or eventually assigned positions. At most 2d(v) fail the two adjacency conditions, even when the two assigned neighbors lie in different fibres. The chosen paths are induced by the quotient shortest-path property, the absence of intra-fibre edges, or the missing-terminal-edge check above. They avoid all other terminals and are pairwise disjoint. Apply the retention theorem with r(v)=2p. In the uniform exact case the retained factor is 1−2p/m. Taking p=1 gives a structured case of vertex deletion as in the Lovász problem, not a general solution or a claim about the separate edge-deletion theorem.

## Two calibrating examples

With no missing edges, the factor 1−2p/m is sharp for this statement. Use two quotient cliques meeting in a single vertex z, at least two private vertices per side, and uniform fibre size m≥2p+1. The scaffold has connectivity m: deleting z's fibre separates the shores, and fewer deletions leave a clone of z and a private clone, which ensure connectivity. Make all 2p terminals distinct clones of z. Every induced path between two such terminals has length exactly two, since their identical open neighborhoods make the penultimate vertex a chord neighbor of the start whenever the length is at least three. Each shore remains nonempty if it initially has more than p clones. The remaining z-fibre has m−2p clones, and deleting them separates the shores, proving equality with the stated lower bound.

The dependence on interface defects cannot generally be replaced by losing just d rather than 2d from the fibre width in this ratio. In a complete bipartite scaffold with each side of size 2d+1, choose two disjoint d-sets on each side. Remove the two crossed complete joins between the d-sets, leaving the remaining extra clone on each side adjacent to everything across. Every clone is missing at most d neighbors; deleting those two extra clones disconnects the remaining graph into two copies of the complete d-by-d bipartite graph. The scaffold connectivity is 2d+1, but vertex-connectivity after edge deletion is at most two. In particular a universal bound of 2d+1−d would fail for d≥2. This does not claim sharpness of the defect factor for each parameter.

## Attribution and distinction

For the undeleted, uniform product, see [Yang–Xu on lexicographic-product connectivity](https://combinatorialpress.com/article/ars/Volume%20111/volume-111-paper-1.pdf); the argument here allows unequal fibres and inhomogeneous missing joins. The multiple-path vertex-removal question is discussed by [Kawarabayashi–Ozeki](https://www.sciencedirect.com/science/article/pii/S0095895610000924), whose paths share terminals; [Kawarabayashi–Lee–Yu](https://cfc.nankai.edu.cn/_upload/article/files/51/85/f93474b642b19b7452a2005acc83/fe6d6deb-8913-4055-9be3-4b00f19a61dc.pdf) give primary results for low connectivity. [Kawarabayashi–Lee–Reed–Wollan](https://doi.org/10.1016/j.jctb.2007.11.003) delete cycle edges, rather than all path vertices. The scope here is a particular structural graph class; this bounded literature comparison does not certify priority. [Replay](check_fibre_connectivity_retention.js) verifies cuts and path-removal fixtures, without serving as the proof.
