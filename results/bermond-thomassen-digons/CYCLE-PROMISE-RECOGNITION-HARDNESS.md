# Recognizing the cycle-conflict and balanced-block promises

**Status:** two scoped NP-completeness results about recognition of structural certificates used in Bermond–Thomassen. This is not hardness of finding a cycle packing on promised inputs, and not a proof or refutation of the conjecture. Direct self-audit only; no independent review or priority claim.

For an undirected simple graph G, bidirect each edge to obtain D. The only inclusion-minimal vertex sets supporting directed cycles in D are the pairs for edges of G: any longer directed cycle contains such a pair, and no singleton is a cycle. This makes the full minimal family available explicitly on the reduction instances.

## Four-colorable conflicts

The conflict graph on the pairs is the line graph of G. Therefore it is four-colorable exactly if G has a proper edge coloring with four colors. By [Leven and Galil, NP completeness of finding the chromatic index of regular graphs](https://doi.org/10.1016/0196-6774(83)90032-9), this is NP-complete for 4-regular simple G. Hence recognizing four-colorability of the minimal-cycle conflicts is NP-complete already on bidirected 4-regular graphs. Membership in NP here is witnessed by a coloring of the explicitly listable digons; no claim that arbitrary digraph inputs have an efficiently listable full cycle family is needed.

This does not contradict the promise algorithm for maximum conflict degree four with no K5, or for planar conflict graphs. The line graph of a 4-regular graph has degree six, and need not be planar. Nor does it say that packing in the bidirected inputs is hard (ordinary matching gives the exact optimum).

## Two balanced incidence blocks

For a subfamily of edge pairs, its incidence matrix is balanced exactly when the graph formed by those edges is bipartite. An odd graph cycle selects its edges and vertices as an odd square submatrix with two ones per row and column. Conversely a forbidden submatrix selects a 2-regular graph with odd total order, because each selected row must select both of its endpoints; thus at least one component is an odd cycle.

An undirected graph has a partition of its edges into two bipartite graphs exactly when it is 4-vertex-colorable. Given a four-coloring encoded by two bits, assign each edge to an index of a bit on which its endpoints differ. Conversely, give each vertex the pair of bits from bipartitions of the two edge-block graphs; choose bits arbitrarily at isolated vertices of a block. Each edge differs in the bit of its own block. Accordingly, recognizing whether the minimal cycle sets of a bidirected graph can be divided into two balanced incidence blocks is NP-complete. Four-colorability is NP-complete by adding a universal vertex to the standard [NP-complete three-color problem](https://doi.org/10.1016/0304-3975(76)90059-1).

The two-block hardness persists in strongly connected bidirected graphs and above any prescribed constant minimum out-degree. The graph with a universal vertex in the reduction is connected and has minimum degree at least one (take nonempty input). Blow up every vertex into an independent set of M vertices and every edge into a complete bipartite graph, for any fixed positive integer M. The graph stays connected, its minimum degree is at least M, and four-colorability is preserved in both directions (extend a coloring by copies, or choose one representative per module). Bidirecting it yields the claimed strong inputs. Again this is hardness of finding or recognizing the structural decomposition, not of packing cycles on the reduction instances themselves.

## The hardness remains without digons

There is a uniform oriented realization of the same cycle-conflict and balanced-incidence instances. Totally order V(G). For each edge uv with u<v add a forward arc u→v and a two-arc return v→p_{uv}→u through a fresh private vertex. No reverse arc pair or loop is created. A directed cycle cannot consist solely of original vertices, since all such arcs increase the order. Every directed cycle visiting p_{uv} includes its sole predecessor v and sole successor u, so its vertex set contains the designated triangle. Hence the inclusion-minimal cycle sets are precisely these triangles, one per edge of G. Appending the private vertex to each edge pair neither adds conflict adjacency nor adds a forbidden balancedness submatrix, because each appended column has just one one. Thus both recognition problems remain NP-complete on oriented digraphs where all minimal cycles are triangles and are explicitly listable by the gadget. Connected G produces strong digraphs, so in particular the two-balanced problem is NP-complete even on such strong oriented digraphs. The preceding arbitrary-minimum-degree assertion concerns the bidirected construction only; the private vertices in this oriented realization have out-degree one.

## Scope and audit

The recognition reductions complement the [paired-conflict-color theorem](PAIRED-CONFLICT-COLORS.md) and [balanced-block theorem](https://github.com/1337isnot1337/solved-conjectures/blob/394d610ef56c17c532abf9fe2f57d0b9a73cc4e/research/bermond-thomassen-balanced-cycle-blocks.md). Their adaptive routines use efficiently colorable promised subclasses or a supplied label rule. Verified both directions of each equivalence, certificate size on the restricted input classes, the strongly connected high-degree reduction, and the private-return orientation. The reductions use classical hardness results and do not claim priority.

Research provenance: [exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/ba0de7c77a5afae606791749e357ddfdf56f9d6f/research/bermond-thomassen-cycle-promise-recognition-hardness.md), blob `01d961ff7f7d9e800e996cf48673fb40d09aceed`.
