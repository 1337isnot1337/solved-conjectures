# Woodall’s conjecture: balanced single-sink interfaces

The written self-audit dates from 14 December 2026. A later [partial Lean formalization](FORMALIZATION.md) checks the cut and gluing results for balanced single-sink interfaces. The unrestricted conjecture remains open. No independent review or priority claim. [Tracking issue #329](https://github.com/1337isnot1337/solved-conjectures/issues/329).

## Statement

Let D be a finite weakly connected loopless digraph, with separate parallel arcs allowed. Fix an integer k≥1, and suppose every directed cut has at least k arcs. A directed cut is the set of arcs leaving a nonempty proper in-shore, meaning a set with no entering arc. A dijoin meets every directed cut.

Partition the vertices into at least two nonempty blocks V_i. Each block has a distinguished sink b_i with indegree exactly k, and all crossing arcs into V_i end at b_i. Suppose the number p_i of crossing arcs into V_i equals the number crossing out, and p_i<k. Form a capped piece D_i on V_i by replacing each outgoing crossing arc x→b_j by a separate internal cap arc x→b_i, and discarding the incoming crossing arcs. Keep every other internal arc.

Then every capped piece has directed-cut size at least k. Conversely, if each capped piece has k disjoint dijoins, the original has k disjoint dijoins; this gluing direction does not need the hypothesis on the original directed cuts. Every vertex retains both degrees in its own capped piece. The theorem is self-dual under reversing all arcs, with source ports in place of sink ports.

In particular, this extends the [mixed two-edge separator in the research record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/woodall/README.md) to arbitrary balanced crossing multiplicities, multiple outgoing vertices per block, and an arbitrary balanced graph of blocks. The caps preserve the standard sink-regular bipartite class of Abdi–Cornuéjols–Zlatin. A smallest counterexample within that class cannot admit such a proper partition.

## 1. Directed cuts survive capping

Let P be a nonempty proper in-shore of D_i. If b_i is outside P, keep P unchanged as a vertex set of D. It receives no crossing arc from outside V_i, since all incoming crossing arcs end at b_i. The cap arcs leaving P correspond one-to-one to original arcs from P to other blocks, so its cut size is unchanged.

If b_i is in P, every cap tail is in P, because no cap can enter. Adjoin all other blocks to P. No crossing arc now enters or leaves the extended shore: incoming ones end at b_i and outgoing ones have their tails in P. Inside V_i the original cut is exactly the capped cut. The extended shore is proper because P omits a vertex of V_i, so again its size is at least k. The degree claim follows because each outgoing arc changes just its head and the distinguished sink loses p_i external in-arcs but gains p_i caps.

## 2. Match the incoming and outgoing color sets simultaneously

Label the k local dijoins of each piece by the k colors. Every piece has a singleton-sink cut consisting of the k arcs entering b_i: these are the arcs leaving the complement of {b_i}. The k disjoint dijoins must each hit it exactly once. In particular its cap arcs use p_i distinct colors, and no cap color appears on any internal original arc entering b_i.

Make the directed multigraph of blocks, with one arc per original crossing arc. It has equal indegree and outdegree p_i at each i. On each of its vertices insert K−p_i temporary loops, where K=max_i p_i. The bipartite graph of its tails versus heads is now K-regular, with a loop represented by an edge from its tail copy to its head copy. By ordinary bipartite matching decomposition, color it with K colors so each color occurs exactly once at every tail and head copy. Delete the temporary loops. Each loop removed the same color from both copies of its vertex, so every block now has the same set of colors on incoming and outgoing crossing arcs, with no repeats in either direction. In any fixed color the marked block arcs form disjoint directed cycles, allowing parallel opposite arcs as a cycle of length two. The whole block graph is strongly connected: it is weakly connected as a quotient of D, and a proper in-shore in it cannot have any outgoing arc by degree balance.

Use K of the k labels in this construction. In each piece permute its k labels so every cap gets the global color of its own original outgoing crossing arc. This is possible because the cap colors and outgoing colors in that block are both distinct. Keep the permuted colors on original internal arcs; give each original crossing arc the chosen block color. The resulting color classes are pairwise disjoint. The incoming crossing colors replace exactly the cap colors at each b_i.

## 3. Every color meets every original directed cut

Suppose an original proper nonempty in-shore W has no outgoing arc of color j. Let I be the blocks whose sinks belong to W. Restricting W to any block produces an internally unentered set with no outgoing original internal arc of color j.

If I is all blocks, every crossing tail belongs to W as well, because all crossing heads belong to W. Thus all caps are internal to the restrictions, and some proper restriction is nonempty since it contains its sink. It is a missing-color directed cut of its capped piece. If I is empty, all caps point to a sink outside W, so none enters a restriction. Any cap of color j that leaves a restriction would correspond to an original color-j arc leaving W. A block meeting W therefore gives the same contradiction.

Now let I be proper and nonempty. If a block arc of color j leaves I, choose its tail block i. Remove b_i from W∩V_i to obtain P. The set P is nonempty: b_i has k−p_i>0 original internal in-arcs, and all their tails belong to W. It is proper because it omits b_i. Removing a sink creates no entering internal arc, and creates no newly outgoing original internal arc colored j, because the color-j arc at the local sink was its cap. Caps cannot enter P. Its sole potential outgoing cap of color j is the one corresponding to the chosen block arc; its tail must lie outside W, since the original arc is colored j and has its head outside W. This is a missing-color cut of the capped piece.

Otherwise no block arc colored j leaves I. Because that color is balanced at every block, no block arc colored j enters I either. Strong connectivity of the block graph gives some crossing arc from outside I into I. Choose its tail block i, and let P=W∩V_i. The tail belongs to P, since its original head is a sink in W; the sink b_i is outside P, so P is proper and no cap enters it. Every outgoing cap colored j would correspond to an actual crossing arc colored j from outside I to outside I, since none enters I. A leaving cap of this color would therefore imply an original outgoing arc of that color from W. So again P gives the contradiction. This completes the proof.

## Planarity and scope

If D is planar and every block induces a connected underlying graph, each capped piece is planar. To obtain it as an undirected minor, use the connected components outside V_i. A component receiving any crossing arc from V_i also sends at least one crossing arc back, by balancing the block vertices of that component; connected blocks ensure an outside component is a union of whole blocks. All arcs sent back enter b_i. Contract a spanning tree of each relevant outside component and one of its arcs into b_i, deleting the remaining unwanted edges and loops. Its outgoing arcs from V_i become precisely the caps, preserving multiplicity. Thus planar minimal counterexamples with connected blocks cannot have the stated partition either.

The incoming degree hypothesis is used to make the cap colors distinct and to remove a sink without emptying the witness shore. The proof does not assert a converse lifting of arbitrary whole-graph packings, does not assume every two-piece cut has this port structure, and does not resolve the general conjecture.

## A family of unbounded discrepancy

The gluing theorem combines any locally packable pieces, regardless of their aggregate discrepancy. For an explicit family, let k≥2 and choose any nontrivial weakly connected Eulerian directed multigraph of blocks with p_i<k. For block i start with all arcs from k sources to k+1 sinks, choose one port sink, and redirect p_i distinct arcs formerly entering that sink along the prescribed outgoing macro arcs. The pieces remain connected after removing those arcs, since their port retains at least one internal in-arc. Each original source has degree k+1 and each sink has indegree k. The caps recover the complete bipartite pieces.

Each complete bipartite piece is directly packable: use a cyclic k-coloring of the k-by-k incidence table for the first k sinks and give the last sink all k colors once. Every source and every sink is incident to each color. An in-shore containing no sink has all its selected source stars leaving it; an in-shore containing any sink contains all sources and its cut consists of stars into the omitted sinks. So every color hits every cut. Gluing now supplies k disjoint dijoins in the constructed graph, whose sink-minus-source count equals the arbitrary number of blocks. Its minimum directed cut is exactly k because a singleton port complement is a directed cut of that size. This example is an unbounded structural family, not a claim on all instances of any fixed discrepancy.

## Prior work

[Woodall’s original conjecture](https://doi.org/10.1007/BFb0070416) and [Abdi–Cornuéjols–Zlatin’s sink-regular reduction](https://arxiv.org/abs/2202.00392) give the problem and ambient class; the latter’s source/sink degrees are preserved here. The repo’s earlier two-edge argument is the special case K=1 with two blocks. The new element in this note is simultaneous matching of the incoming and outgoing cap color sets across a whole balanced block graph, and the missing-color proof for those interfaces, not the bipartite matching theorem. [Liu–Ravi’s weighted chordal theorem](https://doi.org/10.1002/jgt.70076) is restricted and the [December quarter-bound preprint](https://aixiv.online/abs/2612.04171) claims an approximation rather than equality. Current primary-source review did not establish either a prior unrestricted resolution or priority for the separator theorem.
