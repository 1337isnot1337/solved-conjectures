# Rainbow matchings in unions of cycles

Let J be a finite disjoint union of cycles of length at least four. Suppose its edges are properly colored and each color occurs at most twice in the whole graph. Write ρ for the maximum number of pairwise disjoint edges with distinct colors, vc for the minimum vertex cover size, and k for the number of four-cycle components with two alternating colors. Then

```math
\mathrm{vc}(J)\le 2k+\frac{5}{3}(\rho-k).
```

This proves the conjecture in §6 of *Further Investigations of Tuza’s Conjecture*, an AI Math Experiments report dated 1 November 2026. The report gives 9/5 in general and 5/3 if there are no cycles of length five or seven. It also gives the sharp example for 5/3. In cyclic order, color a nine-cycle in three consecutive blocks (a,b,a), (c,d,c) and (e,f,e). In each block the middle edge touches both others and the two outer edges repeat a color, so at most one can be chosen. The three middle edges work, and the vertex cover number is five.

The source statement and example appear at <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-further-investigations/main.md#L605-L625>. The proof below allows colors shared by different cycles. The rainbow matching numbers of those cycles need not add.

## A bound on independent sets

Use the color-line graph of Le and Pfender, Definition 1 at <https://arxiv.org/pdf/1312.7253#page=3>. Its vertices are the edges of J. Two are adjacent if they meet or have the same color. Thus the independence number is ρ. Each cycle of J gives a designated cycle of the same length in this graph. The extra edges, called links below, form a matching.

A four-clique must consist of one designated four-cycle and its two diagonals. Indeed every vertex in the clique has degree three, so both its cycle neighbors belong to the clique. The corresponding alternating bichromatic four-cycle shares no colors with any other component. Remove all such components. Each adds one to ρ and two to vc.

We prove a slightly stronger statement for the remaining graph. Start with designated cycles of lengths at least four and any number of single vertices. Add a matching of links, ignoring duplicates of cycle edges. Assume the resulting graph has no four-clique. Assign demand 2/5 to each single vertex and demand w(l) to a cycle of length l, where

```math
w(4)=\frac65,\qquad
w(l)=\begin{cases}
3(l+1)/10 & l\ge 5\text{ odd},
\\ (3l+2)/10 & l\ge 6\text{ even}.
\end{cases}
```

The independence number is at least the sum of the demands. This suffices because w(l) is at least 3/5 times the vertex cover number of the cycle, which is the ceiling of l/2.

## Reductions

A triangle must consist of three consecutive cycle vertices with a link joining the first and third. In each reduction we delete certain vertices, retaining unaffected links. A new link between vertices whose former mates were just removed again gives a matching. A link duplicating a cycle edge may be ignored. We describe how to lift any independent set in the smaller graph. Iterating is justified by induction on the vertex count.

* For length l ≥ 8, delete a consecutive linked triple 0,1,2 with link 02, joining its two outside cycle neighbors to make a cycle of length l−3. If these neighbors were linked, discard the duplicate link. At least one neighbor is unchosen, so the adjacent endpoint of the deleted triple can be inserted. Its link is internal to the triple. The gain of one suffices since w(l) ≤ 1 + w(l−3).
* For length five with link 02, delete the cycle. We can add either {0,3} or {2,4}, provided respectively 3 or 4 has no chosen mate outside. When both have outside mates, join these mates by a link. This guarantees one of the choices. If that link would create a four-clique, the mates are the two nonadjacent vertices of a four-cycle with one diagonal. Delete that four-cycle too and select one endpoint of its old diagonal. This frees both mates. The gain is then three, exactly w(5)+w(4).
* For length six with link 02, delete the cycle. We want one of 3,4,5 whose outside mate is absent or unchosen. If all three have outside mates, link two of these mates, choosing a pair which does not create a four-clique. Such a choice exists because the pairs completing four-cliques are disjoint missing diagonals of designated four-cycles. Select the available vertex among 3,4,5, then one of 0,2 not adjacent to it. Neither 0 nor 2 has an outside link. The gain is two, equal to w(6).
* For length seven with two vertex-disjoint triangles, relabel so their triples are 0,1,2 and 3,4,5, with links 02 and 35. Retain 6 as a single vertex. If both middles 1 and 4 have mates outside the six deleted vertices, link their mates. One mate may be 6 itself, in which case the old link to 6 has been removed. If 6 is unchosen, add {0,3}. If 6 is chosen, at least one middle is available. For middle 1 add {1,3}, and for middle 4 add {2,4}. These gains suffice since w(7) = 2 + 2/5. If the proposed link would create a four-clique, delete the entire seven-cycle and the affected four-cycle instead. Select {0,3} and both nonadjacent vertices of the four-cycle. Their only links were to 1 and 4. This gains four, more than w(7)+w(4).

Continue until none of these reductions applies. All triangles left outside four-cycles are on seven-cycles without two disjoint triangles. In each such seven-cycle delete one linked triple 0,1,2, joining 3 and 6 and lifting later by one endpoint as in the first reduction. The new four-cycle has no diagonal, since a link 35 or 46 would have given a second disjoint triangle. Give this particular four-cycle demand 7/5 instead of 6/5, so its demand plus one equals w(7). We have finished introducing links and these four-cycles will stay chordless.

## The triangle-free part

Temporarily set aside every single vertex and every four-cycle with exactly one diagonal. The remaining graph H has maximum degree at most three and is triangle-free. Its components are unions of whole designated cycles linked by matching edges. The demand in a component of order n is a multiple of 1/5 and is at most 9n/25, as is seen for each cycle, including the new four-cycles.

Two independence bounds supply the needed distribution.

* Dvořák, Sereni and Volec, <https://arxiv.org/pdf/1301.5296v3>, give fractional chromatic number at most 14/5 for triangle-free subcubic graphs. Thus there is a random independent set of H with every vertex marginal exactly 5/14. Normalize a fractional coloring to a probability distribution, adding empty sets if necessary and thinning any excessive marginals by deleting vertices.
* Cames van Batenburg, Goedgebeur and Joret, Theorem 11 at <https://arxiv.org/pdf/1911.12471v2#page=8>, give independence number at least (11n−4)/30 for every connected triangle-free subcubic graph of order n, including both 14-vertex exceptions in their theorem.

Make one common random choice for all of H. With probability 7/10 use the fractional distribution, and with probability 3/10 take a fixed maximum independent set. In a component of order n and independence number a, the expected contribution is

```math
n/4 + 3a/10 \ge 9n/25 - 1/25.
```

The left side is a multiple of 1/20, as is the component demand. Since 1/25 is smaller than 1/20, the expected contribution is at least the demand. Two other consequences of this same distribution will be useful. Each vertex is absent with probability at least 9/20. Any two vertices are both absent with probability at least (7/10)(1−2·5/14) = 1/5 by using the fractional branch and the union bound.

## Restoring the remaining vertices

For each set-aside four-cycle we may always select one endpoint of its diagonal, which has no link going outside. Alternatively select both other vertices, gaining one extra. Call those two vertices its terminals. For each set-aside single vertex the only terminal is itself and selecting it gains one.

Represent each set-aside object by one vertex of an auxiliary graph, joining objects with linked terminals. A link between the terminals of one four-cycle is excluded by the four-clique condition. Ignore parallel edges. The maximum degree is two. Given the random independent set of H, discard any object with a terminal linked to a selected vertex of H. Every independent set of surviving objects supplies its cardinality in extra gains, since all terminals of a chosen object can now be selected together.

In each path of surviving objects, including an isolated vertex, choose one of the two bipartition classes uniformly, or simply take the isolated vertex. In each cycle choose a uniformly shifted maximum independent set, giving each object probability at least 1/3. A single vertex has at most one link. If linked into H, it is isolated whenever it survives, with survival probability at least 9/20. Otherwise it is on a path or isolated, so gets at least 1/2. This pays its demand of 2/5.

A four-cycle with two links into H survives with probability at least 1/5 and is then isolated. With one link into H it survives with probability at least 9/20 and then is isolated or on a path, giving at least 9/40 overall. With no links into H it survives surely and gets at least 1/3. In all cases the guaranteed one plus the expected gain covers 6/5.

Linearity of expectation now gives an independent set meeting the total demand. Reversing the reductions and restoring the four-cliques proves the claim.

## Two consequences for colored supports

The same inequality holds if a finite simple graph J has maximum degree at most two, is triangle-free and properly colored, and every color occurs at most twice, provided it has nonnegative edge weights summing to one at each vertex and to at most one on each color. The weights on a path alternate 1,0,…,1 from its endpoints. A zero on a cycle likewise forces alternation between zero and one. The unit edges on these components form a rainbow matching. Their number equals the vertex cover number of those components, since they are a perfect matching there and one bipartition class suffices to cover them. Their colors cannot occur on any remaining edge of positive weight. Every remaining component is a cycle with all weights positive. Every alternating bichromatic four-cycle remains, since giving its two opposite edges unit weight would overload their common color. Apply the cycle result to the remaining graph and add the unit edges. The empty graph is included.

In the graph construction of TUZA-09 there is a further improvement under the same degree and color bounds. Suppose the edges of a finite simple graph G are partitioned into B and Z and each graph triangle contains exactly two edges of B. Make J on B by joining the two B edges of each triangle and using its Z edge as the color. Assume the preceding hypotheses on J, including the weights. For example, an optimal fractional triangle cover equal to one half on B and zero on Z, with B triangle-free, gives the weight conditions by complementary slackness with an optimal fractional packing. Then

```math
\mathrm{vc}(J)\le 2k+\frac{8}{5}(\rho-k).
```

First discard the components with unit edges as above, and remove the k alternating four-cycles. The remaining color-line graph is triangle-free. This is the closure observation in the report at <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-further-investigations/main.md#L593-L601>. A triangle in the color-line graph must use a link, giving a three-edge path in J colored r,s,r. The two triangles of G using r share the same edge ab and have distinct tips u,v. The middle pair of B edges on the path must meet, say at a. This forces uv to be the edge of color s. Then bu,bv,uv form a triangle too, so the path closes with color s. Since J has degree at most two, that is an entire alternating four-cycle, already removed.

The [triangle-free estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/triangle-free-conflicts.md) applies to what remains. Restoring each alternating component adds two to the vertex cover number and one to the rainbow matching number. Restoring the unit edges increases the cover cost by their number and supplies at least as many additional rainbow edges. This gives the asserted inequality. The nine-cycle example does not meet the closure condition.

## Scope and earlier work

The cycle conjecture also appears in the TUZA-10 notes at <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-10/notes/PROOFS_OR_OBSTRUCTIONS.md#L23-L27>. The later synthesis records the 9/5 result at <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/manuscript.md#L2860-L2872>. TUZA-19 proves the factor two for maximum degree two and color multiplicity at most two without requiring a weight certificate, at <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-19/notes/fresh_rainbow_vertex_cover_gate.md#L55-L67>. The extra work above handles the short odd cycles for the 5/3 conjecture by reducing the triangles of the color-line graph and then restoring the four-cycles and single vertices using one distribution on independent sets.

The degree and color restrictions matter. ProgramComputer disproved the general colored assertion R in <https://doi.org/10.5281/zenodo.25593160> on 24 December 2026. The same author's proof at <https://github.com/ProgramComputer/open-math-research/blob/a4a7b254d88e9a2ab1bf3a326a7a8e3b0fec2ca6/topics/tuza/support-bound/README.md> establishes a sharp supremum of four even for graph realizations with a unique optimal half cover on bipartite support. Those examples have vertices of degree greater than two in J and use colors more than twice. Their proofs do not address the cycle conjecture. In this representation vc counts covers confined to B, while ρ counts edge-disjoint graph triangles. The unrestricted problem <https://www.erdosproblems.com/167> allows any edge in a cover.

OpenAI Codex developed this written proof and a separate Codex reviewer checked the cycle argument, including the two published independence bounds, the reductions and restoration. A bounded search through 26 December 2026 covered the source report and archive, subsequent TUZA reports, the public main and research branches of ProgramComputer’s repository, GitHub code and issues, DataCite, arXiv and web searches for rainbow matchings, color-line graphs, unions of cycles and the 5/3 conjecture. The search found no earlier proof of this specific refinement. Index coverage and API access were incomplete. No historical priority, external peer review or Lean verification is claimed.
