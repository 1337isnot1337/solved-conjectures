# Meyniel’s conjecture: mobile quotient formations with a shared endgame reserve

**Status: finite structural partial. The unrestricted square-root conjecture remains open.** Direct written self-audit only; no independent mathematical review, formalization, or claim of priority.

**A different quotient hypothesis.** [Yi Yu’s Theorem 1](https://zenodo.org/records/24812168/files/ext_wikipedia_meynielconjecture_meyniel_conjecture_sc_ext1.pdf#page=2) gives a bound in terms of the Euler genus of the bag quotient and the local costs. For $m$ bags inducing ambient geodesic paths and quotient genus at most $g$ in the Euler convention, the bound is $`1+2\sqrt{(2g+3)m}`$. The theorem here has separate mobility and reserve conditions.

## Statement

Let $`G`$ be a finite connected graph partitioned into nonempty fibers $`R_q`$. The simple quotient $`Q`$ has one vertex per fiber and an edge for each pair of fibers joined by at least one edge of $`G`$. Write $`\partial^+ R_q`$ for vertices outside $`R_q`$ with a neighbor in $`R_q`$. Fix an integer $`p\ge1`$. A formation $`F_q`$ is a multiset of $`p`$ ambient positions; it need not lie in $`R_q`$. Assume:

1. For every quotient edge $`q q'`$, the two formations, viewed as labelled multisets, admit a bijection pairing positions at ambient distance at most one.
2. For every $`q`$, the union of the closed ambient neighborhoods of $`F_q`$ contains $`\partial^+R_q`$.

Let $`k_q`$ be a valid number of reserve cops for a local winning strategy once the robber is sealed in $`R_q`$, with the $`p`$ cops on $`F_q`$ held as guards. Local cops may set up from arbitrary positions while the guards stay fixed. One eligible choice of $`k_q`$ is the maximum cop number of a connected component induced in $`R_q`$: choose the actual component after sealing the fiber. Another is any applicable [guarded staging certificate](meyniel-capacitated-two-move-staging.md). Put $`K=\max_q k_q`$. Then
```math
c(G)\ \le\ \max\{p\,c(Q),\ p+K\}.
```
In particular, if the quotient and local endgames have square-root bounds and $`p`$ stays bounded, this class satisfies the Meyniel bound. The local and virtual teams do not have to be counted simultaneously after the first alignment.

## Strategy

Use $`c(Q)`$ virtual cops on the quotient and represent each by a team of $`p`$ actual cops at the formation indexed by its virtual position. The initial teams may be placed there before the robber chooses a starting vertex. Use the projected robber as the virtual opponent. His projected sequence is legal, because an ambient edge projects either to a quotient edge or to a stay. Every virtual cop move lifts via the specified bijection, with stays realized by staying. This needs no compatibility of the bijections around quotient cycles: teams have full occupancy of the formation after every one-turn move, independently of how their labels were permuted. Cops from distinct teams may share vertices.

Eventually a virtual cop is in the robber's current fiber immediately after a cop move (or initially). Freeze that team at $`F_q`$. If the robber exits on the very next robber move, even before the reserve arrives, its destination belongs to $`\partial^+R_q`$; a formation cop captures on the next cop turn. If the robber stays inside, hold $`F_q`$ while the local cops reach their setup positions. The same one-turn capture rule covers every attempted exit. This is the reason for the external boundary in condition 2: knowing only that the formation dominates the *inside* endpoints would not on its own catch a robber who was already at such an endpoint as the formation arrived.

Only this one team must remain. Release all other virtual teams and combine them with any spare cops. The count in the theorem ensures both that all initial teams existed and that at least $`K`$ cops are available after the $`p`$ guards have been reserved. Run the local strategy. When using an induced-component strategy, a robber still in the fiber cannot change components without leaving the fiber, and the actual cops can travel through the connected ambient graph before initiating that strategy. Any early capture by a virtual team or moving reserve is harmless.

## Sparse interfaces as a check

Give each fiber a designated set of $`p`$ port vertices, with no cross-fiber edges incident to its other vertices. On every quotient edge put an arbitrary perfect matching between the two respective port sets. Additional edges between the same port sets are allowed. Taking the port sets themselves as the formations satisfies both conditions: every outside vertex reachable in one step from a fiber belongs to a neighboring port set and is covered by the matching for that quotient edge. The matchings can vary independently with the edges; no consistent choice of one portal across all fibers is used. Graphs can have cyclic quotients of arbitrarily large genus and only $`p`$ crossing edges per adjacent pair of fibers; they need not be lexicographic products or sums. For example, start with any connected quotient, use at least two ports per fiber, and make the ports connected within each fiber. The quotient is then a minor, whereas each interface can remain a single matching. The theorem is an upper certificate; it does not assert cop-number equality for these graphs.

## Relation to prior work and audit

[Schroder](https://cdm.ucalgary.ca/article/view/62306) gives exact cop numbers for lexicographic products and sums, whose cross-fiber adjacencies are complete. Ordinary finite graph lifts already supply permutation matchings along the quotient edges; see the general [Hoory–Linial–Wigderson survey](https://www.cs.huji.ac.il/~nati/PAPERS/expander_survey.pdf). [Yu’s surface-quotient port-cover preprint](https://doi.org/10.5281/zenodo.24812206) uses covering by ambient geodesics and a quotient genus parameter. [Bonato, Clarke, and Messinger](https://arxiv.org/abs/1308.2839) give a different guarded tree-decomposition method. The present certificate uses a directly simulatable quotient strategy, explicit exterior domination on alignment, and a shared endgame reserve, allowing non-geodesic fibers and no surface assumption. A bounded primary-source search did not establish priority for this exact statement. The proof does not give cheap movable formations for all graphs; in particular, a partition into fibers with small individual ordinary cop number does not by itself imply the conclusion.
