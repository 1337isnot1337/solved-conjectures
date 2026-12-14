# Chvátal's toughness conjecture: real endpoint matching after separator routing

**Scope:** Conditional incomplete-attachment extension of the path-cover routing results. Written self-audit and finite replay; no unrestricted resolution, independent review, priority claim, or Lean proof.

## Slots and visits

Let S be a clique separator, and H_i its off-clique components with actual boundary sets B_i. Unlike in the complete-interface results, a vertex of H_i need not be adjacent to every vertex of B_i. Orient a fixed vertex-disjoint path cover of each H_i with p_i paths; singleton paths have the same entry and exit vertex.

A cyclic abstract routing template lists every real separator vertex once, together with visits tagged by shore i. Each visit is flanked by two distinct real separator vertices l,r∈B_i. There may also be consecutive separator vertices; these are joined by clique edges. Thus the template is built in the artificial completion of the actual interface and must not already be read as a Hamilton cycle in the original graph. Let m_i be the number of visits to H_i, with m_i≥p_i. A path can take a visit precisely when its entry is adjacent to l and its exit to r; if allowing reversal, also allow a visit when the reverse entry/exit assignment is real. An unmatched visit becomes the edge lr.

**Exact fixed-template reduction.** The template lifts with this cover if and only if, for each i, the bipartite graph of its paths versus its real compatible visits has a matching covering the paths. The forward implication assigns every traversed path to its visit by definition of lift. Conversely, place the paths according to any such matchings, reverse only when a permitted orientation was selected, and replace each unmatched visit by its clique edge. Different shores have disjoint vertices, and each real separator slot is used once. Singleton paths have two distinct neighboring separator vertices. This gives one Hamilton cycle of the original graph.

This reduction also applies to the [block and folded-cycle templates](BLOCK-SUPPORTED-ROUTING.md), whose block-level chains may be reversed before the final cyclic order is fixed. Orient the cyclic order once first, then do the matching. Once the actual visit pairs are recorded, no artificial endpoint adjacencies remain in the lift.

## Two-sided defect guarantee

Fix one shore and write p=p_i and m=m_i. In the compatibility matrix write α for a uniform bound on the number of incompatible visits for any path, and β for a uniform bound on the number of incompatible paths at any visit. If α+β≤m then Hall holds. Indeed a failing family of s paths would have at most s−1 compatible visits, so at least m−s+1 visits reject *all* of those paths. Consequently α≥m−s+1 and β≥s, contradicting the sum bound.

There is a sharper sorted version. Write α_(s) for the s-th largest incompatible count among path rows and β_(w) for the w-th largest count among visit columns. For each s=1,…,p put w=m−s+1. It suffices that α_(s)<w or β_(w)<s. Any Hall obstruction contains a rectangular s-by-w all-incompatible submatrix. Conversely the presence of such a rectangle for one s is itself a Hall obstruction. The sorted inequalities merely certify its absence; failure of the inequalities does not imply a rectangle. The uniform sum threshold is sharp as a bound over arbitrary compatibility matrices, by forbidding such a rectangle and allowing everything else at α+β=m+1. It can also be realized with genuine endpoint incidences in a single-shore template: use distinct left ports for each column and a cover with disjoint entry and exit sets, remove exactly the corresponding left-port-to-entry edges, and make the right endpoints unrestricted. This exhibits a fixed-template failure, not failure of every possible routing or a tough non-Hamiltonian graph.

For actual endpoint data, it is enough to know four upper bounds in each shore:

- a: for any oriented entry, the number of B_i slots it misses;
- b: for any oriented exit, the number of B_i slots it misses;
- c: for any B_i slot, the number of oriented entries it misses;
- d: for any B_i slot, the number of oriented exits it misses.

Then α≤a+b and β≤c+d. For the first inequality, a separator vertex can appear as the left port of at most one visit (in the fixed cyclic orientation); it can likewise appear as the right port of at most one. For the second, a visit uses just one actual port of each type. Thus **a+b+c+d≤m_i for each i suffices for a literal Hamilton lift**, even without complete attachments and without adding any slots. Allowing reversal can only improve compatibility. None of these counts needs to include interior path vertices.

## Applying the transfer without assuming an actual completion in G

For a smallest integer t-tough non-Hamiltonian candidate, form the artificial graph G⁺ by completing each H_i only to its own actual B_i; keep the internal shores, separator and B_i unchanged. The added edges cannot decrease toughness. The minimum-cover and deletion charges p_i,δ_i depend only on H_i, and the existing minimality argument gives p_i≤δ_i in the original G. The cut reserve and all support conditions depend solely on the boundary sets, which have not changed.

Consequently a full-charge routing result can be used directly in G⁺ to construct a cyclic template with δ_i tagged visits for every shore, provided the result supplies the path-token layout (cactus, balanced cores, and the tight-charge three-shore case do). Retain the empty tokens as tagged abstract visits until the matching is performed. If the displayed endpoint bound holds with m_i=δ_i, map this template back to an actual Hamilton cycle of G, contradicting minimality. The same transfer works for any theorem that lays out a demonstrable m_i not smaller than the sums of its defects. Thus there is a genuine partial incomplete-boundary extension at zero spare charge; no assertion is made that toughness forces the required endpoint control. This is distinct from using extra slots to pay for bad endpoints, and it does not assume the projected split graph is tough.

## A saturated tough example with a bad choice of minimum cover

For any integer t≥2 and q≥2, take a clique S of size tq and q disjoint off-clique cliques H_i. In each H_i choose 2t active vertices A_i and at least two other vertices. Join S to precisely the active vertices in each shore. There are no edges between the shores. This graph is exactly t-tough: if any S vertex remains, the main component contains S and any shore with a surviving active vertex, while each other surviving shore is a detached clique paid for by deleting all its 2t active vertices. For d≥1 detached cliques the cost is at least 2td≥t(d+1). If S is gone, at most q components remain and its deletion costs tq. Removing S itself attains ratio t. Each shore H_i has p_i=1 and δ_i=t (deleting vertices of a clique cannot improve the charge), so |S|=Σδ_i exactly. A minimum cover can end at two inactive vertices, and then that path matches no real visit to H_i. Choosing both ends active instead repairs the obstruction; e.g. allocate disjoint t slots per shore, put the path in one visit, and join all remaining separator slots in cyclic order. So even exact t-toughness at a saturated separator does not justify using *an arbitrary* minimum cover. This graph is Hamiltonian and does not disprove the existence of better covers or the main conjecture.

The existing [separator endpoint-allocation proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chvatal-toughness/SEPARATOR-ATTACHMENTS.md) allocates separate incidences to free separator vertices before closing its core. The present condition assigns whole paths to already prescribed port pairs, which is different and preserves the fixed cycle template without additional slots. The matching theorem is [Hall (1935)](https://doi.org/10.1112/jlms/s1-10.37.26).

The hard seam is now geometric: change the port template, a shore cover, or rotate endpoints to remove Hall rectangles, rather than declaring them absent from a group cut inequality. This note attributes the matching criterion to Hall; the earlier repository work is separately cited for the separator charge and port templates. No claim that these elementary matching observations are new.
