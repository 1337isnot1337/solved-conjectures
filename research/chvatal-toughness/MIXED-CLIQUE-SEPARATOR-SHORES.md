# Hamiltonicity with mixed clique-separator shores

**Partial theorem for Chvátal’s toughness conjecture.** Let G be a finite simple 2-tough graph with a clique separator S. For each component H_i of G minus S, let B_i be its neighborhood in S. Suppose every vertex of H_i is adjacent to every vertex of B_i. Suppose each H_i is chordal or contains no induced pair of disjoint edges (is 2K2-free); different shores may use different alternatives. Then G has a Hamilton cycle. There is no restriction on the number of shores, path-cover demands, width, or incidence excess.

This is an integral graph theorem in the stated complete-interface class, not a universal toughness threshold. It uses [Chen–Tang’s chordal Hamilton-connectedness result](https://arxiv.org/html/2612.16583v1) and [Chen–Fan–Liu’s proof of the Ota–Sanka 3/2-tough 2K2-free result](https://arxiv.org/html/2612.05315v2), both as cited inputs, not independently reverified. Written same-author audit only; no priority claim. Chvátal’s unrestricted conjecture remains open.

## Local path covers with integer charges

A path cover is a vertex-disjoint spanning union of nonempty paths, allowing singleton paths. For each connected shore H, write p for its minimum path-cover size. We find a vertex set U in H, with c(H−U)≥1, such that
```text
p+1 ≤ 2 c(H−U) − |U|.
```
This leverages distinct features of the two cited closure classes.

**Chordal shore.** Let r be the larger of 2 and the maximum of 2c(H−U)−|U| over cuts U leaving at least two components (an empty maximum contributes nothing to this lower bound). Join H to a clique of r new universal vertices. The join is chordal: a new universal vertex cannot occur on an induced cycle of length at least four. Any disconnecting vertex cut removes all new vertices, and the definition of r then gives 2-toughness. Apply Chen–Tang to obtain a Hamilton path between two distinct new clique vertices. Deleting all r new vertices from that path leaves at most r−1 nonempty paths covering H, since both ends were new. Thus p+1≤r. If r=2 use U empty, since H is connected. If r>2 use a maximizing U.

**2K2-free shore.** A singleton has p=1; use U empty. Otherwise let r be the larger of 1 and the maximum of the integers ceil(3c(H−U)/2)−|U| over cuts U leaving at least two components. Join H to a clique of r new universal vertices. The join is still 2K2-free because a universal vertex cannot appear in an induced pair of disjoint edges, and it has order at least three. A disconnecting cut deletes all r new vertices, so the join is 3/2-tough by choice of r. Apply Chen–Fan–Liu for a Hamilton cycle. Deleting all r new vertices leaves at most r paths covering H, so p≤r. If r=1 use U empty. Otherwise for a maximizing U with c≥2,
```text
p+1 ≤ ceil(3c/2)−|U|+1 ≤ 2c−|U|.
```
The last inequality holds for every integer c≥2: the slack 2c−ceil(3c/2) is floor(c/2)≥1. This supplies the stated integer charge.

## Global port allocation and stitching

For each shore choose the witness U_i and write c_i=c(H_i−U_i)≥1. For a nonempty family I of shores, delete the union B(I) of their port sets and all of their U_i. The surviving c_i components from each selected shore have no remaining neighbor in S and no edge to another shore. Thus the vertex cut leaves at least the sum of c_i over I components. If that sum is one, then I consists of one shore and at least one different shore survives (S is a separator), so the cut still leaves at least two components. By 2-toughness and the local integer charges,
```text
|B(I)| ≥ sum over i in I of (2 c_i − |U_i|) ≥ sum over i in I of (p_i+1).
```
Hall applied to p_i+1 clones of each shore allocates p_i+1 **distinct physical clique vertices** from B_i to shore i, with no vertex shared between shores.

For each i, take a minimum path cover, order its p_i paths, and place them consecutively between its allocated p_i+1 clique vertices. Complete interface eligibility gives both edges for every path, including a singleton. The resulting chain contains every vertex of its shore and the allocated clique vertices, and has two distinct ends in S. The chains are pairwise disjoint. Join their ends and insert unused single clique vertices by edges of S, in any cyclic order. There are at least two shores, so the result is a simple spanning cycle.

The +1 rather than two ports per path is essential to the global charge. For chordal shores the two new endpoints save a path in the local cover; for 2K2-free shores the 3/2 toughness threshold leaves exactly enough rounding room for the extra port. Neither local approach is asserted for arbitrary shores.

## A mixed example and comparison

Take a separator clique that is the disjoint union as sets of two boundary groups of sizes four and five. Join the first completely to a 5-cycle shore and the second completely to a three-vertex path shore, with no other shore edges. This graph is 2-tough. If some clique vertex survives, the surviving clique forms one component and each shore losing all its ports can create at most c isolated components under a local deletion U, where |B_i|+|U| ≥2c+2. The latter bounds follow by enumerating the cuts in the two tiny shores, with max(2c−|U|) equal to two and three respectively. The two boundary groups are disjoint, so their costs do not overlap. If the whole separator is deleted, the same inequalities pay for all surviving shore components. The graph is neither chordal (the 5-cycle is induced) nor 2K2-free (one edge in each shore), so neither cited theorem alone applies to the assembled graph by its class hypothesis. The proof works for any number of shores with overlapping, nonuniform boundary sets.

[Shan’s dense near-regular result](https://arxiv.org/abs/2611.12519) and the cited Ota–Sanka and chordal papers are not unrestricted toughness thresholds. Searches on clique cuts, mixed chordal/2K2-free shores and path-cover splicing located related methods but no priority conclusion. The [prior separator allocation theorem](SEPARATOR-ATTACHMENTS.md) uses two terminal edges for each Hamilton-connected shore; it need not apply when a shore has no Hamilton path. Hall allocation and forcing a dummy clique adjacent to a shore are standard ingredients. The new deduction here is the common integer charge and its mixed-shore application. The replay audits the charge and an integral reconstruction, not the cited external theorems.
