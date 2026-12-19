# Kelly–Ulam: an exact homomorphism description of compressed cards

**2026-12-17 · Issue #1643 · Restricted research note.** For fixed order m and 1≤r≤m, the r-row marginal profile of any m-vertex graph is equivalent to the vector of homomorphism counts from graphs of vertex-cover number at most r and order at most m. In one direction the order cutoff can be removed: the profile determines such homomorphism counts from graphs of arbitrary order. Thus the r-row marginal deck is exactly the multiset, one vector per vertex deletion, of these bounded-cover homomorphism profiles. This is a characterization of the compression, not a reconstruction theorem.

## 1. Count all bounded-cover homomorphisms from the row profile

For a template F, mark some vertex cover of size at most r. The remaining template vertices are independent. Sum over all images of the marked vertices in the target X, allowing equal images. Group the maps by their equality partition on the cover, and put the distinct images into an ordered tuple using a fixed order of the equality blocks. The image of every cover edge can be checked from the induced graph on those distinct images (a loop requirement contributes zero).

Each independent template vertex then has a prescribed subset of the distinct cover images to which it must be adjacent. Its number of choices is the count of columns of X containing all required adjacency bits. This count includes the root columns themselves, since homomorphisms need not be injective. The columns and root edges are read from the corresponding ordered profile. Different independent template vertices make their choices independently, so multiply their counts and sum over the ordered profiles with multiplicity. If the cover is empty only the order of X matters.

For a tuple of fewer than r roots, project the original profiles to its prefix, moving dropped root columns back to ordinary columns and retaining their bits on the surviving roots. Every ordered prefix has the same falling-factorial number of completions, so its multiplicity is obtained by dividing by that number. This handles all equality partitions and all template sizes.

## 2. Recover each exact row profile by bounded-cover counts

Fix a candidate ordered r-profile: a labeled graph on the roots and a prescribed count n_p of each adjacency pattern p on the m−r other vertices. On m labeled template vertices name the first r as roots and assign the listed pattern to each remaining labeled vertex in any fixed order. Prescribe every edge and nonedge with at least one endpoint a root, and place no requirement on pairs of nonroots.

The number of injections from these m vertices to X satisfying all prescriptions is exactly

    (multiplicity of the candidate ordered profile) · ∏_p n_p!.

Indeed every injection is a bijection, and over a root tuple of the prescribed type the labeled nonroots can be matched independently within each pattern class. A root tuple of any other type has no such match. Force required nonedges by inclusion-exclusion over those pairs: the resulting counts are injective homomorphism counts from ordinary graphs whose prescribed r roots are still a vertex cover. No edge is ever added between nonroots.

It remains to replace injective counts by ordinary ones. Partition arbitrary homomorphisms of each template by their exact equality pattern. Each term is the injective homomorphism count from the corresponding quotient graph. Any quotient that identifies endpoints of an edge contributes zero because X is simple; parallel edges in the other quotients can be merged. Every quotient edge is still covered by the image of the original root cover. The quotient order strictly decreases for every non-discrete partition. Induction on order therefore extracts each injective count from ordinary counts with the same cover bound and order at most m. Dividing by the positive pattern factorial gives the exact profile multiplicity. Applying this to every candidate recovers the entire row summary.

## 3. What this invariant does and does not align

Apply the equivalence separately to each vertex-deleted card, keeping repetitions. The conclusion is about a multiset of vectors: summing homomorphism counts coordinatewise over the cards can lose which counts belong to the same card and is not the asserted invariant. The earlier [linear-width lower bound](LINEAR-WIDTH-COMPRESSED-DECK-BARRIER.md) therefore also gives nonisomorphic cubic parents with disjoint complete decks but coincident multisets of bounded-cover homomorphism vectors, even when the cover cap is a fixed positive fraction of the parent order. The counts of all r-cover probes together are already captured by the compressed invariant; replacing it by those probes alone cannot remove the obstruction. In particular this is a precise graph-probe interpretation of the information loss, not a statement about arbitrary alignments in the prior claimed proof.

The kernel-partition and inclusion-exclusion steps are classical homomorphism-counting tools; see [Grohe–Rattan–Seppelt](https://arxiv.org/abs/2111.11313) for the broader framework and [Distinguishing Graphs by Counting Homomorphisms from Sparse Graphs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.75/LIPIcs.LICS.2026.75.html) for related homomorphism distinguishing work. No priority claim. Written self-audit only; ordinary Kelly–Ulam remains open.
