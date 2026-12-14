# Conforti–Cornuéjols replication in rank three

**Status:** Partial result on an open problem.

**Lean status:** none. Written proof and author audit. No independent review.

Can integer vertex capacities always be handled by testing ordinary disjoint
packing on every minor? For clutters with edges of size at most three, the
[proof](PROOF.md) gives two sufficient conditions. Either three vertices
meet all triples, or no vertex belongs to four triples that are otherwise
pairwise disjoint. Neither condition limits the size of the ground set.

The proof also narrows the search for a counterexample. One would have
to find a family of triples in which every vertex has even degree and
distinct triples share at most one vertex. Half of each degree gives the
capacity to test in the original clutter. The proof gives additional
minimality and covering conditions.

The unrestricted rank-three case and the general replication conjecture
remain open. [Sources and audit](AUDIT.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/2448)
· [ProofAtlas rank 282](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc)
