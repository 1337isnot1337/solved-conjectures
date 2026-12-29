# Conforti–Cornuéjols replication in rank three

**Status:** Partial result on an open problem.

**Lean status:** partial. The reduction and the three sufficient conditions have a [Lean proof](FORMALIZATION.md) that takes the published packing-implies-idealness theorem as an explicit hypothesis. Written proof with an author audit and a [second Codex review](https://github.com/1337isnot1337/solved-conjectures/pull/2482#issuecomment-7718531160). No external refereeing.

Can integer vertex capacities always be handled by testing ordinary disjoint
packing on every minor? For clutters with edges of size at most three, the
[proof](PROOF.md) gives two conditions for arbitrary ground-set size. Either three vertices
meet all triples, or no vertex belongs to four triples that are otherwise
pairwise disjoint. The theorem also covers all ground sets of at most
15 vertices in this rank.

The proof also narrows the search for a counterexample. One would have
to find a family of triples in which every vertex has even degree and
distinct triples share at most one vertex. Three triples cannot
meet in pairs at three different vertices. Half of each degree gives the
capacity to test in the original clutter. The proof gives additional
minimality and covering conditions.

**Later work.** [Matteo Fischetti, version 3](https://zenodo.org/records/25509188/files/conforti_cornuejols_partial_progress.pdf#page=1) credits the
three sufficient conditions above. [Theorem 4.10](https://zenodo.org/records/25509188/files/conforti_cornuejols_partial_progress.pdf#page=37) sharpens
the bounds on a potential obstruction in the paper’s Setup B under
tie-breaks (1)–(3). For rank three and $`d=2`$ it gives $`m\ge6`$,
$`t\ge8`$ and $`N_w\ge24`$ in that notation. The author labels the
manuscript an unverified AI-generated preprint. Its description of the
project’s written proof predates the [partial Lean proof](FORMALIZATION.md).

The unrestricted rank-three case and the general replication conjecture
remain open. [Sources and audit](AUDIT.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/2448)
· [ProofAtlas rank 282](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc)
