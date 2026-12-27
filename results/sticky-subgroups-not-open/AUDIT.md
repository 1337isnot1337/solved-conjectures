# Sources and verification for the infinite sticky subgroup

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

Question 3 on [page 16](https://arxiv.org/pdf/0810.2060#page=16) of Y. Barnea, M. Ershov and T. Weigel, *Abstract commensurators of profinite groups*, Trans. Amer. Math. Soc. 363 (2011), 5381–5417: “Let G be a profinite group with a compactly generated topologically simple envelope. Is it true that every infinite sticky subgroup of G is open?” Sticky subgroups are defined on page 15 for profinite groups with trivial virtual centre. Theorem 4.8 of that paper shows that the profinite groups in the question have this property.

The proof gives a counterexample for every prime p. So it answers the question as stated.

## Results used from the literature

* Thompson’s group V is finitely generated and simple ([Cannon, Floyd and Parry](https://doi.org/10.5169/seals-87877)).
* A group with a commensurated profinite subgroup has a group topology for which this subgroup is open, if conjugation is continuous near 1 (Bourbaki, [*General Topology*](https://doi.org/10.1007/978-3-642-61701-0), Chapter III, §1.2).
* Theorem 4.8 of Barnea, Ershov and Weigel on trivial virtual centres.
* Only for the remark on inner automorphisms: the automorphism group of a second countable locally compact group is Polish (Caprace and Monod, [*Decomposing locally compact groups into simple pieces*](https://arxiv.org/abs/0811.4101), Appendix I), and the open mapping theorem for Polish groups.

## Relation to earlier work

* L. Pezzullo, [*A compactly generated, topologically simple locally compact group with a dense normal subgroup of index three*](https://hexagonmath.org/abs/2612.03077), 16 December 2026, answers Problem 5.3 of Caprace and Monod. Section 10.2 of the preprint gives an infinite compact subgroup that is not open and is commensurated by the whole simple group. Sticky subgroups have to be commensurated by the abstract commensurator, which can be larger. The preprint does not discuss this, so it does not answer Question 3. The present proof uses nothing from it.
* Problem 5.4 of Caprace and Monod is the subject of [another entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/README.md) of the same project, with a different group. The present construction gives a second proof. The two entries should not be counted as two answers to Problem 5.4.

## Mathematical readings

Two independent Claude sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sticky-subgroups-not-open/PROOF.md) by hand. Neither found a gap. Both compared Question 3, the definition of sticky subgroups and Theorem 4.8 with the source.

They read the version with SHA-256 `c54efd384b60b2d92878e12c00b122186ff5fced4793d34abea64a6577fcb82c`, which is the published text.

These are internal readings of the mathematics. They do not judge priority. The proof uses no computation.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Indexes.** Hexagon, DataCite with Zenodo, arXiv, the public Kiwi collection, the Omega Institute tracker, this repository and web searches.
* **Citing papers.** The papers that Semantic Scholar lists as citing the source. Eight of them were opened, among them the recent ones on arXiv, and the word “sticky” does not occur in them.
* **Missing.** GitHub code search refused requests because of its rate limit, and OpenAlex was not available.

Later or unindexed answers could have been missed.
