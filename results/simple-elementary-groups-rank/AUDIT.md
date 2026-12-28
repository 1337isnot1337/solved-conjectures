# Sources and verification for simple elementary groups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The question is the second sentence of Problem 9.3 on [page 8](https://arxiv.org/pdf/1801.05187#page=8) of *Future directions in locally compact groups: a tentative problem list* by Caprace and Monod: “Are they all of rank 2?” It refers to the elementary groups that are topologically simple. The first sentence asks for a characterisation of these groups. The proof does not give one.

## Results used from the literature

* Wesolek, [*Elementary totally disconnected locally compact groups*](https://arxiv.org/abs/1405.4851), Theorem 1.3, for the closure properties of the class.
* Reid and Wesolek, [*Dense normal subgroups and chief factors in locally compact groups*](https://arxiv.org/abs/1601.07317), Proposition 3.5, Lemma 3.13 and Corollary 3.21, for the rank.
* Cannon, Floyd and Parry, [*Introductory notes on Richard Thompson’s groups*](https://doi.org/10.5169/seals-87877), Section 4, for the commutator subgroup of $`F`$.
* Bourbaki’s criterion for extending a group topology from a subgroup.

The remark on larger ranks also uses the [Main Theorem of e Silva](https://arxiv.org/abs/2310.13239). The remark on arbitrarily large countable ranks depends on [a preprint by Henriksson](https://doi.org/10.5281/zenodo.24958276) that calls itself a draft in need of review, and it is stated as conditional.

## Mathematical readings

Two independent sessions that took no part in the work, one Codex and one Claude, read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/PROOF.md) and compared the cited statements with their sources. Both found no gap. The second one did not check Remark 1 in Section 5, which the theorems do not use.

They read the version with SHA-256 `726bd857623d5b8eeeef104c0892b3e6cb24c008fd9fbbba25049a6a43243544`. The published text differs in one sentence. As the second reader suggested, (E1) now says which closure property is part of the definition of the class.

These are internal readings of the mathematics. They do not judge priority.

## A small computation

A [program on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/ae691bc04f72f0ada1011e1ef57bf20d6420fd2c/research/simple-elementary-groups-rank/check_labels.py) tests the label formulas of Section 3, the commutator identity and the conjugation step of Proposition 5 on random permutations with three levels. All 150 rounds passed. It does not test the topology, the dense order or the limit, and the proof does not depend on it.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer to the question.

* **Neighbouring results.** [Henriksson’s preprint](https://doi.org/10.5281/zenodo.24958276) of 8 December 2026 answers Problem 9.1 of the same list, on the supremum of the ranks. It does not discuss simple groups. The [2025 thesis of e Silva](https://openresearch.newcastle.edu.au/articles/thesis/Elementary_topological_groups/29016455) constructs characteristically simple groups of large rank that are not simple.
* **Indexes.** arXiv, Hexagon, DataCite with Zenodo, GitHub issues, the *Kourovka Notebook* and web searches gave nothing further. OpenAlex lists 45 papers that cite Wesolek’s article, 15 that cite Reid and Wesolek and 14 that cite the problem list. They were judged mostly by title.
* **Missing.** GitHub code search refused most requests because of its rate limit.

Later or unindexed answers could have been missed.
