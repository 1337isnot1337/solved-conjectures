# Sources and verification for the dense normal subgroup

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The question is Problem 3.2 on [page 2](https://arxiv.org/pdf/1801.05187#page=2) of *Future directions in locally compact groups: a tentative problem list* by Caprace and Monod. It asks whether a hereditarily just infinite profinite group can have a proper dense normal subgroup. Read literally, the integers inside the $`p`$-adic integers already are an example. The answer here is for groups that are not virtually abelian.

The result of Nikolov and Segal quoted in the proof is [Corollary 1.15](https://arxiv.org/pdf/1102.3037#page=7) of *Generators and commutators in finite groups; abstract quotients of compact groups*. It explains why an example has to be infinitely generated. The construction does not use it.

## Results used from the literature

* Dirichlet’s theorem on primes in arithmetic progressions.
* Schreier’s bound for the number of generators of a subgroup of finite index.
* Baire’s theorem for compact spaces.

## Mathematical readings

Two independent sessions that took no part in the work, one Codex and one Claude, read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/just-infinite-dense-normal-subgroup/PROOF.md) and tried to break it. The second one derived every step again by hand. Both found no gap.

They read the version with SHA-256 `0c3fb4fc13f9193d6bd843371e9a93789f2fd91d7cb06f5c2f23a3c4a4ba831b`. The published text differs in two places, where the first reader suggested clearer wording. In Lemma 1 it says that there are at least $`m`$ functionals and that any set of them is linearly independent. In Section 4 it says which subgroup the cosets belong to.

These are internal readings of the mathematics. They do not judge priority.

## A small computation

A [program on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/4b3d897238fdf75b66b2e1695951b824ab72dd80/research/just-infinite-dense-normal-subgroup/check_stage.py) builds the first stage of the construction for the primes 3, 7 and 29 with $`\kappa=1`$ and $`\kappa=2`$. With exact arithmetic it tests the module rules, property (a) and the invariant functionals of Lemma 1 on random samples. All tests passed. This covers only small cases, and the proof does not depend on it.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Neighbouring results.** A [paper of 16 December 2026](https://hexagonmath.org/abs/2612.03077) answers Problem 5.3 of the same list, on dense normal subgroups of simple locally compact groups. An example by [Correia](https://doi.org/10.5281/zenodo.24796444) has infinite abelianization, so the group is not just infinite.
* **Indexes.** arXiv, Hexagon, DataCite with Zenodo, GitHub issues and code, the *Kourovka Notebook*, web searches and public collections of machine-assisted proofs gave nothing further.
* **Missing.** Semantic Scholar and OpenAlex refused the requests because of their rate limits, so the list of papers that cite the source was not checked there.

Later or unindexed answers could have been missed.
