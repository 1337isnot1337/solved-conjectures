# Sources and verification for the primitive groups that are not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

Question 1.13 on [page 7](https://arxiv.org/pdf/2108.02952#page=7) of C. Reid, *A class of well-founded totally disconnected locally compact groups*: “Let G be a primitive closed subdegree-finite group. Must G be 𝒮-well-founded? What if we also assume G is in 𝒮 and/or one-ended?”

One group has all the properties in the question and is not 𝒮-well-founded. So the answer is no with both extra conditions, with each of them alone, and with neither.

## Results used from the literature

* Reid’s paper: Definition 1.2, Lemma 2.18, Lemma 4.7(i), Theorem 4.8 with its proof, and Theorem 4.14(ii).
* A. Minasyan, [*On residualizing homomorphisms preserving quasiconvexity*](https://arxiv.org/abs/math/0406126), Theorem 1 and Lemma 1.1, which extend work of Ol’shanskii on quotients of hyperbolic groups.
* Wesolek, [*Elementary totally disconnected locally compact groups*](https://arxiv.org/abs/1405.4851), Lemma 4.12, and Reid and Wesolek, [*Dense normal subgroups and chief factors in locally compact groups*](https://arxiv.org/abs/1601.07317), Proposition 3.5.
* Caprace and Monod, [*Decomposing locally compact groups into simple pieces*](https://arxiv.org/abs/0811.4101), Corollary 4.1.
* Tits’ theorem on simple groups of tree automorphisms with the independence property, and Serre’s theory of groups acting on trees.
* Standard facts on CAT(0) square complexes from the book of Bridson and Haefliger and from Chepoi’s paper on median graphs, and the theorem of Krön and Möller that a group has as many ends as its rough Cayley graph.

## Mathematical readings

A Codex session and a Claude session that took no part in the work read the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/primitive-group-not-well-founded/PROOF.md) by hand. The Codex session read [an earlier version](https://github.com/1337isnot1337/solved-conjectures/blob/3ad91f2acc497d93e3315aa85c69c7f1a793ed2b/research/primitive-group-not-well-founded/PROOF.md) in full and asked for corrections in Lemmas 5 and 6 and for more precise wording in statement (3.6) and in Step 2 of Lemma 10. It then checked the changes. The Claude session read the corrected version in full and compared the facts taken from Reid’s and Minasyan’s papers with these sources. Neither found a gap in the corrected version.

The corrected version has SHA-256 `c612a6d635afb02391f02b20fc30636f269207f56ba06eb646587fcf4a415d03`. It is the published text.

These are internal readings of the mathematics. They do not judge priority.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer. It covered arXiv, Hexagon, DataCite with Zenodo, OpenAlex, the public Kiwi collection, the Omega Institute tracker, GitHub issues and web searches. The closest result is in Reid’s paper: Theorem 1.7 there shows that groups with the independence property and primitive local actions are well-founded. Later or unindexed answers could have been missed.
