# Sources and verification for the simple group with non-closed inner automorphisms

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

Problem 5.4 on [page 3](https://arxiv.org/pdf/1801.05187#page=3) of P.-E. Caprace and N. Monod, *Future directions in locally compact groups*: “Can a group G in 𝒮 be such that Inn(G) is not closed in Aut(G)?” In that paper 𝒮 is the class of non-discrete compactly generated tdlc groups that are topologically simple. The automorphism group carries the Braconnier topology, as in Appendix I of their paper [*Decomposing locally compact groups into simple pieces*](https://arxiv.org/abs/0811.4101).

The proof gives a group in 𝒮 for which Inn(G) is not closed. So it answers the question as stated.

## Results used from the literature

* Closed subgroups of free pro-p groups are free pro-p (Ribes and Zalesskii, [*Profinite groups*](https://doi.org/10.1007/978-3-642-01642-4), Corollary 7.7.5).
* Serre’s theorem that a torsion-free pro-p group with a free pro-p open subgroup is free pro-p ([Topology 3, 1965](https://doi.org/10.1016/0040-9383(65)90006-6)).
* The automorphism group of a second countable locally compact group is Polish (Caprace and Monod, Appendix I), and the open mapping theorem for Polish groups.
* Standard facts on amalgams, free groups and Haar measure.

## Relation to the preprint of Pezzullo

L. Pezzullo, [*A compactly generated, topologically simple locally compact group with a dense normal subgroup of index three*](https://hexagonmath.org/abs/2612.03077), 16 December 2026, treats Problem 5.3 of the same list. It does not discuss Inn(G). The present proof takes the following tools from it: a free basis that is permuted by an involution, commutators that multiply one basis element by a fixed element, detection of this element in finite quotients, and a maximal proper closed normal subgroup. The new point is that a smaller compact group is open, so that there are elements outside it whose conjugations converge to the identity. The proof does not depend on results of the preprint.

## A second proof

The entry on [infinite sticky subgroups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sticky-subgroups-not-open/README.md) by the same project treats a different question. Its group also has inner automorphisms that do not form a closed subgroup, and the proof of this is independent of the one here. Problem 5.4 should be counted once only.

## Mathematical readings

Two independent Claude sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/PROOF.md) by hand. Neither found a gap. One of them also compared the statement with Problem 5.4 in the source. They did not check the cited theorems or the comparison with Pezzullo’s preprint.

They read the version with SHA-256 `ae1c327cb878b120fd59f2156d6a7baa2c9757902fcf3516f2a25f2648beb4c3`, which is the published text.

These are internal readings of the mathematics. They do not judge priority. The proof uses no computation.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer. It covered Hexagon, DataCite with Zenodo, the public Kiwi collection, the Omega Institute tracker, this repository and web searches. It also covered the paper of Caprace, Reid and Wesolek on [dense locally compact subgroups](https://arxiv.org/abs/1706.07317), which studies normal dense embeddings in general and gives no example of this kind. Later or unindexed answers could have been missed.
