# Sources and verification for the group without uniformly recurrent subgroups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The question is the second sentence of Problem 9.5 on [page 8](https://arxiv.org/pdf/1801.05187#page=8) of *Future directions in locally compact groups: a tentative problem list* by Caprace and Monod. The first sentence asks for a characterisation of these groups. It is not answered.

The example is second countable, so Wesolek’s definition of elementary groups applies to it as it stands.

## Results used from the literature

* Section 3, Lemma 1 and Section 4 of the [proof on simple elementary groups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/PROOF.md) in this repository, for the wreath powers and the limit. The assumption there that the starting group is elementary is used only to show that the new groups are elementary.
* Wesolek, [*Elementary totally disconnected locally compact groups*](https://arxiv.org/abs/1405.4851), Theorem 1.3 and Proposition 6.3, for the closure properties of the class and for $`\mathrm{PSL}_2(\mathbb Q_p)`$.
* Serre, *Abelian $`l`$-adic representations and elliptic curves*, Chapter IV, 3.4, Lemma 3, on closed subgroups of $`\mathrm{SL}_2(\mathbb Z_p)`$ for $`p\ge5`$.
* Cannon, Floyd and Parry, [*Introductory notes on Richard Thompson’s groups*](https://doi.org/10.5169/seals-87877), Section 4, for the commutator subgroup of $`F`$.

## Mathematical readings

Two independent sessions that took no part in the work, one Codex and one Claude, read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-urs/PROOF.md). Neither found a gap in the proof of the theorem.

They read the version with SHA-256 `3082f861499deacde9dd5f460bba96fb4999065f398a29d7591ac4537a43d8aa`. The published text differs in three places.

* The first reader found that Remark 4 in Section 6 claimed too much for other starting groups. It now says that $`S`$ is not elementary if the starting group is not elementary. The theorem does not use this remark.
* As the second reader suggested, Step 5 of Section 4 now says that the argument is made for each of the two values of $`c`$.
* The link to the other proof points to its published copy, and its Lemma 4 and Proposition 5 are cited in words.

These are internal readings of the mathematics. They do not judge priority. The proof uses no computation.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Neighbouring results.** [Le Boudec and Matte Bon](https://arxiv.org/abs/1709.06733) constructed the first groups of this kind that are not discrete.
* **Indexes.** arXiv, Hexagon, DataCite with Zenodo, OpenAlex, GitHub issues and web searches gave nothing further. The papers that Semantic Scholar lists as citing Le Boudec and Matte Bon were judged mostly by title.

Later or unindexed answers could have been missed.
