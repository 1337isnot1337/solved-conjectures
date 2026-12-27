# Sources and verification for the amenable non-elementary group

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statements checked

* Problem 9.6 on [page 8](https://arxiv.org/pdf/1801.05187#page=8) of *Future directions in locally compact groups: a tentative problem list* by Caprace and Monod, who attribute it to P. Wesolek. The question is about second countable totally disconnected groups. Theorem 1 answers it.
* Problem 19.107 of the [Kourovka Notebook](https://arxiv.org/abs/1401.0300), also by P. Wesolek. Its class of locally compact groups starts from compact groups and discrete amenable groups. Theorem 1 answers it together with Proposition 2, which says that totally disconnected second countable groups in this class are elementary.

## Results used from the literature

* Henriksson, [*Elementary totally disconnected locally compact groups of arbitrarily large countable decomposition rank*](https://doi.org/10.5281/zenodo.24958276), a preprint of 8 December 2026. The construction in Sections 3 to 6 follows it, with a different Lemma 7. The preprint calls itself a draft in need of review. The proof here does not depend on it, because every step is proved again.
* Wesolek, [*Elementary totally disconnected locally compact groups*](https://arxiv.org/abs/1405.4851), Lemma 4.12 and Theorems 1.3 and 1.4, and Reid and Wesolek, [*Dense normal subgroups and chief factors in locally compact groups*](https://arxiv.org/abs/1601.07317), Proposition 3.5, for the rank and the closure properties.
* Kechris, [*Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4), Section 12 and Theorem 31.1, for the space of closed subgroups and the Kunen–Martin theorem.
* Standard theorems of Kakutani and Kodaira, of Gleason and Yamabe, Reiter’s condition for amenability, and Bourbaki’s criterion for extending a group topology.

Wesolek and Williams used [descriptive set theory](https://arxiv.org/abs/1410.0975) in the same way for discrete elementary amenable groups.

## Mathematical readings

A Codex session and two Claude sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/amenable-non-elementary-group/PROOF.md) by hand. None of them found a gap. The Codex session also compared the two questions and the quoted facts on elementary groups with the sources.

They read [the version](https://github.com/1337isnot1337/solved-conjectures/blob/c2951943fb3043769d91f4353c3ea39d57d1477e/research/amenable-non-elementary-group/PROOF.md) with SHA-256 `a0b267f98cb3c9487870f27cd71c2d974043c9aed93b85cba71fd41c1e164011`. The published text differs from it in five places, where it says more about steps that the readers had checked: the generating set in the construction of the group $`C`$, discrete groups, quotients and directed unions in the proof of Proposition 2, and the orbit count in the last section. Inverse limits are also written as $`\lim_{\leftarrow}`$, which the site can display.

These are internal readings of the mathematics. They do not judge priority. The proof uses no computation.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Neighbouring results.** Henriksson’s preprint does not discuss amenability. [A paper by Pezzullo](https://hexagonmath.org/abs/2612.03077) of December 2026 constructs a compactly generated simple group with a dense normal subgroup of index three, which is a different question.
* **Indexes.** arXiv, Hexagon, DataCite with Zenodo, the Omega Institute tracker, OpenAI’s manuscript list, GitHub issues and repositories, the current text of the *Kourovka Notebook* and web searches gave nothing further. The papers that OpenAlex lists as citing the problem list and Wesolek’s article were judged mostly by title.

Later or unindexed answers could have been missed.
