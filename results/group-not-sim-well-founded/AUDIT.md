# Sources and verification for the group that is not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

Question 1.14 on [page 7](https://arxiv.org/pdf/2108.02952#page=7) of C. Reid, *A class of well-founded totally disconnected locally compact groups*: “Is every t.d.l.c.s.c. group [Sim]-well-founded?” Here t.d.l.c.s.c. means totally disconnected, locally compact and second countable.

## Results used

* From Reid’s paper: Definition 1.3, the definition of property (S) in Section 2.3, Lemma 2.18, Lemma 4.7(i), Theorem 4.8 and Theorem 4.14(ii).
* The construction and Sections 3 to 6 of the [proof for the group without simple sections](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-simple-sections/PROOF.md), which has its own [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-simple-sections/AUDIT.md). If that construction failed, this result would fail too.

## Mathematical readings

A Codex session and a Claude session that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/group-not-sim-well-founded/PROOF.md) by hand. Neither found a gap. Both compared the facts that it uses with Reid’s paper and with the earlier proof. The Codex session asked for the first two changes listed below.

Both read [the version](https://github.com/1337isnot1337/solved-conjectures/blob/b75453f6546b481167baf6d8be620e801127cc55/research/group-not-sim-well-founded/PROOF.md) with SHA-256 `ea7d1869565f2d6696d8bf565c0a1ad6fc8b62c27a49e926a8d5e8e153316392`. The published text differs from it only in wording and links. Section 1 now says that elementary groups are disregarded when $`[\mathrm{Sim}]`$ is called the largest choice, Remark 1 names the group $`H`$ whose subgroups $`H_n`$ it describes, two phrases about Reid are shorter, and the links lead to the published version of the earlier proof.

The published proof has SHA-256 `cfd430901d3ff6a4f74a7d61e586e0d6324fa048b36b53f6c47ecb89be679a7c`.

These are internal readings of the mathematics. They do not judge priority.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer. It covered arXiv, Hexagon, DataCite with Zenodo, OpenAlex, the Omega Institute tracker, GitHub issues and web searches. OpenAlex lists no work that cites Reid’s paper. Later or unindexed answers could have been missed.
