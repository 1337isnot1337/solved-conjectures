# An amenable locally compact group that is not elementary

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Wesolek’s *elementary* groups are the totally disconnected locally compact second countable groups that can be built from profinite groups and countable discrete groups by extensions, closed subgroups, quotients and directed unions of open subgroups. Wesolek asked whether every amenable totally disconnected locally compact second countable group is elementary. The question is [Problem 9.6](https://arxiv.org/pdf/1801.05187#page=8) in the list of Caprace and Monod. [Problem 19.107 of the Kourovka Notebook](https://arxiv.org/abs/1401.0300) asks the corresponding question for all locally compact groups, starting from compact groups and discrete amenable groups.

**Answer.** No to both. For every prime $`p`$ there is a compactly generated amenable totally disconnected locally compact second countable group that is not elementary and has an open pro-$`p`$ subgroup.

The proof shows that such a group exists. It does not describe one.

## What stays open

Let $`\mathcal S`$ be the class of compactly generated, topologically simple, non-discrete, totally disconnected locally compact groups. The notes under both problems point out that an amenable member of $`\mathcal S`$ would give the same answer. Whether such a group exists remains open.

[Problem 9.2](https://arxiv.org/pdf/1801.05187#page=8) asks whether every non-elementary totally disconnected locally compact second countable group has a closed subgroup with a Hausdorff quotient in $`\mathcal S`$. Corollary 3 shows that if the answer is yes, then for each prime $`p`$ there is an amenable member of $`\mathcal S`$ with a compact open pro-$`p`$ subgroup.

## Idea of the proof

Every elementary group has a decomposition rank, a countable ordinal that measures how many steps are needed to build it. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/amenable-non-elementary-group/PROOF.md) has two parts.

First, there are amenable elementary groups of arbitrarily large countable rank. This follows [a preprint by Henriksson](https://doi.org/10.5281/zenodo.24958276) of 8 December 2026 on elementary groups of large rank. One step is changed so that the groups are amenable, and all steps are proved again.

Second, the ranks would be bounded if all amenable groups were elementary. The groups are treated as points of a standard Borel space. The relation that compares a group with the smaller groups in its decomposition is analytic, and it would be well-founded. By the Kunen–Martin theorem such a relation has countable rank. This contradicts the first part. Wesolek and Williams used [the same idea](https://arxiv.org/abs/1410.0975) for discrete groups.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the ten numbered results from Theorem 1 through Lemma 10 without taking any published theorem as a hypothesis. The proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/amenable-non-elementary-group/AUDIT.md) records the independent internal readings and the search for earlier work.
