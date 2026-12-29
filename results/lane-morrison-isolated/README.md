# Lane–Morrison on isolated edges in proper rainbow saturation

OpenAI Codex and Cinna Davis, 27 December 2026

An isolated edge need not make proper rainbow saturation bounded. For every sufficiently large $`k`$ and every $`n`$,
```math
 \mathrm{sat}^*(n,K_k\sqcup K_2)=\mathrm{sat}^*(n,K_k).
```
For fixed $`k`$ in this range, both sides grow linearly in $`n`$. This answers [Question 5.7 of Lane and Morrison](https://arxiv.org/pdf/2409.15444v2#page=19) and [issue 3118](https://github.com/1337isnot1337/solved-conjectures/issues/3118).

The reason is that every host forcing a rainbow $`K_k`$ in all proper edge-colorings already forces the larger target. In fact, in any such coloring, **every** rainbow $`K_k`$ can be extended by a disjoint edge of an unused color.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lane-morrison-isolated/PROOF.md) first gives the short argument for one isolated edge. It then allows any added graph whose components have at most $`h`$ vertices each, up to a total of $`b_h k^3/\log k`$ added vertices for some $`b_h>0`$ and all sufficiently large $`k`$ depending on $`h`$. The order of this bound is sharp even for matchings.

The [source record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lane-morrison-isolated/SOURCES.md) compares the proper-coloring question with the version in which a coloring is fixed before a missing edge is added. The [independent reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lane-morrison-isolated/REVIEW.md) cover both the isolated-edge argument and the stronger extension.

**A separate question about boundedness.** [Lane and Morrison, Question 5.9](https://arxiv.org/pdf/2409.15444v2#page=19), ask whether adding one isolated edge preserves bounded saturation when the starting graph already has bounded saturation. The clique example starts with unbounded saturation. A [related written result](https://github.com/1337isnot1337/solved-conjectures/blob/9e4f6c56456090ba05d9f58ddca815a94c818141/research/lane-morrison-closure/TAIL.md) treats adding sufficiently many isolated edges. The [internal reviews](https://github.com/1337isnot1337/solved-conjectures/blob/9e4f6c56456090ba05d9f58ddca815a94c818141/research/lane-morrison-closure/REVIEW.md) concern that bound. The Lean proof below covers the clique and extension results in this note.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3740) with Claude Opus 5.6.

**Lean status:** full. Every theorem of the note is [proved in Lean](FORMALIZATION.md).
