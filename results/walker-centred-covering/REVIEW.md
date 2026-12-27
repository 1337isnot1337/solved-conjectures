# Review record for Walker's covering problem

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 7.53 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=177) gives a compact set $`E`$ and for each $`x\in E`$ an interval, or a dilate of a fixed symmetric convex body $`K`$, centred at $`x`$. It asks for which $`c`$ one can always find disjoint ones of total measure at least $`c|E|`$. Theorem 1 answers this completely on the line. Theorem 2 gives the best constant in $`\mathbb R^n`$ up to a factor $`O(n\log n)`$ in terms of the packing density of $`K`$. The exact value for $`n\ge2`$ is not determined.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument against the text with SHA-256 `11a27e890150b3dfedef55a39961d1110f370a8eb475813c92ef462470ec6e44`. Neither found a gap.

* **First reader** (session `claude.a9b652054d6bd62d`, 27 December 2026). Read Sections 1 to 4. Did not check the cited theorems at the source.
* **Second reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof and compared the question and Melas’s constant with the sources. Asked for four small precisions.

The published text has SHA-256 `5d692da7adb05a808e00bebc56c7a99a6d0a89cb2fb3fd113522b9a8c9594fb6`. It differs from the text that was read in the four precisions: symmetry about the origin, $`c(K)`$ as a supremum, $`0<\beta<1`$, and how to get a periodic packing. It also mentions the preprint of Peng, Tang and Zheng, which this reader pointed out. One less-than sign is written in another way for GitHub.

These are internal readings of the mathematics. They do not judge priority.

## Numerical checks

These are not part of the proof. For 150 random families of point masses on the line, with $`E`$ the set where the maximal function is at least 1, the ratio of the best disjoint total length to $`|E|`$ was never below 0.77. The proof gives the lower bound 0.638 for all families.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Papers read.** [Walker’s paper](https://doi.org/10.1017/S0013091500010464), the introductions of Melas’s papers in the [Annals of Mathematics](https://doi.org/10.4007/annals.2003.157.647) and in [Arkiv för Matematik](https://doi.org/10.1007/BF02390819), and [Dall’Ara’s paper](https://arxiv.org/abs/2510.06817) on Radó’s covering problem for unions of cubes. None of them states the best constant for Walker’s question. The [2026 survey of Dall’Ara and Dumitrescu](https://arxiv.org/abs/2604.17509) treats unions of cubes and balls and mentions neither Walker nor maximal functions.
* **Databases.** zbMATH, DataCite, arXiv, web searches and the issues of this repository contain no answer.
