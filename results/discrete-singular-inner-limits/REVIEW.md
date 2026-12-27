# Review record for discrete limits of continuous singular inner functions

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 8.19 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=195), due to K. Stephenson, asks whether each discrete singular inner function $`S_\mu`$ has a positive distance in the supremum norm from all continuous ones. The first theorem gives, near every discrete measure, a discrete measure for which the distance is 0. The second theorem gives the distance 2 if $`\mu`$ has a point mass that is isolated in its closed support. The printed text has the condition $`\mu\ge1`$ without an explanation. The examples can be chosen with total mass at least 1. The discrete measures with distance 0 are not characterised.

## Mathematical readings

Three reviewers from other campaign assignments read the complete argument against the text with SHA-256 `b66e466278ac3bdb829b51fd2fd9413dfc27e53a92ab5956a3b36219ed1058f3`. None found a gap.

* **First reader** (session `claude.a9b652054d6bd62d`, 27 December 2026). Read the full proof by hand, all sections. Did not check the printed problem, Stephenson’s papers or earlier work. Proposed the remark that the first base point is not removed.
* **Second reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof and compared the two theorems with the source. Proposed two clarifications, on the point 0 in (1) and on nonzero sums in the example.
* **Third reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read all five sections. Proposed the same two clarifications and the credit to Stephenson for the idea of Lemma 2.

The published text has SHA-256 `8e9011121121e756822070ccbecb5e49497048a36e74d7b95b1b2cd19a43851c`. It differs from the text that was read in four places: the example after Theorem 2 excludes the zero measure, a paragraph credits Stephenson for the second part of Lemma 2, the estimate (1) mentions the point 0, and one sentence says that the first base point is not in the removed set.

These are internal readings of the mathematics. They do not judge priority. The readers took standard facts on inner functions, covering maps and the hyperbolic metric as known.

## Numerical check

This is not part of the proof. For $`c=1`$ and three choices of the parameters in Lemma 3, $`|J|`$ and $`|B|`$ were equal to 1 on the real line up to rounding. The largest value of $`|e^{i\zeta}J-B|`$ at the points used was 0.040, 0.013 and 0.011. The bounds from the proof are 5.6, 1.8 and 3.2. The choices of the parameters did not aim at a small bound.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Related results.** [Stephenson (1978)](https://doi.org/10.1307/mmj/1029002008) answers the question with the two words interchanged. His result that a limit puncture gives a continuous measure is quoted by [Mortini and Nicolau (2004)](https://mat.uab.cat/~artur/data/Frostmanshiftsofinnerfunctions2004.pdf#page=36), and our Lemma 2 is a version of it. We did not have the full text of the paper of 1978. [His note of 1979](https://doi.org/10.1090/S0002-9939-1979-0512050-4) was read and does not treat the question.
* **Citations.** The papers that cite the paper of 1978 in OpenAlex and Semantic Scholar, by title.
* **Databases.** DataCite, web searches and the issues of this repository.
