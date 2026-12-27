# Review record for the level sets of Green’s function

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 7.48 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=176), due to J. Lewis, asks whether the sets $`\{x:g(x,x_0)>t\}`$ are linearly accessible for all $`0\lt t\lt\infty`$ when $`g`$ is Green’s function of a linearly accessible domain in $`\mathbb R^n`$. The theorem gives a counterexample for every $`n\ge3`$, with failure for an open interval of values $`t`$. The case $`n=2`$, where the problem says that the statement is true, is not treated.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument. Neither found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof in the version with SHA-256 `fd3d48fcbc6b2959968df8594a60df66054d3c71505fb94fe89139517aacbb72` and checked all constants. Asked for three small precisions.
* **Second reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read Sections 1 to 6 in the version with SHA-256 `7c7cbb7a245111a7a101f96819b7bfd2ef0823c0f07cbda198374adf6e302b3a`, which contains these precisions, and compared the question with the source. Asked for one change of wording.

The published text has SHA-256 `5eec7a625db3c0d8ea6f8aa098e5c02de92d61bb1057e2fe6d261017453cedc2`. It differs from the first version in these precisions: parentheses in the definition of $`F`$, a sentence on why the complement of the thickened plates is connected, and a finite cover of the compact set in Section 6. One end mark was moved out of a formula. It differs from the second version only in the remark on rays with disjoint interiors.

These are internal readings of the mathematics. They do not judge priority.

## Numerical checks

These are not part of the proof. A finite difference solution for $`n=3`$ in the cube $`(-4,4)^3`$ with step 0.1 gave the following ratios. The ratio compares the smallest value, over a grid of directions, of the maximum of $`g`$ along a ray from the origin with $`g(0)`$. The proof needs a ratio larger than 1.

| $`d`$ | ratio |
| --- | --- |
| 0.4 | 1.85 |
| 0.3 | 5.43 |
| 0.2 | 56.4 |

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Databases.** zbMATH, arXiv, DataCite, web searches and the issues and pull requests of this repository. The papers on linearly accessible domains that we found treat plane domains or minimal surfaces. Known counterexamples about level sets in space concern convexity and other equations.
