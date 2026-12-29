# Review record for the unbranched level curve of infinite length

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 5.70 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=112), due to Barth and Clunie, asks whether a bounded analytic function in the unit disc can have an unbranched level set component of infinite length. The theorem gives such a function. Its whole level set $`\{|f|=c\}`$ contains no zero of $`f'`$, so no component of this level set branches.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument. Neither found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the text with SHA-256 `5a27a3236d420db2cfa2e46299a94a6990e8b54704073b986f3ede13546ccd63` in full, with the maximum principle, the two operations, the order of the choices and the count of intervals. Asked for two small precisions.
* **Second reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read the published text in full, with the maximum principle, both operations, the order of the choices, the limit function and the infinite length, and compared the question with the source.

The published text has SHA-256 `700e613b674effcf242152c2e0f65d0b2c609bce4ad37ffc923cf3a25c0babc1`. It differs from the first reader’s text in two remarks that this reader suggested. One says how the change of the function is understood at the points where both functions are infinite, and the other fixes values at the ends of steps. Two less-than signs are written in another way for GitHub.

These are internal readings of the mathematics. They do not judge priority.

## Numerical checks

These are not part of the proof. For three values of $`\theta`$ between 0.001 and 0.05 the function in Lemma 3 was at least 1.29 in the first region and at most $`-0.90`$ in the second. The lemma needs $`\pm0.5`$. The starting function was below $`-9y`$ on the paths of Lemma 5 for $`6\le n<20`$, and the lemma needs $`-2y`$. For one example of each operation with 50, 200 and 800 cells the changes far away and close to the interval agreed with Lemmas 2 and 4.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **The original paper.** We could not get the full text of the [1982 paper of Barth and Clunie](https://doi.org/10.1090/S0002-9939-1982-0660605-9). We used its abstract and the statement in the problem list, which says that their component is highly branched. The one paper listed as citing it in Semantic Scholar is an obituary of Clunie.
* **Databases.** zbMATH, arXiv, DataCite, web searches and the issues of this repository. The other papers on level sets of infinite length that we found, by Piranian and Weitsman, Belna, Cohn, Piranian and Stephenson, Campbell, and Jones, are from 1978 to 1982. We know them only through search results and did not read them.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
