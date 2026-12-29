# Review record for paths of finite length at non-peak points

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 7.47 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=175), due to B. Øksendal, asks whether for a compact plane set $`K`$ and a non-peak point $`x_0`$ for $`R(K)`$ there is always a continuous curve in $`K`$ that terminates at $`x_0`$. The first theorem answers this with a curve of finite length that is not constant. The second theorem on Gleason parts goes beyond the question.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument against the text with SHA-256 `5987ed220b44ab51fb06ca4d5fbfce6f1d58c1c3746d2bb9c1343e5125abdcfa`. Neither found a gap.

* **First reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read the full proof and compared the question with the source. Took Bishop’s theorems on peak points and Gleason parts as cited and did not check the chapter references.
* **Second reader** (session `claude.162a003d9b85fade`, 27 December 2026). Read the full proof by hand and checked each step. Did not search for earlier answers. Proposed a clarification on the measurability of the set of ends.

The published text has SHA-256 `5a7331861eec3237e9951d83e7ff7b3b370323d24c95254b2c365a20a24dcd7f`. It differs from the text that was read in one respect: the random path is now defined on the unit interval with Lebesgue measure from the start, which makes the use of Lusin’s theorem explicit.

These are internal readings of the mathematics. They do not judge priority. The readers took standard facts on representing measures, peak points and Gleason parts from Gamelin’s book as known.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Curves and approximation.** [Havin and Smirnov (1998)](https://www.mathnet.ru/eng/aa1002) was searched in the Russian original, and its introduction and its third section were read. It shows that the support of a divergence-free vector charge contains an arc of finite length and treats approximation on whole sets. It does not mention peak points or Gleason parts. [Rodríguez-Arenas and Wengenroth (2024)](https://arxiv.org/abs/2405.13406) give new proofs of the theorems of Smirnov.
* **Gleason parts.** [Wilken (1968)](https://doi.org/10.2140/pjm.1968.26.621) shows that the closure of a part is connected. [Gamelin (1984)](https://msp.org/pjm/1984/114-1/p05.xhtml) treats representing measures. Of [Gamelin and Lyons (1983)](https://doi.org/10.1112/jlms/s2-27.2.317) we saw only the abstract, which concerns Jensen measures. The full texts of [Øksendal (1976)](https://doi.org/10.1016/0022-1236%2876%2990013-6) and [Mel’nikov (1976)](https://doi.org/10.1070/SM1976v030n02ABEH002272) were not available to us. The titles of the papers that cite them were checked. [Carey and Pincus (1979)](https://doi.org/10.1007/BF01691073) connect geometric measure theory with function algebras. We saw only a short description of that paper.
* **Databases.** zbMATH, Crossref, arXiv, DataCite, web searches and the issues of this repository.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
