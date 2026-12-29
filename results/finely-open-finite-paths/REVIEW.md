# Review record for paths of finite length to the boundary of a finely open set

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 7.50 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=176), due to T. Lyons and B. Øksendal, asks whether the theorem of Brelot and Choquet on boundary points that can be reached by paths of finite length holds for finely open sets and the Keldysh measure. The theorem answers this for every finely open set in $`\mathbb R^n`$, $`n\ge2`$, whose complement is not polar.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument. Neither found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof with SHA-256 `759c2fd0ce4475dcaa303549bf2d31032080303ea35da51c76aa0a77bb97fa65` and compared the question with the source. Took standard potential theory and Hunt’s approximation theorem as cited. Proposed the argument with a Borel null cover in the reduction to bounded sets.
* **Second reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read the full proof with SHA-256 `a56f72268693bb07a3f97cd16b7988075c99733410362ee99d2820edcec8ecc8`, which contains that argument, and compared the question with the source. Took classical fine potential theory as cited. Proposed the explanation why the end of the path lies outside the set.

The published text has SHA-256 `078fb6e192e76419d53a4a1d2aab1326a6b01dd30322b4a5c9ff39c7adce1bf4`. After the second reading, the authors explained in Section 2 why the end of the path lies outside the set and referred to that explanation in Section 5. In the definition of accessibility, only the word “accessible” is italicized so that GitHub renders the next formula.

These are internal readings of the mathematics. They do not judge priority. The readers took standard facts of potential theory and Hunt’s theorem on the approximation of hitting times as known.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Open sets.** [Brelot and Choquet (1951)](https://doi.org/10.5802/aif.38) is the theorem that the question refers to.
* **Finely open sets.** [Eremenko, Fuglede and Sodin (1992)](https://doi.org/10.1007/BF01789240), Lemma 3, treats continuous paths without a bound on the length. T. Lyons’s thesis treats polygonal paths between two points of a finely open set and not the boundary. [Øksendal (1981)](https://doi.org/10.2140/pjm.1981.95.179) treats sets of harmonic measure zero.
* **Citations.** The papers that cite Brelot and Choquet, Fuglede (1980) and Øksendal (1981) in Semantic Scholar, by title.
* **Databases.** Crossref, DataCite, web searches and the issues of this repository.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
