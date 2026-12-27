# Sources and verification for unimodal level Hilbert functions

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statements checked

[Zanello, Question 6, page 7](https://arxiv.org/pdf/math/0505678#page=7) asks for the maximum type $`t_0`$ such that all level h-vectors of codimension three and type at most $`t_0`$ are unimodal. The paper appeared in [Journal of Algebra 305 (2006), 949–956](https://doi.org/10.1016/j.jalgebra.2006.07.009). [Weiss, Table 1, page 12](https://arxiv.org/pdf/0708.3354#page=12) lists all pairs of codimension and type and marks $`(3,2),(3,3),(3,4),(4,1),(4,2)`$ as unknown. Both work with standard graded Artinian algebras whose socle lies in the last degree. Weiss assumes an algebraically closed field of characteristic zero.

| Pair in Weiss’s table | Status in this note |
| --- | --- |
| $`(3,2)`$ | unimodal, new proof of a [known result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md) |
| $`(3,3)`$ and $`(3,4)`$ | unimodal, new |
| $`(4,2)`$ | not always unimodal, new |
| $`(4,1)`$ | not treated, see the [preprint](https://doi.org/10.5281/zenodo.25493846) for characteristic zero |

## Mathematical readings

Two independent Codex sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-unimodality/PROOF.md) and tried to break it. Both passed both theorems and compared the questions with the two sources. They read the version with SHA-256 `39639f0e8e5ebced2a1bf2bd6ae7a91e8c5db9f78bc7fd1d19bf9cd6efbde0a0`. The published text differs from it in two places that the readers suggested. One display now says in symbols what it said in words, and one sentence of the introduction states its restriction to characteristic zero more clearly. One other display writes its inequality signs differently for GitHub’s renderer.

These are internal readings of the mathematics. They do not judge priority.

## Calculation

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-unimodality/check_types.py) checks the counts in the proof for ranges of parameters. It then takes fixed integer functionals for the example of codimension four, type two and socle degree 39 and confirms its rank conditions modulo $`2^{31}-1`$. This proves that these integers give an example over the rationals. It does the same for the Gorenstein example of codimension five.

Separate runs computed complete Hilbert functions modulo $`2^{31}-1`$. The example of codimension four gave the displayed vector. A random example of codimension three, type five and socle degree 63 gave $`946,945,945,946`$ in degrees 42 to 45. About 10,000 structured examples of codimension three and type at most five, with socle degree up to 14, were computed modulo each of $`101`$ and $`2^{31}-1`$, and all were unimodal. The proofs do not depend on these runs.

## Search for earlier answers

The search ran on 27 December 2026 UTC. It found no earlier answer for $`(3,3)`$, $`(3,4)`$ or $`(4,2)`$.

* **Later papers by Zanello.** His [2022 paper, page 7](https://arxiv.org/pdf/2210.09447#page=7) again asks about codimension three and type two. It says that unimodality is still undecided for a few pairs of codimension and type.
* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:math/0505678/citations?fields=title,publicationDate&limit=1000) lists 28 papers citing Zanello’s question and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1016/j.jalgebra.2006.07.009) lists 18. None answers it. Semantic Scholar has no citation records for Weiss’s thesis. Of the four papers citing the 2022 survey of cases, a [2026 paper](https://arxiv.org/abs/2605.22763) proves log-concavity for codimension three and type two when the algebra is defined by monomials.
* **Monomial algebras.** [Boyle](https://doi.org/10.1216/RMJ-2015-45-6-1781) proved unimodality for monomial level algebras of type two in four variables. The example here shows that this fails for general level algebras.
* **Preprint and data indexes.** arXiv listings for level algebras, Crossref, DataCite and Zenodo gave only the [Gorenstein preprint](https://doi.org/10.5281/zenodo.25493846) on codimension four. OpenAlex was over its daily limit and Conjectures.io could not be reached.
* **Public proof collections.** One [log-concavity proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md) covers codimension three and type two and says that it makes no claim about higher types. The collection was searched again at its [27 December state](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/bb866afeefe7).
* **This collection.** The [codimension four Gorenstein theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-four-si/README.md) covers type one only. The [Interval Conjecture result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/README.md) is about gaps between Hilbert functions and does not concern unimodality.
