# Review and sources for Becker’s question on Schwarzian and pre-Schwarzian convergence

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3379)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 6.68, by J. Becker. The proof gives the question with the same normalisation, weights and suprema. The update of 2018 says that no progress has been reported. The theorem of the proof answers the question in the negative.

The editors’ [Table 2](https://arxiv.org/html/1809.07200v2#tab2) puts Problems 6.64–6.82 in column H. [Table 1](https://arxiv.org/html/1809.07200v2#tab1) identifies H with D. M. Campbell, J. G. Clunie and W. K. Hayman in *Aspects of Contemporary Complex Analysis* (1980), pp. 527–572. This attribution follows their index. We checked the [wording of 6.68](https://arxiv.org/html/1809.07200v2#Ch6.p149) in the 2018 edition.

The list also asks in Problem 6.69 for a statement that would have followed from a positive answer. Astala and Gehring proved that statement in 1986 in another way, and it is not affected.

## Proof review

Three Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read exactly the published text (Git blob `b02d26005488aba5b5427eb8d5b074387a24fe15`). They checked these points.

- Section 1: the expansion of $`U`$ at infinity, the normalisation of $`f`$ and $`f_n`$, and that $`f_n`$ is univalent with its only pole at infinity.
- Section 2: the composition rule, the formula for the difference of the Schwarzian derivatives and its bound.
- Section 3: the logarithmic derivatives of $`f'`$ and $`f_n'`$, the points $`x_n`$ and the limit $`2/\pi`$.
- Section 4: the affine map between the two strips, its boundary values, and the quasiconformal reflection.

The author session also evaluated both differences numerically. The values agree with the formulas. This is not part of the proof.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

The argument is short, so the search for an earlier answer matters here. Searches on 27 December 2026 covered arXiv, Crossref, DataCite and Zenodo, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to the question. The papers of the 1970s and 1980s on these two norms were not all available to read. This is a bounded search and does not rule out unindexed work.
