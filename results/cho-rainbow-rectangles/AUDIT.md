# Review of the rainbow rectangle classification

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3084) · [First public account of the construction, 27 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/3084#issuecomment-8112193020)

## What the source asks

Stephan Cho, Jay Cummings, Colin Defant and Claire Sonneborn ask at the start of [Section 3 of version 3](https://arxiv.org/pdf/1412.3066v3#page=6) which positive integers $m$ force a rainbow $`K_{2,m}`$ in every proper edge-coloring of $`K_{m,2m}`$. The question is unchanged in [the journal article](https://doi.org/10.1016/j.akcej.2019.08.010). The proof of Theorem 3.1 explicitly allows both orientations, even though the drawing of a Latin rectangle distinguishes rows from columns. The palette has no prescribed size.

The answer $m=1,2,3$ uses the immediate first case and their Theorems 2.1 and 3.1. The new part is a construction covering every $`m\ge4`$, with exactly $2m$ colors. This many colors are necessary at a vertex of maximum degree. The result classifies the specified hosts. It does not optimize over other host dimensions or determine the general anti-Ramsey numbers.

## Which cases were already available

* [Gilboa and Hefetz, pages 11–12](https://arxiv.org/pdf/1507.07381#page=11), use differences of vectors over the field of order three in a square of order $`q=3^r`$. In either orientation, two fixed lines partition the symbols into triples, each permitting at most one selected pair. Restricting the square gives a counterexample whenever $`2m\le q\lt 3m`$, including $m=4$. This range leaves gaps, starting at $m=5$.
* [Javi Lopez’s construction for two rows](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/paper.tex#L993-L1008) uses one-factorizations in 92 cases left over from a different construction. Put one extra symbol on the diagonal. For fixed rows the two columns at their own indices form a parallel pair on this symbol and their shared edge label. The odd cycles on the remaining symbols obstruct a perfect matching. Symmetry gives the same conclusion after transposition, so restricting to $m$ rows works. The [order-eighteen square](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/latin/paper.tex#L341-L354) similarly handles $m=9$.
* The [five-column example for the balanced problem](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/latin/paper.tex#L151-L189) starts from a square of order nine and supplies an extra color on a larger graph. The square itself has fewer than ten columns. The general balanced constructions permit repetitions at a vertex. Balance alone supplies neither properness nor a Latin rectangle of the required dimensions. Conversely, the rectangular arrays here need no symmetry or extension to a balanced coloring. [Erdős 811](https://www.erdosproblems.com/811) remains a separate problem.

The novelty claimed is the full classification with optimal palettes. The positive cases, the odd-cycle obstruction and individual negative instances already implied by earlier work receive no separate claim.

## Independent mathematical review

OpenAI Codex developed the construction in Cinna Davis’s research project. On 27 December 2026 two other Codex sessions independently read the complete proof at SHA-256
`3ac5a6be7dc55e810ba80d0e14a1d7e6e2a5ae6b6a2ea43203703cdd72a39f66`.

* The first reader checked the equality case in the six-edge matching estimate with unrestricted colors, the third-row argument, doubling for composite odd moduli, and the use of a separate fixed point for each reserved row. For five rows the reader checked the wraparound pair of missing high symbols, both displayed cycles, the shifted exceptional index and the four switches in each mixed cycle.
* The second reader compared the claim to Section 3, checked that all six types of column pairs intersect and verified that the three columns in each mixed pair exhaust their three symbols. The reader also checked the exceptional array, minimum palette size, the ternary range and the one-factorization comparison.

Neither reader reported a gap. These internal reviews concerned the written mathematics. They did not certify priority, run the author’s script or check a formal proof.

## Reproducible checks

The author ran `python3 -I -B check.py` in the result directory using the Python standard library. The file has SHA-256
`3ab25d1d3dec17bdad724667f9ce7843502b41476cbb234a6f20f86c2d445951`.
For each width from 4 through 64 the script checked all rows, all columns, every pair of columns and the relative permutation of every pair of rows. For widths 4 through 8 it also inspected every choice of two rows and $m$ columns directly. All checks passed. These are guards against transcription errors. The construction and the proof for all widths are independent of them.

## Prior-resolution search on 27 December 2026

The search used both paper titles, the arXiv and DOI identifiers, author combinations, Section 3, Theorems 2.1 and 3.1, proper rainbow bicliques, subrectangles in Latin rectangles, square and rectangular hosts, degree and vertex anti-Ramsey numbers, and the corresponding graph parameters. The closest mathematical matches are discussed above.

* The [Semantic Scholar citation list](https://api.semanticscholar.org/graph/v1/paper/arXiv:1412.3066/citations?fields=title,externalIds,publicationDate,abstract&limit=1000) returned Gilboa–Hefetz and [Extremal Results for Berge Hypergraphs](https://doi.org/10.1137/16M1066191). The latter studies forbidden configurations in hypergraphs. The journal identifier returned no further records there. Forward searches on the degree paper also led to work on parity decompositions and rainbow matchings in split graphs. Neither supplies the missing widths.
* [DataCite](https://api.datacite.org/dois?query=%22anti-Ramsey%22%20AND%20%22bipartite%22&page%5Bsize%5D=100) returned nine records for the paired keywords. The recent [bipartite edge count and anti-Ramsey paper](https://doi.org/10.5281/zenodo.22883478) addresses different graphs. Further checks covered names, Latin rectangles, proper colors, rainbow subrectangles, recent preprints, arXiv, aiXiv, Hexagon, Palomar, Valency, the Justin Sun Prize, indexed author pages, public discussion sites and the [Erdős 811 discussion](https://www.erdosproblems.com/forum/discuss/811).
* Searches included Omega issues and problem texts, Principia statements and solutions, Mathlib, Formal Conjectures, Formalpedia, Open Math Agents, graph conjecture and AI research indexes, personal repositories, and OpenAI's manuscript collection. The Omega and Principia snapshots began with `8ad6bb3e94bb` and `a1b337195393`, respectively.
* Both repository branches were checked through [main](https://github.com/1337isnot1337/solved-conjectures/tree/689ccefa97d01c786b311e03c09cdbfd6462e62c) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/bf27b7510fc0f899e8d4fec932b6f23f1e1f7ef8), along with open and closed issues and pull requests. [Erdős 810](https://github.com/1337isnot1337/solved-conjectures/issues/879) asks how dense an $n$ by $n$ array on at most $n$ symbols can be if every complete two-by-two subarray is rainbow. The [two-by-four](https://github.com/1337isnot1337/solved-conjectures/issues/3074) and [three-by-four](https://github.com/1337isnot1337/solved-conjectures/issues/3072) projects concern balanced complete graphs. None asks for the host classification proved here.

This search found no earlier full resolution. [OpenAlex](https://openalex.org/W3034471218) reported three citations but rate-limited the requests for the list. Conjectures.io and some supplemental DataCite requests timed out. Some institutional pages were unavailable. A negative search does not establish priority.

## Display revision

The [reviewed proof](https://github.com/1337isnot1337/solved-conjectures/blob/6ff62ed261d29906b12b074ba7590da90751b86e/research/cho-rainbow-rectangles/PROOF.md) used six TeX row separators at the ends of lines. The present version moves them to the starts of the next lines so that GitHub renders them correctly. Reversing just these moves recovers the reviewed file byte for byte. The display revision has SHA-256
`b90c7f4054078cc3745489e471397e66cbce93c1f615e91c95740f44c327a72c`.

## Source revision

The [research package](https://github.com/1337isnot1337/solved-conjectures/tree/d070038920ab64e7827f6abcc751ca5084094a84/research/cho-rainbow-rectangles) includes the [proof with adjusted row separators](https://github.com/1337isnot1337/solved-conjectures/blob/d070038920ab64e7827f6abcc751ca5084094a84/research/cho-rainbow-rectangles/PROOF.md) and [verifier](https://github.com/1337isnot1337/solved-conjectures/blob/d070038920ab64e7827f6abcc751ca5084094a84/research/cho-rainbow-rectangles/check.py). Both are reproduced without changes.
