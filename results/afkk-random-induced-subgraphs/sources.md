# Sources and scope

## The questions

Alon, Friedgut, Kalai and Kindler, [The success probability in Levine’s hat problem, and independent sets in graphs](https://arxiv.org/abs/2208.06858v2), [journal record](https://doi.org/10.1137/22M1515975). The [author copy, pages 6–8](https://web.math.princeton.edu/~nalon/PDFS/afkk2.pdf#page=6) defines the gap using maximum cardinality and divides by the original graph order. Conjecture 2.9 asks for positive loss in this normalization uniformly over graphs of independence ratio at least a fixed positive constant. Conjecture 2.8 includes the singleton partition and independent sampling. [Conjecture 5.1, pages 15–16](https://web.math.princeton.edu/~nalon/PDFS/afkk2.pdf#page=15) proposes a partition with bounded disjoint blockers. The original paper proves special cases above 1/4 in general and above 1/8 for regular graphs. Our ratios are smaller.

The [earlier preprint](https://arxiv.org/abs/2103.01541) and Alon’s [hitting-set paper](https://arxiv.org/abs/2103.05998) were checked as related sources. The deterministic task of hitting all maximum sets differs from uniform random sampling. The regular corollary uses the augmented switching construction in [Bai, Chang and Yan, Lemma 3.1](https://arxiv.org/pdf/2608.18963v1#page=5). The graph construction in Sections 1–3 is the contribution here.

## Prior work checked on 11 December 2026

The [earlier attempt on 2.9](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/HEAD/attacks/2208.06858__04) establishes special cases. Its [2.8 companion](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/HEAD/attacks/2208.06858__03) also considers weaker correlation conventions. The independent law used here is expressly included by the original authors. The [monotone hat relaxation](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/HEAD/attacks/2208.06858__01) is a different statement.

Searches used AFKK, the authors, both arXiv identifiers, DOI, random induced subgraphs, independent sets, sampling, blockers and hat variants. Checked both repository branches, issues, pull requests and the project venue list, including DataCite, Crossref, Semantic Scholar citations, author pages, arXiv, Hexagon, Palomar, Valency, Omega, Principia, Lee Marshall, formal-conjectures, open-math-agents, graph-theory-AI, prize submissions, other listed AI collections, personal repositories and public web results. OpenAlex forward queries were rate limited, as were some Crossref queries. Some DataCite requests timed out. No earlier resolution surfaced in the accessible material. This search is bounded.

The [first sketch](https://github.com/1337isnot1337/solved-conjectures/issues/1452#issuecomment-7635488476) used cubics. The [written version](https://github.com/1337isnot1337/solved-conjectures/blob/c34af45bdd6233b905b16f56b27dcceb9d765361/research/afkk-random-induced-subgraphs/proof.md) simplified the code to integer quadratics.
