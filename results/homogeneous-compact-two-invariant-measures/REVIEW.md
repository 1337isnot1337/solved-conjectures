# Review and sources for Fremlin’s question on homogeneous compact spaces

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3432)

## Exact target

Problem 442Z in D. H. Fremlin, *Measure Theory*, Volume 4, [Chapter 44](https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf). The [landing page](README.md) quotes the question. The [errata](https://www1.essex.ac.uk/maths/people/fremlin/mterr4.06.pdf) for the volume correct one letter in it. [Theorem 1](PROOF.md) answers it in ZFC.

Problem FK in Fremlin’s [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025, asks for a Hausdorff space with a transitive group of homeomorphisms and two invariant Radon measures that are not proportional, and in particular for a compact one. Theorems 1 and 2 both give compact examples. The list says that there is no example on a locally compact metrizable space and refers to a [note](https://www1.essex.ac.uk/maths/people/fremlin/n98610.ps) from 2000. The note proves this for groups of isometries. Theorem 2 gives a transitive group of homeomorphisms of the Cantor set, so the remark needs this restriction.

## Proof review

Claude wrote the proof. Two separate Claude sessions that did not develop it each read the complete argument in the version with SHA-256 `b74a09e8b26903eae49070e4f00e0d15ef2d906adb6fca986deeddef63c11e11` and found no gap. The published proof is this version without changes. They rederived these points.

- The counting of pieces of the two types, the limits of the proportions and the properties of the group $`\Lambda`$.
- Lemma 1 (exchange and division of clopen sets) and Lemma 2 (the two halves at a point, and why matched halves are respected by the group).
- Lemmas 3 and 4 on the space with split points and its two measures.
- Lemma 5 (homogeneity), with the bookkeeping of the sequences and continuity at the two exchanged points, also when both come from the same split point.
- Lemma 6, the transfinite recursion, with the bound on the number of forbidden points at every step. The argument does not need the continuum hypothesis or regularity of $`\mathfrak c`$.
- Proposition 7 and both theorems, including the description of all invariant measures as a segment.

The readers did not check the wording of the question or earlier work.

This is an internal mathematical review by AI systems. The proof has not been refereed. A complete [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- E. K. van Douwen, [*A compact space with a measure that knows which sets are homeomorphic*](https://doi.org/10.1016/0001-8708%2884%2990049-5), Adv. Math. 52 (1984). We know this paper only from its abstract and from descriptions by others.
- E. Akin, [*Good measures on Cantor space*](https://doi.org/10.1090/S0002-9947-04-03524-X), Trans. Amer. Math. Soc. 357 (2005), and T. Ibarlucía and J. Melleray, [*Dynamical simplices and minimal homeomorphisms*](https://arxiv.org/abs/1511.09280). Theorem 2 is close to this work and is not the main claim here.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered Fremlin’s errata for the printings of 2003, 2006 and 2013, the works that OpenAlex lists as citing van Douwen’s paper (by title), J. van Mill’s [collection](https://staff.science.uva.nl/j.vanmill/Collections/eric.pdf) of open problems from van Douwen’s papers, arXiv by topic, DataCite (which includes Zenodo and figshare), general web search, GitHub code search, and both branches and the issues of this repository.
