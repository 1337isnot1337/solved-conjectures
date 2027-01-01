# Review and sources for Constantinescu’s question on the stability of hyperbolic sewings

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3391)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 6.63, by C. Constantinescu, communicated by A. Huber. The proof quotes the question with its definitions. The update of 2018 says that no progress has been reported. The theorem of the proof answers the question in the negative, for every sewing function and every $`\varepsilon`$.

## Proof review

Four sessions independent of the authors read the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/ce4d31acbbef33a1e8cb7f70e72c2fd577ff3e58/results/constantinescu-sewing-stability/PROOF.md) on 27 December 2026 (Git blob `01a9b0ca55375e34ed104f20d5ed04b61c00e4cf`). Three Claude readers reported no gap. A Codex reviewer checked the full construction and found no gap in Theorem 1. The reviewer flagged an unsupported step in a separate remark on bi-Lipschitz changes of sewing functions. The interpolation argument established quasiconformality off the seam and gave no justification for extending it across an arbitrary seam.

The Codex reviewer removed that remark and renumbered the last one. The reviewer also rewrote the proof of Lemma 2(ii) using monotonicity on the common boundary, so it needs no assertion about boundary limits on the closure of an infinite union of gaps. Theorem 1 and the construction are unchanged. The four readings apply to the linked version. A fifth independent reader then checked Theorem 1 from the linked version with the revised Lemma 2(ii) and the deletion of the optional remark, and found no gap.

The first Claude reader checked the following points.

- Section 2: the disjoint arcs of the zigzag, the cells and their gaps, that the cut domain is a Jordan domain, and Lemma 1 with the uniqueness of the conformal structure.
- Section 3: the two estimates for harmonic measure in Lemma 2, and that the boundary values of the conformal map depend continuously on three harmonic measures.
- Section 4: the grid, the order of the choices, the tolerances, the sum of the errors over all later steps, and that the zigzag runs to both ends of the collar.

These are internal mathematical reviews by AI systems. The proof has not been refereed. The [Lean formalization](FORMALIZATION.md) came later.

## Earlier work

K. Oikawa’s [*Welding of polygons and the type of Riemann surfaces*](https://doi.org/10.2996/kmj/1138844370) (1961, pp. 37–52) sets up the welding problem on a half-strip for a prescribed increasing function fixing 0. Here the question is how the type can change when the function varies within a prescribed tolerance.

A. Huber proved in 1986 that hyperbolic sewing functions can approach any given one arbitrarily fast ([*Über eine Vermutung von Vainio*](https://doi.org/10.1007/BF03322367)). We know this from [J. V. Vainio’s paper of 1989](https://www.acadsci.fi/mathematica/Vol14/vol14pp161-167.pdf). Constantinescu’s question needs parabolic functions near a hyperbolic one, and we found no such result. We did not see the full text of Huber’s paper or Vainio’s dissertation of 1985.

Searches on 27 December 2026 covered arXiv, Crossref, DataCite and Zenodo, GitHub, public collections of problems solved with AI, the web, the papers of Huber, Kühnau and Vainio that are openly available, and this collection. None gave an answer to the question. This is a bounded search and does not rule out unindexed work.
