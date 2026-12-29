# Review and sources for Kulesza’s question on completions

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3302)

## Exact target

Question 2 in the section “Kulesza’s problems” of J. Kulesza, R. Levy and M. Matveev, [*Some problems from George Mason University*](https://doi.org/10.1016/B978-044452208-5/50067-3), in *Open Problems in Topology II* (2007): “Is there a real metric space which has no completion preserving its ind?” We read the section in the [public draft of the book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf). The text before the question explains that Mrówka’s example depends on a strong set-theoretic assumption, and that the open part is an example without it.

[Theorem 1 and Corollary 2](PROOF.md) give such a space in ZFC. In the same section, Question 1 asks for a metric space with dim − ind greater than 1. It was answered earlier in December 2026 by the Topology by Example project. Theorem 1 gives another proof, but it is not claimed as a new answer to Question 1.

## Proof review

Claude wrote the proof. Two separate sessions that did not develop it, one with Claude and one with Codex, each read the complete argument in the version with SHA-256 `46e563384efbcf1c8401bfdd5baae6a2b39764754ae7365d41bca0dcc82348f2` and found no gap. The published proof is this version with one typesetting change: GitHub does not render `\operatorname`, so the operator name ind is written with `\mathop{\mathrm{ind}}` in five formulas. Both readers checked these points.

- The cuts of Lemma 1 and the diagonal set in Lemma 2, including the cardinal arithmetic.
- The limit argument that makes the sets in Lemma 3 closed, and the base of clopen sets.
- In Lemma 6, that the sets $`R_q`$ are closed, that a label in $`B_k`$ gives an admissible point, and that the order of the choices fits the order in which the label sets are defined.
- The use of Lavrentieff’s theorem and the embedding in Section 6.

They used the standard theorems of dimension theory without checking them. They did not check the wording of the question in the book or search for earlier work. This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added after these readings.

## Earlier work

- S. Mrówka ([1997](https://doi.org/10.1090/S0002-9939-97-04132-4), [2000](https://doi.org/10.1090/S0002-9939-99-05162-X)) constructed a metrizable space with ind = 0 such that every completion contains an interval, under his hypothesis $`S(\aleph_0)`$. R. Dougherty proved that the hypothesis is consistent relative to a large cardinal. J. Kulesza treated powers of the space and gave a [more general version](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1188-6.pdf) under a similar hypothesis.
- L. Wiman and Codex, [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md), December 2026, constructed metrizable spaces with ind = 0 and any finite covering dimension in ZFC, with a Lean formalization. The proof here is a variant of their construction. Section 7 of the proof lists what is taken from it. Their catalogue lists the question on completions as TBE-OP-0907, without a solution on 27 December 2026.

We read the papers of Mrówka only through the descriptions in Kulesza’s article, the book chapter and O. Sipacheva’s [paper on metric groups](https://arxiv.org/abs/math/0606146).

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered the catalogue, the solution files and the pull requests of Topology by Example, [Topology-Open-Problems](https://github.com/luiscnoguera/Topology-Open-Problems), Google DeepMind’s formal-conjectures, the papers that Semantic Scholar lists as citing Mrówka’s 1997 paper (by title), arXiv by topic, DataCite (which includes Zenodo and figshare), the Hexagon registry, Kiwi, the campaign’s local indexes of other proof collections, general web search, GitHub issues, and both branches and the issues of this repository.
