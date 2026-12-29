# Review and sources for Gutev’s question on weak selections

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3285)

## Exact target

[Question 15 of Gutev, *Extension of hyperspace selections*](https://arxiv.org/abs/2310.19085v2), version 2 of January 2024. The survey attributes it to Question 2 of [*Selection topologies*](https://doi.org/10.1016/j.topol.2015.05.023) (2015). Questions 14 and 16 are quoted from the same survey, which notes that Question 14 is equivalent to Question 15 and that Question 15 is a special case of Question 16. We read the survey in full text and the 2015 paper only through it.

[Theorem 2](PROOF.md) gives a negative answer to all three questions in ZFC. It does not address the other questions of the survey.

## Proof review

Claude wrote the proof. A separate Codex session that did not develop it read the complete argument in the version with SHA-256 `eabfea69b4269b0a4bb5b3872baca94e1a210032e5c889e1175c7452821a7570` and found no gap. It compared the statement with Questions 14 to 16 and Theorem 4.3 of the survey. It checked these points.

- The cardinal count and the choice of a separate slice for each closed set.
- That every intersection of separators meets every slice.
- The passage from separators in $`E`$ to separators in the product, where $`E`$ need not be closed.
- Both inequalities for the covering dimension.
- That the lexicographic order is open, and the proof that $`E`$ is a CWS-space.

It used the cited theorems of dimension theory and the theorems of Roy and Purisch without checking them, and it did not search for earlier work. The published proof differs from that version in the author line, in Remark 3, which now states only an upper bound for the weight and mentions a related open question, and in one source. This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- P. Roy (1962, 1968) and J. Kulesza (1990) constructed zero-dimensional metrizable spaces of positive covering dimension. The proof uses the existence of one such space.
- For separable metrizable spaces the two notions of dimension agree, so the question concerns nonseparable spaces.
- M. Hrušák and I. Martínez-Ruiz (2009) constructed a space with a continuous weak selection that is not weakly orderable. The space constructed here is weakly orderable.
- The [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md) project has formalized zero-dimensional metrizable spaces of every finite covering dimension. Its proof also uses a large set of labels to defeat all closed sets at once. That proof does not discuss selections or orders. The project’s catalogue lists the question of Gutev and Nogura on selections for all closed sets (TBE-OP-2533), which is stronger and is not answered here.
- The [open-math-swarm](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/p15/work/p15/2310_19085_Question_17) project answered Questions 12, 13, 17, 18 and 24 of the same survey. Its counterexample contains a Michael line, so it is not metrizable, and it does not address Questions 14 to 16.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered Gutev’s later arXiv papers including his survey of May 2026, the papers that Semantic Scholar lists as citing the 2024 survey, arXiv by topic, DataCite (which includes Zenodo and figshare), general web search, GitHub code and issues, the Hexagon registry, the Topology by Example catalogue and its solutions, the open-math-swarm results, [Topology-Open-Problems](https://github.com/luiscnoguera/Topology-Open-Problems), Google DeepMind’s formal-conjectures, unsolved-science, Kiwi, the campaign’s local indexes of other proof collections, and both branches and the issues of this repository.
