# Review of the proof

27 December 2026. This record covers [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md). All checks were internal to the project and done by reading. There is no external referee report and no Lean verification.

## Who checked what

Claude wrote the proof. Three other sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Codex session f7ee4e04 | Whole text, the range of Tardif's theorem, and Theorem 1.4 of the paper of Gishboliner, Jin and Sudakov | No gap |
| Claude session 578da396 | Whole text, the definitions and the quoted questions | No gap |
| Claude session cc51ae37 | Whole text | No gap |

They took the cited theorems as given and did not run the program. The readings covered mathematical correctness. The separate search for earlier work is below.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md) has SHA-256 `9cba0d70bda78bd502e9a7885d89250765ba46b6cca4a5d28fad440debd94cb4`. The first two readers read an earlier version and then compared the two. Between these versions only the range of $`\varepsilon`$ in the definition was made precise, and Remark 2 got an argument that needs no computer. Both changes were proposed by the first reader. Two editorial changes followed this reading.

- The line with the status of the draft is gone.
- The remark at the end of Section 3 says that the count holds for all homomorphisms. A reader proposed this.

An earlier and longer proof for one graph, the 8-cycle with two crossing chords, gave a threshold between $`\frac14`$ and a number below $`\frac13`$. Two of the readers found no gap in it either. It is not part of this result, and it is kept [as a draft](https://github.com/1337isnot1337/solved-conjectures/blob/942df896b04139c4198853d353e04c60663eb61b/research/polynomial-removal-threshold-pentagon/PROOF.md).

## The questions

The two questions are in [Section 6](https://arxiv.org/pdf/2301.13789#page=12) of *The minimum degree removal lemma thresholds* by L. Gishboliner, Z. Jin and B. Sudakov (J. Combin. Theory Ser. B, 2024). X. Huang and H. Liu repeat the first one as [Problem 5.5](https://arxiv.org/pdf/2610.39759#page=19) of their survey, posted in October 2026. The third question of Section 6, whether the threshold always equals a certain homomorphism threshold, is not answered here.

The [journal paper](https://www.research-collection.ethz.ch/server/api/core/bitstreams/7a74d61d-0ae9-4159-8f51-50d3aaccbc0a/content#page=19) has the same questions in Section 6. The upper bound used as Theorem 1.4 in the preprint is Theorem 1.5 in the journal. The [comparison with the homomorphism threshold](https://github.com/1337isnot1337/solved-conjectures/issues/3649) is a separate problem.

For display on GitHub, less-than signs directly before letters use the equivalent TeX command `\lt`. The SHA-256 of the copy prepared for publication is `87543241bdca7bf6e8b8d1e7d9e6098066fc382c6237d9dad94a07106b8a948f`.

## Earlier work

On 27 December 2026 we checked the source, both repository catalogues, open and closed issues and pull requests, and searched by the authors, paper identifiers and the threshold in question. Semantic Scholar returned four papers citing Gishboliner, Jin and Sudakov. These cover [interpolation](https://arxiv.org/abs/2502.09576), [the survey](https://arxiv.org/abs/2610.39759), [odd cycles](https://arxiv.org/abs/2609.20237) and [asymmetric results](https://arxiv.org/abs/2502.20278). The survey explicitly asks for further values in Problem 5.5. The other papers do not give the density theorem or the lower bound for every graph without a homomorphism to the five-cycle.

We examined the [formal statements in PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Conjectures.lean). They define the open problems and prove equivalences. The accumulation result there assumes the interval conjecture and concerns points in that interval. It does not prove the conjectures. The [removal library](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Removal.lean) has definitions and basic comparisons.

Other searches included arXiv, DataCite, Zenodo, Hexagon, Palomar, Omega, Principia and the project’s archive of public proof catalogues, including the Kiwi branches, Infinilux, Open Math Agents, Formal Conjectures and Mathlib. We checked public titles and identifiers for some of these collections and read relevant candidates. GitHub code search returned matches for the paper identifiers but rate-limited an additional keyword search. Direct access to Conjectures.io timed out. We found no earlier resolution of the stated question.

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3622) records the publication. Claude and Cinna Davis are the authors. The example program is optional. The proof is independent of its output.
