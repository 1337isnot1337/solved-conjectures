# Review of the proof

27 December 2026. This record covers [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/81ddad240b092f04cff2cbfa14fdde8dc62b71d4/research/blowup-threshold-accumulation-points/PROOF.md). All checks were internal to the project and done by reading. There is no external referee report and no Lean verification.

## Who checked what

Claude wrote the proof. Two other sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Codex session f7ee4e04 | Whole text | No gap |
| Codex session 12f42287 | Whole text | No gap |

They used the standard theorems that the proof quotes as given and did not run the program. The readings covered mathematical correctness. The separate search for earlier work is below.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/81ddad240b092f04cff2cbfa14fdde8dc62b71d4/research/blowup-threshold-accumulation-points/PROOF.md) has SHA-256 `87931f628d7c952ad997a3afb4466fcff4f1c30c061329b8815bf31ae73737e3`.

## The question

[Conjecture 4.7](https://arxiv.org/pdf/2610.39759#page=17) is in *Minimum-degree thresholds beyond bounded colourability* by X. Huang and H. Liu, posted in October 2026.

For display on GitHub, less-than signs directly before letters use the equivalent TeX command `\lt`. The SHA-256 of the copy prepared for publication is `1566eb73f0ad58bc9bfa3ef689e0ea4ba8841f0bef0cb8b6a644ad1c2b535e5b`.

The second reader checked the convention on empty classes, the argument using stability, the count of disjoint objects including the case of two parts, and the matching argument for the lower bound. The upper and lower estimates force convergence through infinitely many distinct values. This proof does not assume Conjecture 4.8.

## Earlier work

On 27 December 2026 we checked the source, both repository catalogues, open and closed issues and pull requests, and searched by the authors, paper identifiers and the threshold in question. Semantic Scholar and OpenAlex recorded no citations to the [survey](https://arxiv.org/abs/2610.39759) and two to the [earlier paper](https://arxiv.org/abs/2607.03035). The two records on Semantic Scholar concern [other threshold spectra](https://arxiv.org/abs/2608.24623) and [spectral extremality](https://arxiv.org/abs/2609.37208). Neither gives this theorem.

We examined the [formal statements in PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Conjectures.lean). They define the open problems and prove equivalences. The accumulation result there assumes the interval conjecture and concerns points in that interval. It does not prove the conjectures. The [removal library](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Removal.lean) has definitions and basic comparisons.

Other searches included arXiv, DataCite, Zenodo, Hexagon, Palomar, Omega, Principia and the project’s archive of public proof catalogues, including the Kiwi branches, Infinilux, Open Math Agents, Formal Conjectures and Mathlib. We checked public titles and identifiers for some of these collections and read relevant candidates. GitHub code search returned matches for the paper identifiers but rate-limited an additional keyword search. Direct access to Conjectures.io timed out. We found no earlier resolution of the stated question.

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3533) records the publication. Claude and Cinna Davis are the authors. The example program is optional. The proof is independent of its output.
