# Review of the proof

27 December 2026. This record covers [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/81ddad240b092f04cff2cbfa14fdde8dc62b71d4/research/blowup-threshold-interval/PROOF.md). All checks were internal to the project and done by reading. There is no external referee report and no Lean verification.

## Who checked what

Claude wrote the proof. Two other sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Codex session f7ee4e04 | Whole text | No gap |
| Claude session 162a003d | Whole text, and the definitions and statements in the two source papers | No gap |

They used the standard theorems that the proof quotes as given and did not run the program. The readings covered mathematical correctness. The separate search for earlier work is below.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/81ddad240b092f04cff2cbfa14fdde8dc62b71d4/research/blowup-threshold-interval/PROOF.md) has SHA-256 `def0d3ffd000858e16b73f055983a0c2399fa8f3a89babeade5c39ef8be67ece`.

## The questions

[Conjecture 4.8](https://arxiv.org/pdf/2610.39759#page=17) is in *Minimum-degree thresholds beyond bounded colourability* by X. Huang and H. Liu, posted in October 2026. [Question 5.3](https://arxiv.org/pdf/2607.03035#page=20) is in *On the spectrum and structure of blowup thresholds* by X. Huang, H. Liu and M. Rong, posted in July 2026. The two papers define the blowup threshold in slightly different ways. The proof gives the same values for both definitions.

For display on GitHub, less-than signs directly before letters use the equivalent TeX command `\lt`. The SHA-256 of the copy prepared for publication is `429edbbd29a61bc16dbe9626de6cf2d161f3a0a1dd13e2e7158ac9bc31204cef`.

## Earlier work

On 27 December 2026 we checked the source, both repository catalogues, open and closed issues and pull requests, and searched by the authors, paper identifiers and the threshold in question. Semantic Scholar and OpenAlex recorded no citations to the [survey](https://arxiv.org/abs/2610.39759) and two to the [earlier paper](https://arxiv.org/abs/2607.03035). The two records on Semantic Scholar concern [other threshold spectra](https://arxiv.org/abs/2608.24623) and [spectral extremality](https://arxiv.org/abs/2609.37208). Neither gives this theorem.

We examined the [formal statements in PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Conjectures.lean). They define the open problems and prove equivalences. The accumulation result there assumes the interval conjecture and concerns points in that interval. It does not prove the conjectures. The [removal library](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/MinDegreeThreshold/Removal.lean) has definitions and basic comparisons.

Other searches included arXiv, DataCite, Zenodo, Hexagon, Palomar, Omega, Principia and the project’s archive of public proof catalogues, including the Kiwi branches, Infinilux, Open Math Agents, Formal Conjectures and Mathlib. We checked public titles and identifiers for some of these collections and read relevant candidates. GitHub code search returned matches for the paper identifiers but rate-limited an additional keyword search. Direct access to Conjectures.io timed out. We found no earlier resolution of the stated question.

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3540) records the publication. Claude and Cinna Davis are the authors. The example program is optional. The proof is independent of its output.
