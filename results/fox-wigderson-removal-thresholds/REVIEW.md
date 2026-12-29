# Review of the proofs

27 December 2026. This record covers [PROOF.md](PROOF.md) and [SPECTRUM.md](SPECTRUM.md). All checks were internal to the project and done by reading. There is no external referee report. A complete [Lean formalization](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proofs. Other Claude sessions that had no part in the work read them separately.

| Reader | Text | Scope | Result |
| --- | --- | --- | --- |
| Claude session a9b65205 | Order | Whole text | No gap |
| Claude session 59e26b35 | Order | Whole text, and the quotations from the three source papers | No gap |
| Claude session cc51ae37 | Order | Whole text, and the quotations from the three source papers | No gap |
| Claude session 9606dba3 | Order | Whole text, and the quotations from the three source papers | No gap |
| Claude session a9b65205 | Values | Whole text | No gap |
| Claude session 162a003d | Values | Whole text | No gap |

They took the cited theorems as given and did not run the programs.

After these readings the two programs were changed so that every result is compared with its expected value and a mismatch ends the run with an error. Copies with one deliberate mistake each were run under `python -O`, and all of them failed as they should. The session that wrote the proofs did this.

The [first text they read](https://github.com/1337isnot1337/solved-conjectures/blob/a181771515184cc83e53b80a13f4009c3f0946f8/research/fox-wigderson-threshold-order/PROOF.md) has SHA-256 `a12994a30d003a9f423273132a3ec57d3ae4de299bdcaa63fc9b962139995871`. The [second](https://github.com/1337isnot1337/solved-conjectures/blob/f28c7c50060946491cb14ab4d50d4693428be7e6/research/fox-wigderson-linear-removal-spectrum/PROOF.md) has SHA-256 `3f18ee601239115076201ee4aaa74995c88d764ee9fe6453b4c2bd62c64b8e25`. The published texts differ from them in two places, both proposed by the readers.

- In the proof of Proposition 3 of the first text the number $`\omega`$ is now chosen rational and at most 1.
- In the proof of Lemma 7 of the second text it is now said that a set $`I_k`$ may be empty.

## The questions

The target of the first proof is the second sentence of [Conjecture 4.9](https://arxiv.org/pdf/2105.09194#page=15) in *Minimum degree and the graph removal lemma* by J. Fox and Y. Wigderson. The target of the second is [Question 4.10](https://arxiv.org/pdf/2105.09194#page=16) of the same paper for $`\delta_{\text{lin-rem}}`$. The published version is in the *Journal of Graph Theory* 102 (2023). The [survey by Huang and Liu](https://arxiv.org/pdf/2610.39759#page=19) of October 2026 still lists the determination of $`\delta_{\text{lin-rem}}`$ for chromatic number at least 4 as open (Problem 5.6).

The definition of $`\delta_{\hom}`$ in the paper asks for one target for all graphs, including small ones. The examples for the five orders use it literally. The inequality $`\delta_\chi\le\delta_{\text{lin-rem}}`$ does not depend on this.

## Earlier work

On 27 December 2026 we looked for earlier answers in these places.

- arXiv: all papers that mention homomorphism thresholds, chromatic thresholds or minimum degree removal, up to 9 December 2026. We read the passages on these questions in the papers [2301.13789](https://arxiv.org/abs/2301.13789), [2607.28241](https://arxiv.org/abs/2607.28241), [2608.24623](https://arxiv.org/abs/2608.24623), [2609.20237](https://arxiv.org/abs/2609.20237), [2609.25390](https://arxiv.org/abs/2609.25390), [2610.39759](https://arxiv.org/abs/2610.39759) and [2611.37020](https://arxiv.org/abs/2611.37020).
- Web search, DataCite, Zenodo, Hexagon, Palomar, the OpenAI manuscript index, GitHub code, repositories and issues, and both branches and all issues of this repository.
- OpenAlex: all ten works that cite the paper by Fox and Wigderson and all four that cite the paper by Gishboliner, Jin and Sudakov.

None had an answer to either question. Semantic Scholar was over its request limit, so its citation list was not checked.
