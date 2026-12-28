# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Other Claude sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Claude session cc51ae37 | Whole text, and the quotations from the source paper | No gap |
| Claude session 7b1b8b22 | Whole text, and the quotations from the source paper | No gap |
| Claude session a9b65205 | Whole text, and the quotations from the source paper | No gap |

All three checked the seven sets and the second table by hand. They did not run the program. The session that wrote the proof ran it with and without `python -O`. It also changed the graph, a weight and a set on purpose, and each change made the program fail.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/6faa436681a1a6e6f7d83e720e7b2d24656ab7df/research/homomorphism-threshold-k123/PROOF.md) has SHA-256 `e004d3fcb552f7b9dfa7193cf50c8ece72496089b60e439f4f90af9d5e9f9217`. The published text differs from it in two places.

- The line with the status of the draft is gone.
- Section 3 says that the VC-bounded threshold is not the VC-dimension threshold of the source paper. A reader proposed this.

## The question

The target is [Conjecture 1.2](https://arxiv.org/pdf/2608.24623#page=3) in *Homomorphism and VC-dimension thresholds: spectra and separations* by L. Gishboliner, X. Huang and H. Liu, posted in August 2026. It gives a formula for $`\delta_{\hom}(K_{1,s,t})`$ for all integers $`1\le s\le t`$, so one pair with another value refutes it.

## Earlier work

On 27 December 2026 we looked for earlier answers in these places.

- arXiv: all papers that mention homomorphism thresholds, up to 27 November 2026. The papers that came after the source are [2609.25390](https://arxiv.org/abs/2609.25390), [2610.39759](https://arxiv.org/abs/2610.39759) and [2611.37020](https://arxiv.org/abs/2611.37020). On $`K_{1,s,t}`$ they do not go beyond it.
- Web search, DataCite, Zenodo, Hexagon, Palomar, the OpenAI manuscript index, GitHub code, repositories and issues, and all issues of this repository.
- OpenAlex: both works that cite the source paper.

None had one. Semantic Scholar was over its request limit, so its citation list was not checked.
