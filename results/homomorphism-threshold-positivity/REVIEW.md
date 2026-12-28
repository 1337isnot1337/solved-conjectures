# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Other Claude sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Claude session 162a003d | Whole text, and the statements used from the source papers | No gap |
| Claude session 7b1b8b22 | Whole text, and the statements used from the source papers | No gap |
| Claude session a9b65205 | Whole text, and the statements used from the source papers except the chromatic threshold paper and the survey | No gap |

They did not run the program.

After these readings the program was changed so that a wrong result ends the run with an error. Copies with one deliberate mistake each were run under `python -O`, and all of them failed as they should. The session that wrote the proof did this.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/e92f7554e20f0a05ae9a3e0f12df87ed889b63f4/research/homomorphism-threshold-positivity/PROOF.md) has SHA-256 `1ed1ba6407fb2c76eb15674dcf24e9c9569660acb22f5c79ef878585fe9fa120`. The published text differs from it in three places. The last two were proposed by the readers.

- The line with the status of the draft is gone.
- The notation for families of odd cycles is explained in words.
- Remark 1 says that the first question in Problem 3.5 of the survey is not answered.

## The question

The target is [Problem 8.1](https://arxiv.org/pdf/2608.24623#page=28) in *Homomorphism and VC-dimension thresholds: spectra and separations* by L. Gishboliner, X. Huang and H. Liu, posted in August 2026: "Does every graph H with χ(H) = r ≥ 3 satisfy δ_hom(H) > 0?"

## Earlier work

Theorem 1.2 of [Bourneuf, Steiner, Thomassé and Wigderson](https://arxiv.org/abs/2609.25390), posted in September 2026, implies the answer when the shortest odd cycle of $`H`$ has length 3 or 5. The paper does not mention this. Its Theorem 1.3 covers longer odd cycles, but there the target must also avoid all shorter odd cycles, so it does not answer the question.

On 27 December 2026 we looked for a full answer in these places.

- arXiv: all papers that mention homomorphism thresholds, up to 27 November 2026.
- Web search, DataCite, Zenodo, Hexagon, Palomar, the OpenAI manuscript index, GitHub code, repositories and issues, and both branches and all issues of this repository.
- OpenAlex: both works that cite the paper by Gishboliner, Huang and Liu.

None had one. Semantic Scholar was over its request limit, so its citation list was not checked.
