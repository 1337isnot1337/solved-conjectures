# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Other Claude sessions that had no part in the work read it separately.

| Reader | Scope | Result |
| --- | --- | --- |
| Claude session 7b1b8b22 | Whole text, and the chromatic threshold of the gem | No gap |
| Claude session 162a003d | Whole text | No gap |
| Claude session fdf3a76b | Whole text except Remark 3 | No gap |
| Claude session 9606dba3 | Whole text, and the quotations from the paper of Gishboliner, Huang and Liu | No gap |

They took the cited theorems as given and did not run the program. Session 9606dba3 also wrote its own program from the text. For six pairs $`(k,N)`$, up to $`k=4`$, it confirmed the order and minimum degree of the graphs $`G_{k,N}`$ and that they are gem-free.

The [text they read](https://github.com/1337isnot1337/solved-conjectures/blob/0ba9bca03c8349f0f6dfd4b6839c37479756db3d/research/homomorphism-threshold-gem/PROOF.md) has SHA-256 `a17c1d5931f7e70b57af36e91b5800433e2b98575375928649d997723926ac8b`. The published text differs from it in three places.

- The line with the status of the draft is gone.
- In the bound on the VC-dimension the proof now says why the edges $`e_1,e_2,e_3`$ are different. Two readers proposed this.
- Remark 1 says that the proof does not depend on the program.

After these readings the program was changed so that a wrong result ends the run with an error, and two negative controls were added. Seven copies with one deliberate mistake each were run under `python -O`, and all of them failed as they should. The session that wrote the proof did this.

## The question

In Section 8 of *Homomorphism and VC-dimension thresholds: spectra and separations*, posted in August 2026, L. Gishboliner, X. Huang and H. Liu write about the gem $`P_4^+`$: "a basic test case, and we expect" that $`\delta_{\hom}(P_4^+)=1/3`$ ([page 28](https://arxiv.org/pdf/2608.24623#page=28)). The paper states no numbered conjecture about it.

## Earlier work

On 27 December 2026 we looked for earlier answers in these places.

- arXiv: all papers that mention homomorphism thresholds, up to 27 November 2026.
- Web search, DataCite, Zenodo, Hexagon, Palomar, the OpenAI manuscript index, GitHub code, repositories and issues, and all issues of this repository.
- OpenAlex: both works that cite the paper by Gishboliner, Huang and Liu. It lists none that cite the survey by Huang and Liu.

None had one. Semantic Scholar was over its request limit, so its citation list was not checked.
