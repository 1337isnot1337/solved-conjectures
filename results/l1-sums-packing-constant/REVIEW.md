# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote the proof. The readers below are two other Claude sessions that did not develop it. These are internal readings by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

Both read the published [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/l1-sums-packing-constant/PROOF.md), with SHA-256 `750f2feae7b2070e99973f70ba5d391de5b0cd0e327178615b102baf6ad20da0`.

| Reader | Task | Outcome |
| --- | --- | --- |
| First session | mathematical review of the whole proof, line by line | Pass, no gap found |
| Second session | search for earlier work, comparison with the printed problems, and one reading of the proof | Pass, no earlier answer and no error found |

The points that the readers checked include

- the lower bound $`2/\sqrt3`$ in Theorem 1, with the last squaring and the strict inequality,
- all three cases of Lemma 5, with the identity behind (3.8), the separation step and the final contradiction,
- the three properties of the subgroup and the recursion that constructs it,
- Lemma 6 and its use in Theorem 3,
- the statements of Problems 7.1 and 7.2 and the definitions of the two constants.

The second reader could not repeat the search for papers citing the source, because Semantic Scholar refused the request.

## Changes after the readings

- README.md: it now says that the values at $`p=1`$ and $`p=\infty`$ were known, and the section on the state of the reviews was replaced.
- PROOF.md: no change.
