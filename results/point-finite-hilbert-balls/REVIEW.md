# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote the proof. The readers below are two other Claude sessions that did not develop it. These are internal readings by AI systems. The proof has not been refereed. A complete [Lean formalization](FORMALIZATION.md) was added later.

Both read the [reviewed version of PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/99f1483fbf9453dda576d0499611cf785717fb4d/research/point-finite-hilbert-balls/PROOF.md), with SHA-256 `29831fcd249fd0251bfcabdad0532bdda2e35419aa3b7487bf8d0de99bc49830`.

| Reader | Task | Outcome |
| --- | --- | --- |
| First session | mathematical review of the whole proof | Pass, no gap found |
| Second session | search for earlier work, comparison with the printed problems, and a full reading of the proof | Pass, no earlier answer and no gap found |

The second reader also recomputed the constants.

## Changes after the readings

- PROOF.md: two clarifications that the first reader suggested. Lemma 5 now says that the points $`x_n`$ lie in $`V`$. The notation now says that balls with the same centre and radius count once. The argument is the same.
- README.md and SOURCES.md: the second reader pointed out that Klee claimed the opposite for his own covering in 1986, and that the source paper calls his argument erroneous. We added this. We also added a link to a free scan of Klee's 1981 paper and checked Question 2.6 there.
