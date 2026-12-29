# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote the proof. The readers below are two other Claude sessions that did not develop it. These are internal readings by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added after these readings.

Both read the [reviewed version of PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/503198a734e39c23e693d87b29713390d1679c0a/research/disjoint-convex-tilings/PROOF.md), with SHA-256 `23d015352b24834aecb0d8eb22752907e347e6199054f56464eda99c280250bb`.

| Reader | Task | Outcome |
| --- | --- | --- |
| First session | mathematical review of the whole proof | Pass, no gap found |
| Second session | search for earlier work, comparison with the printed problems, and a full reading of the proof | Pass for Theorem 1 and Corollaries 2 and 3, with one correction: Corollary 5 is known |

The points the first reader checked include

- the uniform differentiability in Lemma 6 and its rescaling,
- the separation argument and the use of weak compactness in Lemma 7,
- the exit point in the steering step and its estimate,
- the order in which the constants are chosen before the limit point,
- the bookkeeping that repeats every direction infinitely often,
- Corollaries 2 to 5, with Corollary 2 also in dimension 1.

The theorem of Davis, Figiel, Johnson and Pełczyński and the differentiability theorem for reflexive spaces were taken as cited. For Corollary 4 in nonseparable spaces the second reader found no earlier statement, but could not open the 1986 paper of Klee, Maluta and Zanco.

## Changes after the readings

- PROOF.md: Corollary 5, on Chebyshev sets whose points are all isolated, is now credited to Klee, who proved it in 1981 for all uniformly rotund Banach spaces. The introduction also says that Corollary 3 answers the second part of Klee's Question 3.4. No argument changed. Later the notation for interior and distance was written with a different command, because GitHub no longer displays the first one. The printed formulas are the same.
- README.md and SOURCES.md: the same credit, Klee's theorem on disjoint coverings by balls, and the exact wording of his question. We checked these statements in a free scan of his paper.
- SOURCES.md: a quotation from a 1991 paper of Klee, Maluta and Zanco, pointed out by the second reader, that gives the background of Corollaries 3 and 4.
