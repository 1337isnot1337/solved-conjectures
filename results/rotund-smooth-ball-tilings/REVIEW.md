# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote the proof. The readers below are two other Claude sessions that did not develop it. These are internal readings by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

Both read the [reviewed version of PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/7da5d2871cb12a9ae9da2b2a45d6224837cd5c5c/research/rotund-smooth-ball-tilings/PROOF.md), with SHA-256 `8fd2d61618541f5a662973975218568495157b4e7b10dcd737053e33393389a3`.

| Reader | Task | Outcome |
| --- | --- | --- |
| First session | mathematical review of the whole proof | Pass, no gap found |
| Second session | search for earlier work, comparison with the printed problem, and a full reading of the proof | Pass, no earlier answer and no gap found |

The points they checked include

- the constants of Lemma 3 for both types of functional,
- the finiteness of the sets of penalties that act on a finite set of coordinates,
- Lemma 4, the convexity of the new unit ball and the bounds between it and the Euclidean combination,
- all cases of the separation of the centres,
- strict convexity, and smoothness through the implicit function theorem,
- the covering property, the density and the incompleteness of the space,
- the wording of the problem in the source, which says "normed space".

The first reader also checked the constants of Lemma 3 numerically. The second reader ran no computation.

## Changes after the readings

PROOF.md is unchanged. The first reader suggested calling the space infinite-dimensional and nonseparable. The second reader pointed out that two theorems of De Bernardi and Veselý hold without completeness, so they limit possible improvements of this result. We checked both statements in their paper and added them to the README and to SOURCES.md.

We later added a quotation from a 1991 paper of Klee, Maluta and Zanco to the README and to SOURCES.md. It shows that part of the question is older than the source paper.

The optional script check.py was then rewritten with explicit failure checks and documented tolerances. It passes for seeds 1 to 3 and fails, as intended, for its three built-in controls that damage the norm.
