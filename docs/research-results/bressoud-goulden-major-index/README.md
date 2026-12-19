# The tournamented major-index question

**Partial results, 12 December 2026.** For a word of prescribed multiplicities, project to each pair of letters. In each projection add the positions where the next letter beats the current one in the tournament. Must the numbers of words of each total score increase weakly and then decrease weakly? The general question remains open.

- **Every orientation, given counts.** The [effective criterion](effective.md) reduces a sufficient condition to two rational inequalities after sorting the multiplicities. It applies, for instance, to at least four letters with arbitrary multiplicities at least 120. It also accepts some profiles in which almost every letter occurs once. The proof controls conditional variances and [Fourier integrals](effective-fourier.md) uniformly over deletion orders. See the [scope and checks](effective-sources.md).
- **Every order, given a structural condition.** If every letter occurs once and deleting a single vertex leaves a transitive tournament, the [one-vertex theorem](apex.md) proves unimodality. The exceptional letter may beat any subset of the others. The proof includes an [exact finite certificate](check_apex.py). See its [source record](apex-sources.md).

These results concern the remaining half of the [1985 question](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14). [Yassine Smara's counterexample](../../../results/bressoud-goulden-unimodality/README.md) settles the joint assertion by disproving it for inversions. Its Lean verification concerns that disproof alone. Both additions here have author checks without independent review or Lean verification. The effective theorem has a written proof and the one-vertex proof is computer-assisted.

## Reproduction

Run these standard-library checks from the repository root with Python 3.12 or later.

```sh
python3 docs/research-results/bressoud-goulden-major-index/check_effective.py
python3 docs/research-results/bressoud-goulden-major-index/check_apex.py
```

The first checks the numerical bounds, the choice of minimizing order and conditional moments against 111,444 directly scored words. It also checks a word profile with a unique mode one unit above the mean. The second certifies the finite ranges of the one-vertex proof, including all binary orientation strings through 17 vertices.

The [research record](https://github.com/1337isnot1337/solved-conjectures/issues/1263) tracks earlier partial results and the unrestricted problem. [Caleshu's notes](https://github.com/Caleshu/math-conjectures/tree/7d95536429e0e29e87ec58fd59e20ac93d88e4ec/ResearchNotes/BressoudGoulden) give, in particular, the deletion recurrence and the variance formula used here.
