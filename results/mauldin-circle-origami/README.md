# Mauldin’s circle subgroup problem

**Yes.** There is a subgroup of the unit circle for which every countable cover has a member whose intersection with the subgroup has lower box dimension one, yet the entire field it generates has Hausdorff dimension zero. This answers [R. Daniel Mauldin, Problem 4.8](https://sites.math.unt.edu/~mauldin/papers/no153.pdf#page=6).

The [proof](PROOF.md) builds a compact set of angles. At each stage there are more labels than points in the tuples under consideration. The branch belonging to a chosen label can expand while the others stay put. Every tuple misses at least one label, which gives it a very fine, cheap cover. At the same time every open piece of the compact set has many points at every sufficiently fine resolution.

The result covers ordinary ring generation and the origami construction by line intersections. It separates the two dimension tests even for prescribed Hausdorff gauges and arbitrarily slow losses in covering numbers. The final section shows how to enlarge the group to a zero-dimensional one whose folds yield the whole plane, as a consequence of theorems of Liang Yu, Edgar and Miller, and Buhler and coauthors.

[Sources and self-audit](REVIEW.md) · [Finite construction check](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1527)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. No independent mathematical review or external refereeing.

**Lean status:** full. [`MauldinCircleOrigami.lean`](../../lean/Conjectures/MauldinCircleOrigami.lean) proves the whole quantitative theorem and the answer to Problem 4.8 with only the standard axioms. The consequence in the final section, which uses theorems of other authors, is not formalized. See the [formalization scope](FORMALIZATION.md).

If you use this result, please credit Mauldin for the question and cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mauldin-circle-origami/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
