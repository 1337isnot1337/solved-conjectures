# Mauldin’s problem on dimensions of matrix rings

**Related work.** Kiwi S0348 cites the two-by-two theorem here as an input to a partial classification of the high-dimensional spectrum for analytic subrings in matrix sizes at least eight. See the [archived source identifiers](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/catalogue-review-20261228.md#kiwi-sources).

The possible Hausdorff dimensions of Borel subrings of $`M_2(\mathbb R)`$ are exactly

```math
[0,1]\ \cup\ \{2,3,4\}.
```

Thus the answer above one to [R. Daniel Mauldin’s Problem 4.6](https://sites.math.unt.edu/~mauldin/papers/no153.pdf#page=6) is **two, three and four**. The classification also holds for analytic subrings. Requiring the identity makes no difference.

The [proof](PROOF.md) establishes a more general fact along the way. In every finite power of the real line with coordinatewise multiplication, an analytic subring of positive Hausdorff dimension has dimension at least one. The proof lets the coordinate carrying the variation change from one scale to another. It uses a finite-scale Fourier decay theorem of Orponen, de Saxcé and Shmerkin. Trace identities then deal with rings spanning the full matrix algebra.

[Sources and self-audit](REVIEW.md) · [Exact matrix check](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1485)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. No independent mathematical review or external refereeing.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the classification and the dimension gap from one assumed published theorem, the Fourier decay theorem of Orponen, de Saxcé and Shmerkin. The existence of rings of every listed dimension, and the classification above dimension two, are proved without it.

If you use this result, please credit Mauldin for the problem and cite [Cinna Davis](https://itsdavis.com/) and [the proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mauldin-matrix-subrings/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
