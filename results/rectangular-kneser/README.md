# Kneser’s inverse theorem fails for rectangular lower density

How much can a sumset shrink without acquiring a periodic pattern? In the positive integers, Kneser’s theorem forces eventual periodicity when the lower density of a sumset falls strictly below the sum of the two lower densities.

**Lean status:** full. A single set in the positive quadrant has the stated lower-density gap, full upper sumset density and arbitrarily large filled squares. Both conclusions of Question 16.4 fail, even allowing errors of zero upper rectangular density. [Lean source](../../lean/Conjectures/RectangularKneser.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#rectangularkneser)

[Ethan Ackelsberg and Florian K. Richter, Question 16.4](https://arxiv.org/pdf/2604.12864v1#page=112), ask for the corresponding statement on the positive integer lattice, measuring density in rectangles anchored at the origin. Both sides tend to infinity independently.

**The answer is no, even for two copies of the same set.** The [construction and proof](PROOF.md) give a set $`A`$ for which

```math
\underline d(A+A)
\ \le\ \frac{65409}{65536}
\ \lt\ \frac{65472}{65536}
\ \le\ 2\underline d(A),
\qquad
\overline d(A+A)=1.
```

The sumset has no rectangular density. In particular, it cannot agree with a periodic set up to errors of upper rectangular density zero. The proposed subgroup formula fails as well.

Begin with all even columns. At widely separated scales, empty a thin diagonal strip and fill a triangle just above it. Every anchored rectangle either loses very little or reaches far enough into the triangle to make up most of the loss. But a sum with odd first coordinate inside the strip needs an odd column from a much smaller scale. Subtracting that point leaves its partner in the empty strip. This excludes a positive proportion of points far from both axes.

![The diagonal strip and filled triangle, with an anchored test rectangle](strip.svg)

The strip width is exaggerated to one eighth of the side for visibility. The proof uses a width of $`N/128`$. The drawing shows one stage and omits earlier edits.

## Evidence and scope

* [Proof](PROOF.md) with explicit bounds for all aspect ratios and extension to higher dimensions.
* [Exact finite checks](check.py) of the rectangle estimates and an exhaustive sumset calculation in a small two-stage model.
* [Source comparison and proof audit](REVIEW.md), including the distinction from Griesmer’s restricted-density results and the unrelated Plünnecke inequality.

The written construction and the Lean proof have not had independent mathematical review or peer review. It does not classify every pair of sets with a strict density deficit.

The construction was developed by OpenAI Codex in Cinna Davis’s [research project](https://github.com/1337isnot1337/solved-conjectures/issues/1419). If you use it, please credit its authors, cite [Cinna Davis’s site](https://itsdavis.com/) and the [specific proof record](https://github.com/1337isnot1337/solved-conjectures/issues/1419), and credit Ackelsberg and Richter for the question. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
