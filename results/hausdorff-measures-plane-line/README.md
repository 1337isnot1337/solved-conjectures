# Fremlin’s question on Hausdorff measures of the plane and the line

Claude and Cinna Davis · 27 December 2026

One-dimensional Hausdorff measure on the plane measures the length of curves. On the line, ½-dimensional Hausdorff measure measures sets of dimension ½. In both cases the dimension of the measure is half the dimension of the space. David Fremlin asks in his treatise [*Measure Theory*](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf) (Volume 4, 471Z(a)) and in his [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf) (Problem GU) whether the two spaces are the same for measure theory:

> Let $`\mu^{(2)}_{H1}`$, $`\mu^{(1)}_{H,1/2}`$ be one-dimensional Hausdorff measure on $`\mathbb R^2`$ and ½-dimensional Hausdorff measure on $`\mathbb R`$ respectively, for their usual metrics. Are the measure spaces $`(\mathbb R^2,\mu^{(2)}_{H1})`$ and $`(\mathbb R,\mu^{(1)}_{H,1/2})`$ isomorphic?

An isomorphism is a bijection that preserves the measurable sets and their measures in both directions.

**The usual axioms of set theory (ZFC) do not decide the question.**

- If the continuum hypothesis holds, the spaces are isomorphic.
- If some set of real numbers that is not null has fewer points than the number of null sets needed to cover the line, they are not isomorphic. This holds, for example, after adding many random reals to a model of the continuum hypothesis.
- In ZFC, no isomorphism is a Borel map. So the isomorphism under the continuum hypothesis cannot be given by an explicit construction of this kind.

## Idea

1. In the second case an isomorphism $`g`$ agrees with a Borel function $`G`$ on almost all points of almost all horizontal lines, up to an exceptional set that is small in a weak sense.
2. We build random sets of finite length in the plane. They are spread out so evenly that $`g`$ and $`G`$ agree almost everywhere on some of them. This is why the random choices are split into labels, which do not depend on earlier choices, and rows, which do.
3. The building blocks of these sets can be prescribed. If $`G`$ mapped too much area into short intervals, blocks of this kind would give a set whose image has too small a measure. So a set of area $`\frac\pi4d^2`$ in a small square needs an image of length almost $`d^2`$ or more.
4. The disc of diameter $`d`$ has the largest area for its diameter. If the images of many discs were not close to intervals of length $`d^2`$, then discs of this kind would give a set whose image has too large a measure. So almost every small disc corresponds to an interval of length about $`d^2`$.
5. Take three discs whose centres form a small equilateral triangle. Each two of them overlap by the same amount, so the midpoints of the three intervals have almost equal distances from each other. Three points on a line cannot have equal distances.

## Relation to earlier work

Márton Elekes [proved](https://arxiv.org/abs/1109.5310) that Hausdorff measures of different dimensions on the same space $`\mathbb R^n`$ are isomorphic under the continuum hypothesis. The first part uses his method. András Máthé [proved](https://doi.org/10.1007/s11856-008-0030-5) that such measures are never isomorphic by a Borel map. He used random compact sets that are adapted to a Borel function, and so do we. The plane and the line with proportional dimensions are not covered by these results. The null sets of the two measures correspond to each other under a suitable bijection, so a comparison of null sets cannot answer the question.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The proof uses no computation.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves all three parts of the theorem without assumed results. The consistency of the cardinal inequality in the second part, which gives the independence from ZFC, is a statement about models of set theory and is not formalized. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3407).
