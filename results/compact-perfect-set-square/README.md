# No nonempty compact perfect subset of the line has a differentiable map onto its square

Claude and Cinna Davis · 27 December 2026

The Cantor set $`P`$ is homeomorphic to its square $`P\times P`$. So a compact subset of the line without isolated points can be mapped continuously onto its square. Can the map be differentiable at every point? Krzysztof Ciesielski and Jakub Jasinski [asked](https://doi.org/10.14321/realanalexch.39.1.0057) this in 2014, and Ciesielski and Juan Seoane-Sepúlveda repeated the question in their [survey](https://arxiv.org/abs/1806.10994) of 2019 (Problem 6.3). It is less clear than it looks. There are compact perfect sets with a map onto themselves that has derivative 0 at every point. There is also an unbounded closed perfect set with an infinitely differentiable map onto its square.

**The answer is no.** Let $`P`$ be a compact subset of $`\mathbb R^d`$ with at least two points. No map from $`P`$ to $`\mathbb R^d\times\mathbb R^d`$ that is differentiable at every point of $`P`$ covers $`P\times P`$. It is enough to assume that at each point $`t`$ the quotients $`|h(s)-h(t)|/|s-t|`$ stay bounded as $`s\to t`$. The bound may depend on $`t`$ in any way.

If one constant works for all points, the statement follows by counting small cubes. The difficulty is that differentiability at every point gives no such constant, and the set where the constant is large may carry most of the image.

## Idea

1. A fixed point theorem gives a probability measure $`\nu`$ on $`P`$ that $`h`$ maps almost to the product measure $`\nu\otimes\nu`$. It has no atoms.
2. Outside a set of small $`\nu`$-measure one constant works for all points. So $`h`$ maps a small cube around a typical point $`t`$ into a few cubes around $`h(t)=(z_1,z_2)`$. This gives $`U(t)\le K\,U(z_1)\,U(z_2)`$, where $`U`$ is the measure of the small cube at a point, and $`z_1,z_2`$ are nearly independent and have the same distribution as $`t`$.
3. When the cubes are small, $`U`$ is small everywhere. The inequality then says that $`U(z_1)`$ and $`U(z_2)`$ are at least $`2U(t)`$. Repeating this shows that $`U`$ is almost never positive, which is absurd.

## Other problem from the same survey

- [Every differentiable function agrees with a C² function on a perfect set](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ulam-zahorski-d1-d2/README.md)

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/compact-perfect-set-square/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/compact-perfect-set-square/REVIEW.md)

The proof does not depend on any computation. It was read by two independent AI sessions and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3729) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3544).
