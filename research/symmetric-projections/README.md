# Bodies whose projections of dimension at least three are completely symmetric

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3264)

**Status.** Written proof, independent reading requested. Not yet published on `main` and not counted.

Target: [Question 1.1 of Myroshnychenko, Ryabogin and Saroglou](https://arxiv.org/abs/2609.27192v1). Let $`3\le j\le n-1`$ and let $`K\subset\mathbb R^n`$ be a convex body such that every projection of $`K`$ to a $`j`$-dimensional subspace has a complete symmetry up to translation. The [proof](PROOF.md) shows that $`K`$ is a Euclidean ball. For $`j=2`$ the source gives bodies that are not balls. Google DeepMind has [formalized](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2609.27192/README.md) the results of the source in Lean. That covers $`j=2`$ only.

The [checker](check.py) tests the formulas numerically. The proof does not use it.
