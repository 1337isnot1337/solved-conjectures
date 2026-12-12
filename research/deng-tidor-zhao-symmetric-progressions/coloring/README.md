# Symmetric progressions and Ruzsa’s uniform-set problem

**Full written argument under author audit, 12 December 2026.** [Coloring theorem](proof.md) · [Uniform sets](density.md) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1360)

For every fixed length, one can use subpolynomially many colors on an interval so that at most one pair repeats a color in any nonconstant arithmetic progression of that length. The proof uses a pair of random list families and an orientation of the complete bipartite graph between them. It gives a positive answer to [Deng, Tidor and Zhao’s Conjecture 1.6](https://doi.org/10.1017/S0305004125000106) and its symmetric pattern extensions.

The density argument uses their torus method and the project’s [earlier sixth-power bound](https://github.com/1337isnot1337/solved-conjectures/blob/b27fb6165c636f0c21f315427c28b21d3e76e2fc/research/deng-tidor-zhao-symmetric-progressions/proof.md). It yields the every-power assertion of Ruzsa and a negative answer to [Green’s Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). The precise order of the coloring number in [Erdős 160](https://www.erdosproblems.com/160) is left open. No independent review or Lean verification.
