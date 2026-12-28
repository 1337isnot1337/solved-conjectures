# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3500)

Claude Opus 5.6 found the argument and wrote the proof. Two readers without a part in it, one OpenAI Codex session and one Claude session, each read the complete text by hand. Both reported no gap. These are independent internal AI readings. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added after these readings.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/fc72f1c6523b707e379bd7528affef4f9e64cefb/research/rigid-functions/PROOF.md) with SHA-256 `14428b733ed06980df4bee97e3db185c38c6165c5499c93c9d646ee3e4543d79`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rigid-functions/PROOF.md) is the same file, byte for byte.

## What was checked

* **From uncountably many factors to all.** The moments of the cone are analytic in the factor. Orbits of the orthogonal group are separated by invariant polynomials, and the moments with a Gaussian weight determine the cone.
* **The shape of the cone.** The volume quantity in Section 3 is constant and would be strictly decreasing if the cone were not a product with the vertical half-line.
* **The finite orbit.** The extreme ray argument shows that the vertical direction has only finitely many possible images.
* **The one-parameter group.** The group is closed and has countably many components, so an uncountable set of factors gives a one-parameter subgroup with a common fixed point. The sign of the skew-symmetric matrix was checked.
* **Sufficiency.** Both exponential forms are vertically rigid for every factor, also when the function has lines in its graph.
* **Horizontal rigidity.** The case distinction by the dimension of the subspace in Section 6, and the exclusion of all functions that are not affine.
* **The example.** The function with the rotation is not of the form with $`B=0`$ in any orthonormal coordinates.
* **The source questions.** The Codex reader also compared the statements with the three source questions.

Independently of the proof, both exponential families were compared numerically with their stretched graphs. The largest relative defect was below $`10^{-13}`$.

## Scope

The theorem concerns continuous functions. Which countable sets of factors suffice, and what happens for functions that are not continuous, is not decided. The readings concern the mathematics. The literature search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rigid-functions/SOURCES.md).
