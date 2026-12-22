# Kovalev’s linear Lipschitz clustering questions

**Answered.** Constructs convex-hull-preserving finite-subset retractions with a dimension-free linear Lipschitz bound, uniformly for every target size.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #453](https://github.com/1337isnot1337/solved-conjectures/issues/453)
- [Short proof for consecutive sizes](CONSECUTIVE.md)

**Lean status:** full. [`KovalevLipschitzClustering.lean`](../../lean/Conjectures/KovalevLipschitzClustering.lean) proves the retraction theorem for every real or complex normed space, with only the standard axioms and no assumed theorem. The cited lower bound and the extension to spaces with a barycenter are not formalized. See the [formalization scope](FORMALIZATION.md).
