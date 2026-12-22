# The lower oriented general position NP-hardness conjecture

**Status:** proved by a written argument.

**Lean status:** partial. In every finite graph with two distinct leaves, the orientations of general position number two are in bijection with the ordered Hamilton paths. This proves the identity reduction. The complexity results and running times remain written. [Lean source](../../lean/Conjectures/LowerOrientedReduction.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#lowerorientedreduction)

The decision problem in Conjecture 5.3 of [*The general position number of digraphs*](https://arxiv.org/html/2604.15909v1#S5.Thmtheorem3) is NP-complete, even for planar bipartite graphs with two leaves and every other vertex of degree three. In any graph with at least two leaves, an orientation of general position number two exists exactly when the graph has a Hamilton path.

- [Proof](PROOF.md)
- [Scope and audit](AUDIT.md)
- [Reproducible finite regression](verify.py) (not used in the proof)
- [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/874)
