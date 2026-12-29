# Rossi’s permutohedron characteristic-polynomial conjecture

**Proved.** For every integer n at least 3, the characteristic polynomial has n distinct positive roots: n−2 below one, one at one, and one above one. This is Conjecture 6.16, without the separate q-deformation.

The proof constructs a uniform sign grid for the corresponding shifted Eulerian polynomial. An alternating exponential expansion controls the endpoints, and conjugate poles control the bulk. Exact integer signs cover the finite initial range.

**Another proof of the same statement.** This project recorded its [written proof](https://github.com/1337isnot1337/solved-conjectures/commit/8008d3f3c796f4463c790e6533fc59ab8dd05583) on 24 November 2026 and the [complete Lean proof](https://github.com/1337isnot1337/solved-conjectures/commit/95b8f952d5f95ac1c87031d4a109bdc810e79165) on 25 November. [Salem Levinstein’s 26 November paper](https://doi.org/10.5281/zenodo.24569714) also gives the three root counts. Its [definition](https://github.com/s66lem/conjectures/blob/2940a638f52617e27ed7041e6aac6a54f02f5414/lean/Conjectures/RossiPermutohedronRealRoots.lean#L147-L154) expands the same Eulerian formula, and its [Lean statement](https://github.com/s66lem/conjectures/blob/2940a638f52617e27ed7041e6aac6a54f02f5414/lean/Conjectures/RossiPermutohedronRealRoots.lean#L3179-L3185) covers every $`n\ge3`$. We compared the statements without rebuilding the external proof.

[A 21 December report at the Omega Institute](https://github.com/the-omega-institute/trureturing/issues/46193#issuecomment-7900338490) describes a local Lean replay of the face-lattice theorem for all $`n\ge3`$. It links the [original registration](https://github.com/the-omega-institute/trureturing/issues/46138#issuecomment-7900338872) and states that repository admission and publication were pending. This is a report of another formalization.

**Related result.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P001618/v/1/paper.pdf#page=2) credits this result on all roots in ordinary type A. His [Theorem 4.1](https://worldresearchstate.com/research/papers/WRS-P001618/v/1/paper.pdf#page=5) addresses rational roots for broader families. For a Coxeter permutohedron of rank at least two, it identifies one as the only rational root, with multiplicity one.

- [Complete proof](PROOF.md)
- [Independent audit](AUDIT.md)
- [Complete Lean formalization](FORMALIZATION.md)
- [Exact finite checker](check.py)
- [Discovery issue #406](https://github.com/1337isnot1337/solved-conjectures/issues/406)
