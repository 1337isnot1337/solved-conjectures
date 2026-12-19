# Oriented general position spectrum nonconstancy conjecture

**Proved.** Every connected finite graph on at least three vertices admits two orientations with different directed general position numbers. In fact, among all finite graphs, exactly the disjoint unions of edges and isolated vertices have a singleton spectrum.

**Lean status:** full. All orientations of a finite simple graph have the same general position number exactly when every vertex has at most one neighbor. This includes the connected case. [Lean source](../../lean/Conjectures/OrientedGPSpectrum.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#orientedgpspectrum)

This settles [Conjecture 4.3 of Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite](https://arxiv.org/html/2604.15909v1#S4.SS1). A greedy path partition yields a low orientation and an induced endpoint set that can be enlarged by one vertex in a high orientation. The proof does not decide whether intermediate values are attained.

[Proof](PROOF.md) · [Audit and literature search](AUDIT.md) · [Executable check](verify.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/903)

**Verification:** Complete written proof, with a separate argument audit and exhaustive finite regression. No external refereeing.
