# Coulangeon–Lazzarini’s two-shell conjecture

**Refuted.** An integral lattice in dimension ten has first two shells that are spherical 2-designs and a third that is not. The first two are cubic shells, of squared norms 4 and 8. The third lies in a coordinate hyperplane and has squared norm 9.

The proof uses a cubic lattice and one extra residue class. A second construction gives orthogonally indecomposable lattices with an arbitrarily long initial run of 2-design shells before a failing shell. Hence no fixed number of initial shells suffices across dimensions.

- [Complete proof](PROOF.md)
- [Lean proof of Conjecture 21’s refutation](../../lean/Conjectures/CoulangeonLazzariniRealLattice.lean)
- [Height nonstationarity for both families](HEIGHT.md)
- [Source and independent audit](AUDIT.md)
- [Exact supplementary enumeration](verify.py)
- [Discovery and review thread, issue #365](https://github.com/1337isnot1337/solved-conjectures/issues/365)

The written proof does not rely on the enumeration. Internally reviewed. Lean checks the original refutation and the elementary arbitrary-delay family. The orthogonally indecomposable construction and height results remain open in Lean. No external refereeing. No least-dimension claim.

## Prove2Me submissions

- [The exact shell sequence of the explicit parity lattice](../../integrations/prove2me/missions/coulangeon-lazzarini-two-shells/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_0d/hex_a7/Sol_Prove2MeTwoShellCounterfamily_arbitrarily_many_initial_designs.lean) · [@mrfancypants](https://prove2.me/submissions/7bdc4b7d-f88f-4e5c-a5cc-98a6e2037f70) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
