# Benfield–Lippard’s stable Waring-gap symmetry conjecture

**Disproved.** Conjecture 10.1 predicts that the largest stable exception equals twice the number of stable exceptions minus one whenever the exponent is a power of two. At exponents 64 and 128 the largest exception is strictly smaller. This also refutes the authors’ intended finite-domain version of Conjecture 10.2.

The proof identifies the entire stable exception monoid in each counterexample, not a finite range of tested offsets. A small exact arithmetic certificate and a separate Apéry-set argument verify the defects.

- [Proof and exact certificate](PROOF.md)
- [Independent audit](AUDIT.md)
- [Discovery issue #398](https://github.com/1337isnot1337/solved-conjectures/issues/398)

The [parity conjecture](../benfield-lippard-waring-gap-parity/) is separate. No claim is made about the asymptotic ratio.

## Lean status

**Complete for the source formulation.** Lean proves both counterexamples with one cutoff for the entire gap set at each exponent. The proof uses the published Lean formalization of the fixed-length positive-power representation theorem. [Exact Lean scope and receipts](LEAN.md)

## Prove2Me submissions

- [Uniform stable gap sets at exponents 64 and 128](../../integrations/prove2me/missions/benfield-lippard-waring-gap-symmetry/goal.lean) · [Lean port](../../integrations/mission-proofs/live/benfield-lippard-waring-gap-symmetry.lean) · [@vincentmele](https://prove2.me/submissions/d5bbf6a2-d72b-478f-bd74-855ee222594c) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/WaringGapSymmetry.lean). Includes work from the trureturing project and the waring-lean4 authors.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
