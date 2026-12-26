# Fan–Tringali’s power-monoid length-set conjecture

Lean verification is complete for the full original 2018 conjecture in both ordinary and restricted finitary power monoids of every Dedekind-finite monoid with infinitely many distinct positive powers. Lean also proves the exact reduced natural-number length system. The 18-module proof passed strict source builds, the complete declaration/axiom audit, and stock kernel replay. See the [full theorem and scope](LEAN.md), [statement review](LEAN_REVIEW.md), and [verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-fan-tringali-complete-20261124-162051/receipt.json). The written proof’s separate survey, multiplicity, and relative-cancellativity supplements remain unformalized.

**Proved.** Every nonempty finite subset of the integers at least two is a length set in the power monoids in the original conjecture. In the reduced setting, the same construction prescribes the multiplicity of each length.

A finite grid gadget makes all atomic factorizations correspond to the maximal cliques of a graph. Encoding the grid in a sufficiently large radix preserves the factorizations and their atom status.

- [Complete proof and transfers](PROOF.md)
- [Independent audit](AUDIT.md)
- [Exact graph gadget checker](check.py)
- [Discovery issue #414](https://github.com/1337isnot1337/solved-conjectures/issues/414)

## Prove2Me submissions

- [One subset realizes each spectrum in both monoids](../../integrations/prove2me/missions/fan-tringali-power-monoid-lengths/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_be/hex_e9/Sol_Prove2MeFanTringaliPowerLengths_same_spectrum_both_monoids.lean) · [@ichxorya](https://prove2.me/submissions/9ad1b77d-2238-439d-ac51-c4643bbdac30) · 2026-12-17. Reuses Lean code from this repository. @ichxorya ported Cinna Davis’s Lean formalization, added compatibility lemmas and restated its endpoint using the platform definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FanTringaliMonoid.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
