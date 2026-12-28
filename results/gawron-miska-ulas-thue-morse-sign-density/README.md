# Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture

**Disproved.** Exact signed block identities show both alleged zero-density exceptions instead have strictly positive lower densities.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #440](https://github.com/1337isnot1337/solved-conjectures/issues/440)

**Stronger theorem:** [The signs have exact relative density 1/2 on every arithmetic progression](EXACT_DENSITY.md).

[Jinmin Yu, Wenzhong Lei and Shaofang Hong](https://arxiv.org/abs/2606.25825v1) prove a different conjecture of the same authors on the same power series. Their theorem concerns unbounded coefficient magnitudes for every integer power at least two. Conjecture 5.8 here concerns frequencies of signs.

**Lean status: complete for original Conjecture 5.8.** [Source-matched proof and verification receipt](LEAN.md). Both exception sets satisfy the full finite-prefix estimates; strict compilation, all-owned axiom audit, and independent kernel replay passed for the three-module closure. The stronger exact-density theorem is not formalized here.

## Prove2Me submissions

- [Positive lower density in both residue classes](../../integrations/prove2me/missions/gawron-miska-ulas-thue-morse-sign-density/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_8c/hex_b7/Sol_Prove2MeThueMorsePositiveExceptions_both_lower_density_bounds.lean) · [@mrfancypants](https://prove2.me/submissions/29a833c1-6abc-4128-b6b9-0554e2f803d5) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
