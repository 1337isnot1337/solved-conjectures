# Chern–Fu–Lin’s joint Eulerian equidistribution conjecture

**Lean status:** complete. Lean proves the joint descent and inverse-descent equidistribution of Conjecture 6.2 at every length, for the two specified avoidance classes. [Prove2Me](https://prove2.me/submissions/e50e9cff-e2ee-49ef-ae79-e3203290d9d4).

**Proved.** Proves the joint descent and inverse-descent equidistribution of Conjecture 6.2 at every length by exact formal generating functions.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #422](https://github.com/1337isnot1337/solved-conjectures/issues/422)
- [Exact certificate and replay instructions](../../docs/verification.md#chernfulin-joint-eulerian-exact-certificate)

## External Lean proof of the mission goal

[Joint equidistribution at every length and pair of descent counts](../../integrations/prove2me/missions/chern-fu-lin-joint-eulerian/goal.lean) · [Lean proof](../../integrations/mission-proofs/joint_equidistribution.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Equality of every bivariate Eulerian coefficient](../../integrations/prove2me/missions/chern-fu-lin-joint-eulerian/goal.lean) · [@vincentmele](https://prove2.me/submissions/e50e9cff-e2ee-49ef-ae79-e3203290d9d4) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/chern-fu-lin-joint-eulerian.lean)

  At every length, the joint descent and inverse-descent counts for permutations avoiding 2134, 42153 and 24153 equal the joint ascent and inverse-ascent counts for those avoiding 2143, 42135 and 24135. Jaaaayden formalized Chern–Fu–Lin’s Conjecture 6.2 using Claude Opus 5.6. @vincentmele added the Prove2Me wrapper. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/joint_equidistribution.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
