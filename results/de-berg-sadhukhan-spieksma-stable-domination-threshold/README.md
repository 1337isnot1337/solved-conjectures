# de Berg–Sadhukhan–Spieksma’s stable domination threshold

**Lean status:** complete. The degree-two approximation scheme and the linear recourse obstruction on bipartite subcubic graphs give the exact threshold in the vertex-arrival model. The extension to deletions is separate. [Prove2Me](https://prove2.me/submissions/3ac2b258-e11d-4f07-8f07-e26e2f90bb51) · [Subcubic obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/f1476112266b8190a7f01a596ff6c089d9256ab2/integrations/mission-proofs/subcubic_barrier.lean).

**Resolved.** In the vertex-arrival model, minimum dominating
set admits a stable approximation scheme precisely for
maximum-degree bounds at most two. At maximum degree three,
even on bipartite graphs, some fixed approximation guarantee
strictly greater than one requires linear worst-case
recourse. The proof uses an online degree reduction and a
bounded-size block algorithm for the positive direction.

**Shared Lean package.** Every positive tolerance admits a bounded-recourse approximation scheme at maximum degree two. The shared package does not cover the degree-three obstruction. [Lean source](../../lean/Conjectures/StableDominationThreshold.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#stabledominationthreshold)

- [Proof](PROOF.md)
- [Extension to vertex deletions](FULLY-DYNAMIC.md)
- [Sources and attribution](SOURCES.md)
- [Exact regression checks](verify.py)
- [Discovery and review issue #996](https://github.com/1337isnot1337/solved-conjectures/issues/996)

**External Lean proof.** [Jaaaayden’s Lean proof](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeStableDominationThreshold/degree_two_scheme.lean#L980) verifies the degree-two approximation scheme with bounded recourse. It does not cover the degree-three obstruction. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

The written proof is combinatorial.

- [Independent mathematical review](REVIEW.md)
- [Sharp dependence on the error tolerance](SHARP-RECOURSE.md)

## Prove2Me submissions

- [Uniformly bounded recourse at any tolerance for degree two](../../integrations/prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/goal.lean) · [Lean port](../../integrations/mission-proofs/live/de-berg-sadhukhan-spieksma-stable-domination-threshold.lean) · [@vincentmele](https://prove2.me/submissions/3ac2b258-e11d-4f07-8f07-e26e2f90bb51) · 2026-12-20. Port of [Jaaaayden’s Lean proof](https://github.com/Jaaaayden/erdos-lean-proofs/tree/0bececa0313285a61ee2ecaee9c04bc044e8d076), written with Claude Opus 5.5 and adapted here.

This proves the degree-two scheme. The degree-three lower bound is separate.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Linear recourse at a fixed tolerance on bipartite subcubic inputs](../../integrations/prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/subcubic-barrier.lean) · [Lean proof](../../integrations/mission-proofs/subcubic_barrier.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the degree-three obstruction, for deterministic strategies. The degree-two scheme is separate. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
