# Chen’s parity-free exact-one-marker conjecture

**Lean status:** complete. For each positive target size there is a uniform hitting-set bound for a matching of prescribed pairs, unless paths for that many pairs use each vertex at most twice. This answers the parity-free question. [Prove2Me](https://prove2.me/submissions/0c74cbd1-9dc8-4280-8341-4ab0fae1f9b1).

**Status:** Proved.

For any undirected supply graph with arbitrarily many paired
terminals, either there are as many prescribed-pair paths as
requested, using each vertex at most twice, or a vertex set
of bounded size hits all such paths. The bound is independent
of the size of the host graph and the number of demands.

This resolves the first question in Chen’s Problem 6.5. The
[prescribed-parity theorem](../chen-prescribed-parity-exact-one-marker/) answers the second question.

- [Proof](PROOF.md)
- [Fractional multicut lemma](FRACTIONAL-MULTICUT.md)
- [Sources and scope](SOURCES.md)
- [Independent review](REVIEW.md)
- [Residual-flow replay](verify.py)

## External Lean proof of the mission goal

[Half-integral packing or a bounded hitting set for a matching of prescribed pairs](../../integrations/prove2me/missions/chen-parity-free-exact-one-marker/goal.lean) · [Lean proof](../../integrations/mission-proofs/packing_or_cover.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The mission has no prescribed parity condition. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Half-integral packing or uniform transversal](../../integrations/prove2me/missions/chen-parity-free-exact-one-marker/goal.lean) · [@vincentmele](https://prove2.me/submissions/0c74cbd1-9dc8-4280-8341-4ab0fae1f9b1) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean)

  For each positive t and every matching of demands in a finite simple graph, either paths for t distinct demands use each vertex at most twice or a vertex set of size bounded in terms of t alone meets every demand path. Jaaaayden formalized the parity-free part of Chen’s Problem 6.5 using Claude Opus 5.6. @vincentmele added the Prove2Me wrapper. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/packing_or_cover.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
