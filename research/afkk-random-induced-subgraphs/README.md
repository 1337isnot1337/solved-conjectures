# Preserving the independence number under random vertex sampling

[Complete written argument](proof.md) · [Tracking issue #1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452)

**Research candidate, 11 December 2026.** In [Alon–Friedgut–Kalai–Kindler, Conjecture 2.9](https://arxiv.org/abs/2208.06858v2), the proposed loss is a positive fraction of the graph order for each fixed positive independence ratio. Here is a family of graphs of independence ratio exactly $`1/8192`$ for which a uniformly random induced subgraph retains the **entire** independence number with probability tending to one. Even the expected number of lost vertices in a largest independent set tends to zero.

For every fixed retention probability $`p>0`$ the construction achieves independence ratio at least $`p/4096`$. It uses quadratic polynomials over the integers. These replace the finite-field cubics of the [initial sketch](https://github.com/1337isnot1337/solved-conjectures/issues/1452#issuecomment-7635488476) and simplify the consistency checks.

The same example contradicts the proposed dependent gap (2.8) and bounded-blocker partition (5.1). It leaves Levine's original problem and the separate deterministic hitting questions open. The [hat strategy partial theorem](../levine-hats-independent-sets/README.md) uses a different argument.

A bounded search including [prior attempts on this statement](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/HEAD/attacks/2208.06858__04) has not found a prior resolution. The search and verification are continuing. No independent review or Lean verification is claimed.
