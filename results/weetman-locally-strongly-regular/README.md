# Weetman’s finiteness conjecture

**Every connected locally strongly regular graph is finite.** That is, suppose each vertex has $`v`$ neighbors, and the graph induced by those neighbors is a connected noncomplete strongly regular graph with the same parameters $`(v,k,\lambda,\mu)`$ at every vertex. The neighborhoods need not be isomorphic.

The [proof](PROOF.md) covers the remaining case $`\mu=1`$ and $`\lambda>0`$ of [Weetman’s question](https://doi.org/10.1112/jlms/50.2.209). In this case each pair of nonadjacent vertices in a neighborhood has a unique common neighbor there. A matching along shortest paths bounds the growth of distance layers. A spectral estimate shows that an infinite graph would have to grow faster.

[Kaizhe Chen, Conjecture 1.14 and Theorem 1.15](https://arxiv.org/pdf/2610.36620v2#page=7) records the earlier cases due to Weetman and solves $`\mu>1`$. Whether a strongly regular graph with $`\mu=1`$ and $`\lambda>0`$ exists is a separate problem.

**Subsequent revision.** [Chen’s version 3, Theorem 1.16](https://arxiv.org/pdf/2610.36620v3#page=7), covers all local parameters and gives a diameter bound. Chen cites this project in reference 26 as independently proving finiteness for $`\mu=1`$.

[Sources and self-audit](REVIEW.md) · [Exact algebra check](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1636)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit and supplementary rational checks. No independent mathematical review or external refereeing.

**Lean status:** partial. [`WeetmanLocalFinite.lean`](../../lean/Conjectures/WeetmanLocalFinite.lean) and its submodules prove the case $`\mu=1`$ for every $`\lambda`$, which includes the case proved here, and two ranges with $`\mu\ge2`$. No theorem is assumed. The remaining parameters with $`\mu\ge2`$, covered by Chen’s published theorem, are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use this result, please credit G. M. Weetman for the question and Kaizhe Chen for the $`\mu>1`$ case. Cite [Cinna Davis](https://itsdavis.com/) and [the argument in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/weetman-locally-strongly-regular/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

## Prove2Me submissions

The submission treats strongly regular links with one common neighbor for nonadjacent vertices and positive λ. Other parameter ranges remain outside this proof.

- [Weetman finiteness for local μ = 1 and positive λ](../../integrations/prove2me/missions/weetman-locally-strongly-regular/goal.lean) · [@vincentmele](https://prove2.me/submissions/dc653703-9e7a-4dad-b194-d9bc69c47457) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/weetman-locally-strongly-regular.lean)

  A connected simple graph is finite if all its vertex links are finite, connected, noncomplete strongly regular graphs with the same parameters (v, k, λ, 1) and λ > 0. OpenAI Codex and Cinna Davis settled this case of G. M. Weetman’s question. Kaizhe Chen treated μ > 1. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Opus 5.6 and translated the local parameters to Mathlib’s strongly regular graph predicate. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/29185963dbcbe766081bbe0b26a83981e1023ad3/lean/Conjectures/WeetmanLocalFinite.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
