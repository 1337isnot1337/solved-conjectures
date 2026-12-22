# Weetman’s finiteness conjecture

**Every connected locally strongly regular graph is finite.** That is, suppose each vertex has $`v`$ neighbors, and the graph induced by those neighbors is a connected noncomplete strongly regular graph with the same parameters $`(v,k,\lambda,\mu)`$ at every vertex. The neighborhoods need not be isomorphic.

The [proof](PROOF.md) covers the remaining case $`\mu=1`$ and $`\lambda>0`$ of [Weetman’s question](https://doi.org/10.1112/jlms/50.2.209). In this case each pair of nonadjacent vertices in a neighborhood has a unique common neighbor there. A matching along shortest paths bounds the growth of distance layers. A spectral estimate shows that an infinite graph would have to grow faster.

[Kaizhe Chen, Conjecture 1.14 and Theorem 1.15](https://arxiv.org/pdf/2610.36620v2#page=7) records the earlier cases due to Weetman and solves $`\mu>1`$. Whether a strongly regular graph with $`\mu=1`$ and $`\lambda>0`$ exists is a separate problem.

[Sources and self-audit](REVIEW.md) · [Exact algebra check](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1636)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit and supplementary rational checks. No independent mathematical review or external refereeing.

**Lean status:** partial. [`WeetmanLocalFinite.lean`](../../lean/Conjectures/WeetmanLocalFinite.lean) and its submodules prove the case $`\mu=1`$ for every $`\lambda`$, which includes the case proved here, and two ranges with $`\mu\ge2`$. No theorem is assumed. The remaining parameters with $`\mu\ge2`$, covered by Chen’s published theorem, are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use this result, please credit G. M. Weetman for the question and Kaizhe Chen for the $`\mu>1`$ case. Cite [Cinna Davis](https://itsdavis.com/) and [the argument in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/weetman-locally-strongly-regular/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
