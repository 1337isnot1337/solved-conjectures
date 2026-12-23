# Alon–Friedgut–Kalai–Kindler’s random independent-set conjecture

**Negative answer to Conjecture 2.9.** A graph can have independence number exactly $`n/8192`$ and retain an independent set of that same size after independent fair vertex sampling with probability tending to one. Even the expected number of vertices lost from the independence number tends to zero. The sampled set may contain a different maximum independent set each time.

[Proof](proof.md) · [Source and prior work](sources.md) · [Verification record](audit.md) · [Finite checks](verify.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1452)

## Why the construction works

The graph contains many copies of a smaller graph. Extra cliques specify a quadratic polynomial indexing a copy to discard. If only one copy fails after sampling, the cliques can point to it. Distinct quadratic polynomials agree at at most two arguments, so this choice interferes very little with each other copy. At each step the chance that two copies fail is small enough to pay for the additional constraints.

For each fixed retention probability $`0\lt p\le1`$ the independence ratio can be at least $`p/4096`$. The same construction contradicts Conjectures 2.8 and 5.1 of the [source paper](https://arxiv.org/abs/2208.06858v2). A regular version follows using an existing switching construction. These consequences count as one result. Levine’s unrestricted hat conjecture and the deterministic hitting-set problems remain separate.

This is a written proof without independent review. The checks are supplementary.

**Lean status:** full. [`AFKKRandomInducedSubgraphs.lean`](../../lean/Conjectures/AFKKRandomInducedSubgraphs.lean) proves the construction and the probability bound for every $`0\lt p\le1`$, and disproves Conjecture 2.9. [`AFKKSamplingConsequences.lean`](../../lean/Conjectures/AFKKSamplingConsequences.lean) disproves Conjectures 2.8 and 5.1 and proves the regular version. No theorem is assumed. See the [formalization scope](FORMALIZATION.md).
