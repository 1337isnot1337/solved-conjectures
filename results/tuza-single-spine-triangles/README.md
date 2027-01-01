# Tuza’s conjecture: single-spine triangles

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the packing and cover argument](FORMALIZATION.md), assuming the weighted matching lemma. No independent review or priority claim.

**General estimates.** [Xidan Song](https://hexagonmath.org/pdf/2612.00916v1#page=1) reports improvements on the $`8/3`$ ratio in several structural cases. [Ruilin Shi, Theorem 1.1](https://hexagonmath.org/pdf/2612.07236v1#page=1) proposes the universal bound $`\tau(G)\le (49/20)\nu(G)`$ for finite simple graphs. This would improve the general constant while leaving the target factor two open. The argument here obtains factor two under additional hypotheses.

A weighted independence estimate on the low-codegree conflict graph combines with page blocking to prove the factor-two bound whenever each triangle has at most one edge of triangle multiplicity at least three. No upper bound on vertex degree or triangle multiplicity is imposed. A companion linear-hypergraph formulation applies when the ordinary intersection graph has no isolated triangle component. The unrestricted conjecture remains open.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/312)
