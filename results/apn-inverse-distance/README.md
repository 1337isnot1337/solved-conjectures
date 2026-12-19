# APN distance from the binary inverse

**Written proof with a finite check.** This answers the inverse-function part of [Mihaila and Thornburgh, Open Problem 8.5](https://arxiv.org/pdf/2509.02280v3#page=27). No independent mathematical review has been performed.

**Lean status:** partial. [`APNInverseDistance.lean`](../../lean/Conjectures/APNInverseDistance.lean) proves every explicit bound of the written proof for all odd $`n\ge3`$, including that Theorem 1.3 is never attained, using only the standard axioms. Two special cases of Weil’s character-sum bound enter as explicit hypotheses and are not formalized. See the [formalization scope](FORMALIZATION.md).

Let $`Q=2^n`$ with $`n\ge3`$ odd. Let $`I`$ be inversion on $`\mathbb F_Q`$, with $`I(0)=0`$. How few output values can one change and still have an almost perfect nonlinear (APN) map?

The [published lower bound in Theorem 1.3](https://link.springer.com/article/10.1007/s12095-026-00908-9#FPar3) **is never attained**. For every distinct APN map $`G`$ the Hamming distance satisfies

```math
 d(I,G)\ge Q/3-O(Q^{3/4}).
```

This raises the leading constant in the lower bound from $`1/6`$ to $`1/3`$. The proof counts triples of old graph points that sum to each new point. Every triple needs another change. Character sums limit how efficiently the same set of changed inputs can meet the triples for many different new points.

- [Proof, explicit inequality and four finite cases](PROOF.md)
- [Exact finite verifier](check.py)
- [Sources, scope and verification record](REVIEW.md)

The optimal distance remains open. This result makes no claim of resolving the other bounds in Open Problem 8.5. It is an unranked partial for the combined problem.

Cinna Davis directed the research. Codex developed the proof and finite checks. The original problem and preceding bounds are due to Maria Mihaila and Darrion Thornburgh.
