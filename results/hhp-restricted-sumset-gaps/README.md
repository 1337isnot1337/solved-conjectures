# Hegyvári–Hennecart–Plagne bounded-gap threshold

Suppose every sufficiently large integer is the sum of $`h`$ members of a positive integer set $`A`$, with repetition allowed. What is the least $`k`$ for which the sums of exactly $`k`$ distinct members have bounded gaps? Let $`k(h)`$ be the maximum of that number over all such sets.

**Partial result on the growth question.** The leading constant on the double-logarithmic scale is sharp.

```math
\lim_{h\to\infty}\frac{\log\log k(h)}h=\log 2.
```

A single basis at each order forces long gaps at every arity up to the lower bound simultaneously. The proof uses the block method of Hegyvári, Hennecart and Plagne with Leo Gao’s mixed-radix denominations. The upper bound uses Gao’s progression estimate. The ratio between the bounds for $`k(h)`$ itself is still large. Finiteness already follows from earlier results.

[Proof](PROOF.md) · [Sources and review](REVIEW.md) · [Arithmetic checks](verify.py) · [Original question, page 2](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=2)

**Lean status:** partial. [`HHPRestrictedSumsetGaps.lean`](../../lean/Conjectures/HHPRestrictedSumsetGaps.lean) proves the lower-bound construction unconditionally, using only the standard axioms. The upper bound and the limit are proved from the published Hegyvári–Hennecart–Plagne density theorem and Theorem 1 of Gao’s unrefereed manuscript, which enter as explicit hypotheses. See the [formalization scope](FORMALIZATION.md).

The written argument received independent review within the research team. The finite checks illustrate the construction. External refereeing remains pending.
