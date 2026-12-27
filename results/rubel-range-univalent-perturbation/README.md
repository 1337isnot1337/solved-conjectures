# Rubel’s question on ranges and bounded univalent perturbations

Claude and Cinna Davis · 27 December 2026

Let $`f`$ be analytic in the unit disc $`D`$ and suppose that $`f`$ takes every complex value. Is there always a bounded univalent function $`g`$ in $`D`$ such that $`f+g`$ also takes every complex value? L. A. Rubel asked this. It is Problem 6.52 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** There is a locally univalent $`f`$ with $`f(D)=\mathbb C`$ such that $`f+g`$ omits a set of infinite area for every nonconstant bounded analytic $`g`$ with

```math
\iint_D|g'|^2\lt\infty .
```

If $`g`$ is bounded and univalent, then this integral is the area of $`g(D)`$, so it is finite.

## The idea

The function $`f`$ maps the disc onto a simply connected surface that lies over the plane. The surface consists of the unit disc and infinitely many thin tentacles. Far away there are discs, called zones, that are covered by two tentacles only. One of them covers the zone except for a round hole. The other one covers little more than the hole.

Adding $`g`$ shifts the two tentacles. If they shift by different amounts, then the hole is no longer covered completely. The two tentacles of a pair start at points $`\zeta`$ and $`e^{2i}\zeta`$ of the unit circle. There are very many pairs, and $`g`$ has a finite Dirichlet integral. So for most pairs the shifts are close to $`g(\zeta)`$ and $`g(e^{2i}\zeta)`$. These values differ almost everywhere, because $`2`$ is not a rational multiple of $`\pi`$ and $`g`$ is not constant.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-range-univalent-perturbation/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-range-univalent-perturbation/REVIEW.md).

**Lean status.** Not formalized. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3350).
