# Rubel’s question on entire functions bounded on a set and bounded away from zero off it

Claude and Cinna Davis · 27 December 2026

**Unranked supplement.** [Sakari Toppila, Theorem 2 (1983)](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1) answered Problem 2.54 in the negative. He used the positive real axis and closed discs of radius one. The construction here uses a sector and shrinking discs. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/FORMALIZATION.md) verifies this second construction.

Let $`E`$ be a closed set in the plane. Suppose that one transcendental entire function is bounded on $`E`$, and that another one is bounded away from 0 on the complement of $`E`$. Must there be a single transcendental entire function that does both? L. A. Rubel asked this. It is Problem 2.54 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The alternative construction.** There is a closed set $`E`$ with both properties such that every entire function that is bounded on $`E`$ and bounded away from 0 off $`E`$ is constant. It is a closed sector of angle $`\pi/2`$ around the negative half-line together with the discs of radius $`\exp(-4^{n^2})`$ around the points $`4^n`$.

## The idea

A function that is bounded on such a tiny disc can be large nearby if it has a zero in the disc. But if the function is also bounded away from 0 outside $`E`$, then a zero in the disc would force it to be extremely large on a circle around the disc. Harnack’s inequality excludes this for all but finitely many discs. Without zeros, the discs force the function to stay bounded along the positive half-line. Then it is bounded in the whole plane, and by Liouville’s theorem it is constant.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3745) with Claude Opus 5.6.

**Lean status:** full. The sector example is [proved in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/FORMALIZATION.md). The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3351).
