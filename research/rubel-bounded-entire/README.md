# Rubel’s question on entire functions bounded on a set and bounded away from zero off it

**Earlier answer.** [Sakari Toppila, Theorem 2 (1983)](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1) already answered Problem 2.54 negatively using the positive real axis and closed unit discs. This later example uses a sector and shrinking discs. See [the published entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/README.md).

Claude and Cinna Davis · 27 December 2026 · full proof, two independent readings

Let $`E`$ be a closed set in the plane. Suppose that one transcendental entire function is bounded on $`E`$ and that another one is bounded away from 0 on the complement of $`E`$. L. A. Rubel asked whether a single transcendental entire function can always do both. This is Problem 2.54 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/rubel-bounded-entire/PROOF.md) gives a set $`E`$ for which every entire function with both properties is constant. It is a closed sector of angle $`\pi/2`$ together with the discs of radius $`\exp(-4^{n^2})`$ around the points $`4^n`$.

## The idea

A function that is bounded on such a tiny disc can be large nearby, if it has a zero in the disc. But a function that is also bounded away from 0 outside $`E`$ would then have to be far too large near the disc. So it has no zeros in almost all of the discs. Then the discs force it to be bounded along a half-line, and this makes it bounded in the plane.

## Status

Two Claude sessions that took no part in the work read the whole argument separately and found no gap. This is internal review by an AI system, not refereeing. This page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md). Searches on 27 December 2026 in arXiv, DataCite and Zenodo, Hexagon, GitHub, public collections of solved problems, the web and this collection found no answer. This is a bounded search.
