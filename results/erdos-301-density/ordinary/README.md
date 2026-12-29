# A three-summand upper bound for Erdős 301

**Partial theorem.** Let $f(N)$ be the largest size of a subset of the first $N$ positive integers in which no reciprocal is the sum of two or more other reciprocals, with all denominators distinct. Then

```math
 \limsup_{N\to\infty} f(N)/N\le179/240.
```

The proof uses just three summands and one family of two-summand identities. With three summands alone the upper bound is $3/4$. There are also linearly many disjoint three-summand identities realizing every pair mark beyond any fixed prime cutoff. Thus the uniform deletion theorem for [compatible splits](../tree-removal.md) and [intermediate marks with a common position](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-301-density/crossing/common.md) cannot hold for arbitrary crossings. The unrestricted ordinary limit and exact constant are still open here.

[Proof and interval inequality](proof.md) · [Second-moment argument](second-moment.md) · [Finite checks](check_marginals.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1487)

## Sources and distinction

The original question asks for an estimate. See Erdős and Graham, [*Old and new problems and results in combinatorial number theory* (1980), printed p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33), and the all-distinct convention in [problem 301](https://www.erdosproblems.com/301). Problem 302 with just two summands is different. We use neither repetition nor an upper bound on the original number of summands.

Van Doorn, [Wang](https://doi.org/10.5281/zenodo.20404609), [Della Pietra](https://github.com/donalddellapietra/erdos-301-proof/tree/789c6f045dbc81da3811031247d186a7128dafce), [Orakwue](https://doi.org/10.5281/zenodo.24413618) and [Nguyen Trong Nhan](https://www.erdosproblemaday.com/submission/a2mxfv) have prior estimates. The [21 November computation extending the divisor-block method](https://erdosproblemaday.com/day/301-divisor-block-bound-checked-and-pushed-further) reports $743221/943488$, about $0.787738$. [Shlok Bendkule’s 11 December submission](https://www.erdosproblemaday.com/submission/bt5932) reports $`192041/244608`$ and the accompanying check reports $`5179831/6604416`$ after combining the divisor profiles. The estimate here is $`179/240`$, about $`0.745833`$. The [earlier limit theorem](../proof.md) identifies the upper limit with an infimum. The proof here gives an explicit estimate directly, without computing the infimum or assuming ordinary convergence.

The four-term reciprocal equation gives Cayley's cubic surface with one sign reversed. The six pair variables and four additional factors are related to the classical parametrization. See [Heath-Brown](https://arxiv.org/abs/math/0210333) and [Zhao](https://arxiv.org/abs/2611.14226) on counting rational points. A total point count by height does not control concentration on a small set of individual denominators. Here the distribution on the pair factors is chosen to make each projected prime law approach that of ordinary integers. We count intersections of two assignments with the same projected data, including the shared moduli. No asymptotic for rational points on the surface is assumed.

## Bounded search on 12 December 2026

I used the [earlier source record](../prior-art.md), [tree audit](../tree-audit.md) and [same-day common-position screen](https://github.com/1337isnot1337/solved-conjectures/blob/83285432c65ed24e351b87a437da9a0d9ed38010/research/erdos-301-density/crossing/README.md). The refresh included the original question, [forum](https://www.erdosproblems.com/forum/thread/301), [claims](https://www.erdosproblems.com/forum/thread/301/proof-claims), [community index](https://erdosproblems.ai/wiki/problems/unit_fractions/E0301), [OEIS A390394](https://oeis.org/A390394), both permanent branches, open and closed issues and PRs, arXiv, DataCite, Semantic Scholar, aiXiv, Palomar, Hexagon, the Omega tracker, OpenAI and MathDiscoveries lists, Formal Conjectures and earlier repository and formal-library inventories. I also searched for three-summand bounds, reciprocal-free sets, disjoint identities, Cayley cubic methods, the sequence and problem numbers, the numerical bounds and equivalents. I found no earlier proof of the interval inequality or either new coefficient. Some venue checks used saved indexes. Some OpenAlex queries were rate limited, and the guessed Ulam and direct Formal Conjectures paths returned 404. This is a bounded priority check.

## Checks and scope

The author review covered the following points.

* The real interval error is taken with the prime range fixed before letting that range increase. The $L^2$ bound is uniform in $H$ for fixed $P,\delta$. Neither a common bound as $\delta$ shrinks nor simultaneous independence of the four denominators is needed.
* The count of the pair primes makes the diagonal cost $`H^{2-(19/10)\log3+o(1)}=o(1)`$. A zero determinant forces identical assignments on an intersection by the size separation. Common primes in different labels give two independent conditions. For a common label, the gain in local density is accounted for by a separate ratio congruence.
* The large prime in each of the three missing factors supplies two logarithmic restrictions after one free choice of scale. With the shared and exceptional moduli restricted, the remaining congruences cost the reciprocal of Euler's totient. The proof includes the necessary sieve estimates.

Run `python3 results/erdos-301-density/ordinary/check_marginals.py` from the project root with assertions enabled. It constructs a rough integer example, checks all four root descriptions and all six prime marks, counts small local lifts and simultaneous binomial conditions, and checks the geometric summation and diagonal margin. The asymptotic argument is written.

Developed by OpenAI Codex for Cinna Davis's project. Author checks only under the [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent review, external refereeing or Lean verification claimed.
