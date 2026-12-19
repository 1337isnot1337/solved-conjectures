# EFX sources and self-audit

## Scope on 14 December 2026

[ProofAtlas 390, correction 5](https://www.proofatlas.ai/open-problems/#problem-existence-of-efx-allocations-for-additive-indivisible-goods) asks about every nonnegative additive profile. See [Amanatidis et al., Open Problem 2](https://arxiv.org/html/2208.08782v2#Thmopen2) and [Caragiannis et al.](https://doi.org/10.1145/3355902). The proof in this package uses the convention testing **every** good, including a good the observer values at zero. The number of agents is positive and unused goods must ultimately all be allocated.

[Davidiuk et al., Open Question 1](https://arxiv.org/pdf/2601.03438#page=26) asks separately about rank two and three types of goods, including a Pareto optimality question for positive utilities. With two types their goods are identical within each type. In the two-ray corollary goods can have different sizes even on the same ray. Our conclusion preserves utilities starting at an arbitrary partial EFX allocation. Pareto optimality among all allocations is a different requirement.

[Wu and Peng, 9 December 2026](https://doi.org/10.5281/zenodo.24991541) prove completion for three collinear valuation types and an improvement with at most three source types. Their Lemmas 1, 3, 6 and 7 supply the path shifts, source shortcut, discard comparison and extreme exchange. Their Section 10 asks about more source types. Here the new step is to compare the two **roots** of the discard comparisons. Reversed or coincident roots suffice for an exchange regardless of the number of intervening sources. This yields a sufficient condition on the goods alone, and an ordered version using a least-good witness. It leaves the unrestricted question in Section 10 open.

[Chaudhury, Garg and Mehlhorn](https://arxiv.org/abs/2002.05119) show why preserving utilities cannot be demanded in the unrestricted problem, even though three-agent existence holds. [Prakash HV et al.](https://arxiv.org/abs/2410.13580) give existence for three agent types. Neither type bound is assumed here. [The monotone counterexample](https://arxiv.org/abs/2604.18216), [the additive chores counterexample](https://arxiv.org/abs/2606.08872), [the four-agent size result](https://arxiv.org/abs/2608.08590) and [the approximation guarantee](https://arxiv.org/abs/2611.41829) have different hypotheses or conclusions.

## Bounded search

I checked main and research catalogues, research paths, open and closed GitHub issue and PR search, and current claims for EFX, envy-freeness and indivisible goods. [Issue 2451](https://github.com/1337isnot1337/solved-conjectures/issues/2451) is the claim and tracks the unsolved general target. No ranked result is proposed.

Search terms included EFX, additive goods, complete allocations, rank two, collinear valuations, single crossing, proportional goods, two rays, Pareto completion and the source identifiers. DataCite returned 165 records for EFX and additive, including the Zenodo deposit above. I screened OpenAlex EFX-filtered citations of the survey and Nash-welfare paper, recent arXiv and aiXiv records, Hexagon, Palomar and the Valency prefix. I also checked for matches in the OpenAI index, Conjectures.io, MathDiscoveries, the Omega tracker and its research index, Formal Conjectures, Open Math Agents, Prize submissions and personal proof repositories. The other repository and forum searches included Principia, Formalpedia, Mathlib, Lee Marshall, the graph-theory-AI collections, count-ex-machina, the open-problems catalogue, author pages, Wikipedia, Erdős sites and social search.

This is a metadata and keyword screen with targeted reading of matches. Some archive searches had only indexed pages or paths, and some endpoints were blocked or truncated. Citation screening used OpenAlex and is limited to the EFX query. I found no earlier proof of these completion criteria. This is not a priority guarantee.

## Checks

This is a written proof with author checks only. There was no independent mathematical review, refereeing or Lean verification.

* The secondary objective of maximizing the number assigned covers a good of value zero at its recipient and forces both discards to be nonempty. Freezing zero rows needs the EFX comparisons against their old bundles to be retained.
* The paths constructed from the two extremes lie in disjoint closed parameter intervals. They use separate subsets of a partition of the freed goods. No copy of the unused good is needed for that exchange.
* For coincident roots the champion inequalities remain strict. For example, take four parameters equally spaced from zero to one. Give each of the first two agents two copies of $(8,12)$ and one $(16,4)$, with reflected bundles for the last two. Leave $(10,10)$ unused. Both discards cross at one half. Exchanging the two extreme cores strictly improves the endpoint agents and all four resulting bundles pass the deletion tests.
* In the ordered proof the optional valuation serves only to compare sets. The shortcut and shifts use real agents only. The full-rank example perturbs strict orders, so no equality affecting EFX can reverse.

Run [check.py](check.py) with Python 3 from this directory. It checks the coincident-root exchange and enumerates all partial and complete allocations in three small instances. The numbers of distinct partial utility vectors covered were 209 for the two rays with zeros, 837 for the lower boundary and 185 for the full-rank perturbation. The last case also checks the determinant, all subset comparisons and each least good. These finite examples are regression checks only.
