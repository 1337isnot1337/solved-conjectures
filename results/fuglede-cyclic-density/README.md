# Fuglede’s conjecture in cyclic groups above density one thirtieth

**Partial result.** In a cyclic group of order $`N`$, fix $`m`$ frequencies that form an orthogonal basis on at least one set. If $`30m>N`$, there is one set of shifts that tiles the group with every such set. In particular $`m`$ divides $`N`$.

The same conclusion holds at every index $`N/m=3\cdot 2^a`$ or $`4\cdot 3^a`$ for integers $`a\ge0`$. No restriction on the number of prime divisors of the order or the size is needed.

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/proof.md) · [Sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/sources.md) · [Written checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/checks.md)

[Liang](https://doi.org/10.5281/zenodo.24092725) proved the common complement theorem for $`6m>N`$. We use [Uyar's reduction at odd primes](https://doi.org/10.5281/zenodo.25109611) and handle the remaining ratios by studying how the frequencies split among binary and ternary digits. The ternary step rules out the fractional index $`360/13`$. It uses four labels whose six pairwise differences realize the orders from a given triangle twice each.

The proof stops at index $`30`$. It leaves the [real-line problem](https://github.com/1337isnot1337/solved-conjectures/issues/3037) open.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem above, including the reduction at odd primes. No published theorem is assumed.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4014](https://github.com/1337isnot1337/solved-conjectures/pull/4014)).

OpenAI Codex and Cinna Davis · 27 December 2026
