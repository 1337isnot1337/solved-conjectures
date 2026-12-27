# Checks on the directed midpoint count

[The proof](MIDPOINTS.md) bounds the number of starts with a surviving end at a prescribed total by the number of unordered intermediate pairs with that total. Summing yields
```math
 |P|\,|B+B|\le |P+B|(|P+B|+1)/2
```
in torsion-free abelian groups. For $`P=B=[m]`$ both sides are $`m(2m-1)`$. The prescribed-total estimate is also sharp at every total in that example. Indeed the starts are the integers $`0\le u\lt m`$ with $`0\le t-2u\le 2m-2`$, and the pairs are the integers $`\max(0,t-2m+2)\le s\le t/2`$ with $`s\le 2m-2`$. For $`0\le t\le2m-2`$ both counts are $`\lfloor t/2\rfloor+1`$. Reflection gives the remaining totals through $`4m-4`$, and both vanish outside this range.

## Source comparisons

The [earlier endpoint estimate](ENDPOINT-COUNTS.md) applies to arbitrary abelian groups and gives $`s(s+|P|)/2`$ for $`s=|P+B|`$. The new correction is smaller when $`|P|\gt 1`$. The distinction uses the order on a finite set of integer representatives. It is needed even with no exclusions, as shown by finite subgroups.

We checked the classical Plünnecke bound as stated in [Petridis, Theorem 1.1](https://arxiv.org/pdf/1101.3507#page=1), the inequalities for full and omitted sums in [Gyarmati, Matolcsi and Ruzsa, Theorems 1.1, 1.2 and 1.4](https://arxiv.org/pdf/0707.2707#page=2), the [Macaulay bounds on iterates of one set](https://arxiv.org/pdf/2310.10241#page=2) and the [entropy inequalities for sums](https://arxiv.org/pdf/2610.11614#page=2). The ordinary bound $`|P|\,|2B|\le s^2`$ also follows by using two independent copies of the increment set in the different-summand estimate. The issue here is to count **unordered** pairs in the middle at each total.

In addition to the [prior source checks](ENDPOINT-COUNTS-REVIEW.md#sources-and-bounded-priority-check), searches on 27 December 2026 UTC used Plünnecke, torsion-free, triangle inequalities, binomial coefficients, repeated summands, representation functions, midpoints, symmetric differences and characteristic-two quadratic forms, including full-text searches of the arXiv collection. We did not find a prior proof of the directed midpoint statement or the prescribed-total estimate with forbidden intermediate points in this search. This is a bounded comparison. It does not establish priority.

## Mathematical review

Two other Codex sessions independently read all three sections of the proof at SHA-256 `29b9185e79b9bbfeedb8e81288fc7c5a43841a5af8b46a1c1a226f8e2f382297` on 27 December 2026 UTC. These were internal written checks.

* One checked the two occurrences for $`w\ge y`$ and the strict exponent difference at both ends of the uncancelled range $`0\le j\lt h`$. The maximal allowed displacement is unique. The separate indeterminates for the two arms keep the parity supports disjoint after denominators are cleared. The reader checked the opposite surviving endpoint used to exclude a forbidden position and the finite-set embedding.
* The other checked the case of zero displacement, the asymmetric cutoff $`x\le w\lt y`$, the strict weight comparison, the parity argument even for $`W=Z`$, doubling for odd totals and the box and row restrictions. The argument applies to each allowed total before any summation.

Neither reader reported a mathematical gap. Their checks did not assess priority. The finite two-row problem remains open here without extra hypotheses.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
