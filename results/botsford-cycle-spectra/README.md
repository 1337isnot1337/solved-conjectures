# Botsford’s conjectures on interval differences and cycle spectra

How many distinct sets of positive distances can be cut out of an interval of $`m`$ integers? Write $`d(m)`$ for this number, [OEIS A067247](https://oeis.org/A067247). We prove

```math
                  d(m)=\Theta(2^{m/2}).
```

In fact $`d(m)/2^{m/2}`$ converges exponentially to a positive constant on each parity class. The [previous upper bound of Dunås](https://www.diva-portal.org/smash/get/diva2:2077189/FULLTEXT01.pdf#page=8) had exponential base about $`1.7004`$.

Joining an extra vertex to selected positions of a path gives one cycle length for every positive distance between selected positions, shifted by two. This connects the count to [Erdős problem 84](https://www.erdosproblems.com/84). A graph's cycle spectrum is the set of lengths of its simple cycles. If $`f(n)`$ counts all spectra on $`n`$ vertices, Erdős and Faudree asked whether $`f(n)/2^{n/2}\to\infty`$. **That question remains open.** The proofs here resolve specific counting questions about the constructions used to attack it.

## Statements and proofs

* [Decorated boundaries](BOUNDARY.md) answers both parts of [Botsford's Question 10.3, November 2026](https://zenodo.org/records/24356011/files/erdos_bound_paper.pdf#page=21). For width $`L`$, let $`j(U,Z)`$ be the minimum total height needed to represent header $`U`$ and output $`Z`$. For every fixed $`\lambda>0`$ the sum of $`2^{-\lambda j(U,Z)}`$ over all pairs is $`O_\lambda(2^{3L/2})`$, uniformly in the height limit. This rules out the sufficient condition for divergence in Proposition 10.2. The normalized anchored counts also converge exponentially on each parity class.
* [Interval differences](DIFFERENCES.md) proves the order proposed in [Botsford, Section 16, September 2026](https://zenodo.org/records/22966207/files/bound_paper.pdf#page=23). A representation of almost every difference set uses either a slightly enlarged half-interval and one endpoint or one parity class and one exceptional position. The [limiting constants](ASYMPTOTICS.md) account for both types.
* [Arbitrary block gluings](BLOCKS.md) proves the bound $`O(2^{n/2})`$ for the first graph family in that section. Each block containing a cycle must become a path upon deletion of a single vertex. Equivalently, the counting argument bounds arbitrary unions of positive difference sets with a total interval budget.
* [Two hubs](TWO-HUBS.md) proves the bound for the second family, a path with two hubs on opposite parity classes connected by a path of length two. Requiring each hub to have at least two neighbors on the original path even gives a strict exponential saving.

## Evidence

These are written proofs with an author check and finite cross-checks. They have no independent mathematical review or external refereeing. The finite computations do not enter the proofs.

**Lean status:** partial. [`BotsfordCycleSpectra.lean`](../../lean/Conjectures/BotsfordCycleSpectra.lean) proves the lower half $`2^{m/2}=O(d(m))`$, the reduction to fixed endpoints, the matching estimate and the parity-case count. The upper half is derived from the stability estimate and the interval-case count, which enter as explicit hypotheses. See the [formalization scope](FORMALIZATION.md).

[Review and reproducible checks](REVIEW.md) · [Sources and credit](SOURCES.md) · [Counting script](verify_counts.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1405)
