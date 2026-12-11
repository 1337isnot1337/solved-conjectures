# Erdős’s Sidon subset problem

**Partial theorem.** For every finite set of real numbers in which each four points determine at least five positive distances, some Sidon subset contains at least the following fraction of the points.

```math
\frac8{15}+\frac1{43200}
```

A Sidon set has distinct unordered pair sums, including sums of a point with itself. The theorem improves [Ouahchi’s lower bound](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) of 8/15. The [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) gives an upper bound of 5/9. The sharp constant in [Erdős Problem 757](https://www.erdosproblems.com/757) remains open.

The proof turns each three-term progression into an edge on three points. A Sidon subset is what remains after deleting a set that meets every edge. In a smallest counterexample, a region where every point belongs to three edges would have to obey incompatible local constraints. Counting points near those of lower degree then gives the gain.

- [Proof of the uniform lower bound](PROOF.md)
- [Sources and prior results](SOURCES.md)
- [Verification record](REVIEW.md) and [finite checker](check_local.py)
- [Research discussion and parallel approaches](https://github.com/1337isnot1337/solved-conjectures/issues/1345)

This is a written proof with a self-audit and finite checks. There has been no independent review and no Lean formalization of the improvement.
