# Erdős–Freud sumsets and quasi-Sidon sets

The [sharp asymptotic results](sharp/README.md) concern finite sets. We count distinct integer sums of two elements, allowing repeated summands.

* For [Erdős 819](https://www.erdosproblems.com/819) we obtain $`(1/2+o(1))N`$ sums at most $`N`$ from exactly $`\lfloor\sqrt N\rfloor`$ elements of $`[1,N]`$. This attains the counting upper bound to leading order.
* For [Erdős 840](https://www.erdosproblems.com/840) we obtain the sharp coefficient $`\sqrt{2/C}`$ of $`\sqrt N`$ for sets losing only a negligible fraction of the unordered sums. Here $`C`$ is the infimum of the peak of the convolution square of a probability density on $`[0,1]`$. Its exact numerical value remains open.
* For [Pikhurko's Problem 11](https://pikhurko.github.io/E/Pikhurko06dm.pdf#page=9) we give [the limit of the maximum sumset size divided by the interval length](sharp/curve.md) for every fixed positive ratio of set size to square root of interval length.

**Lean status.** No Lean verification. The proof has a [self-audit and finite checks](sharp/REVIEW.md). Independent review remains outstanding.

## Proof guide

[Sharp statements and upper bounds](sharp/README.md) · [Sparse difference sets](sharp/sparse.md) · [Random placement](sharp/packing.md) · [Lifting to the integers](sharp/lifting.md) · [The full curve](sharp/curve.md) · [Exact finite checks](sharp/verify.py)

The construction starts with several sets that add almost injectively in pairs but have few differences. This makes it possible to separate the many representations of each sum by replacing each point with a block of integers. Two modular measurements identify a representation even when the finer digits produce a carry.

## Earlier steps

The [partial-period construction](repeated-period.md) first raised the lower coefficient in 819 to $`234915353489/490776000000=0.478661\ldots`$. The [few-differences example](few-differences.md) disproves the proposed density-scale triple-difference implication in [desk note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520). It supplies the private digit blocks used in the sharp result.

[Earlier sources and checks](REVIEW.md) · [Period tests](check.py) · [Digit tests](check_digits.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1366)

The separate [infinite-sequence construction](infinite/README.md) concerns Cilleruelo’s question about one sequence and all of its prefixes.
