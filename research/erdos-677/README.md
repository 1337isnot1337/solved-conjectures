# Erdős #677

**Earlier coverage.** [Thomas Julsgaard, Theorem 1.1 and Section 10](https://ndownloader.figshare.com/files/72236554), [version 3 released 4 December 2026](https://doi.org/10.6084/m9.figshare.35163202.v3), treats **every** start at lengths five and six. For seven, the paper rules out earlier offsets $`0\le n\le 2^{134217728}`$ in its convention $`n+1,\ldots,n+k`$. Our first entry is $`a=n+1`$. Thus the finite checks at lengths five through seven lie inside the reported ranges. They remain useful for reproducing the search. The comparison gives no priority conclusion for lengths eight through twenty-four.

**Research draft for review.** The exact search covers every later disjoint interval for each of the stated 3.2 million pairs of earlier start and length.

No equal LCMs found in **3,200,000 cases**. For each length and earlier start below, the exact search covered every later disjoint interval of the same length.

| Interval length | Earlier start |
| --- | --- |
| 5–8 | 1–500,000 |
| 9–16 | 1–100,000 |
| 17–24 | 1–50,000 |

[Search proof and replay](SEARCH.md)

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/erdos-677) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE). The result covers the ranges in the table. The universal equal-length question remains open in the source cited in the report.

Please check the monotone comparison of product divided by LCM and the endpoint where the quotient stabilizes. The replay provides the precise finite ranges.
