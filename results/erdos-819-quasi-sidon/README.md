# Erdős–Freud sumsets and quasi-Sidon sets

**Related work.** For [819](https://www.erdosproblems.com/819), [Yu Leon Liu](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos819.pdf) obtained a lower coefficient of about $`0.46895`$. On 2 December [Yi Yu](https://doi.org/10.5281/zenodo.24738285) reported the upper bound $`k^2/2+O(\sqrt{k})`$ for $`k=\lfloor\sqrt N\rfloor`$. The construction here attains the leading coefficient $`1/2`$ from below. The size of the lower-order error remains a separate question. For [840](https://www.erdosproblems.com/840), [Jamar Johnson](https://doi.org/10.5281/zenodo.24760300) already had the upper inequality. The contribution here is the matching lower construction. The two numbers describe related results in one catalogue entry.

The [sharp asymptotic results](sharp/README.md) concern finite sets. We count distinct integer sums of two elements, allowing repeated summands.

**Lean verification.** [Erdős 819](../../lean/Conjectures/Erdos819Final.lean) and [Erdős 840 and Pikhurko’s Problem 11](../../lean/Conjectures/SumCurveMain.lean) are all checked. For 819 we adapted [Discovery Lab’s proof](../../docs/verification/shared-lean-20261218.md#erdos819final). For the other two statements see the [scope, credit and checks](../../docs/verification/shared-lean-20261218.md#sumcurvemain).

**External Lean proof.** [Discovery Lab’s Lean proof](https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/Check.lean#L3-L16) verifies the leading constant for Erdős 819. [Their chronology](https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/README.md) credits Davis’s [11 December announcement](https://github.com/1337isnot1337/solved-conjectures/issues/1366#issuecomment-7639013117), preceding their release. The other two results have separate scope. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

**Additional formalizations.** Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer prove the [leading term for 819](https://github.com/Ghuffy1/erdos-819/blob/6f96d3046bfd1a40bde9b8958a702502212a2aa1/TruncatedSums.lean#L78-L84) with the same cardinality and diagonal convention. Their [theorems for 840](https://github.com/Ghuffy1/Erdos840/blob/351b9cd5c3274aa1e5760791052657e1440b029c/Erdos840.lean#L7505-L7518) give a maximum and attainment using a finite convolution extremum. They [credit Davis’s earlier argument](https://github.com/Ghuffy1/Erdos840/blob/351b9cd5c3274aa1e5760791052657e1440b029c/README.md#prior-work). The full curve in Pikhurko’s problem has a separate proof.

**Chronology for 840.** On 1 December [Sean Sullivan sketched the upper bound via autoconvolution](https://github.com/Sully2490/erdos-840/blob/95f86dba893e5fc5793ed6d753c4891241af7d05/REPORT.md#L74) and explicitly marked that step unchecked. [Johnson’s Corollary 2](https://zenodo.org/records/24760300/files/quasi-sidon-density.pdf#page=2) gives a finite inequality on 2 December. In Johnson’s normalization the upper coefficient is $`2/\sqrt{C_1}`$, where $`C_1=2C`$ because the support interval has half the length. Applying [Tejasvi Singh Tomar’s Theorem 1.1](https://hexagonmath.org/pdf/2611.00395v1#page=2) gives $`2/\sqrt{1.337}<1.729675`$. [Reid Ryo Kawane’s 9 December version](https://zenodo.org/records/24995096/files/Erdos%20840%20Rational%20Quasi-Sidon%20Bounds%20v3.pdf#page=1) supplies separate rational upper certificates. The sharp asymptotic also requires a matching lower construction.

The [Lean proof by Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/Erdos840/commit/8814a1ad1731b0eff3a4da746f4aab1c533fe97b) dates to 12 December, before the [18 December shared formalization](../../docs/verification/shared-lean-20261218.md#sumcurvemain).

[Open Math Agents on 819](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos819.erdos_819.lean#L4-L32) ports this project’s [Lean 4.35 adaptation](https://github.com/1337isnot1337/solved-conjectures/blob/22e8e8ad5f4983c021c93b12064fa26b7173b377/lean/Conjectures/Erdos819Final.lean) of Discovery Lab’s proof to Lean 4.33.1. For 840 the [Erdős–Freud lower bound](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos840.erdos_840.variants.erdos_freud_lower.lean#L3550) and [Pikhurko bound](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos840.erdos_840.variants.pikhurko.lean#L187) are separate statements. They do not assert the sharp formula below or the full curve in Pikhurko’s Problem 11.

* For [Erdős 819](https://www.erdosproblems.com/819) we obtain $`(1/2+o(1))N`$ sums at most $`N`$ from exactly $`\lfloor\sqrt N\rfloor`$ elements of $`[1,N]`$. This attains the counting upper bound to leading order.
* For [Erdős 840](https://www.erdosproblems.com/840) we obtain the sharp coefficient $`\sqrt{2/C}`$ of $`\sqrt N`$ for sets losing only a negligible fraction of the unordered sums. Here $`C`$ is the infimum of the peak of the convolution square of a probability density on $`[0,1]`$. Its exact numerical value remains open.
* For [Pikhurko's Problem 11](https://pikhurko.github.io/E/Pikhurko06dm.pdf#page=9) we give [the limit of the maximum sumset size divided by the interval length](sharp/curve.md) for every fixed positive ratio of set size to square root of interval length.

**Verification of the full entry.** The proof has a [self-audit and finite checks](sharp/REVIEW.md). Independent review remains outstanding.

## Proof guide

[Sharp statements and upper bounds](sharp/README.md) · [Sparse difference sets](sharp/sparse.md) · [Random placement](sharp/packing.md) · [Lifting to the integers](sharp/lifting.md) · [The full curve](sharp/curve.md) · [Exact finite checks](sharp/verify.py)

The construction starts with several sets that add almost injectively in pairs but have few differences. This makes it possible to separate the many representations of each sum by replacing each point with a block of integers. Two modular measurements identify a representation even when the finer digits produce a carry.

## Earlier steps

The [partial-period construction](repeated-period.md) first raised the lower coefficient in 819 to $`234915353489/490776000000=0.478661\ldots`$. The [few-differences example](few-differences.md) disproves the proposed density-scale triple-difference implication in [desk note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520). It supplies the private digit blocks used in the sharp result.

[Earlier sources and checks](REVIEW.md) · [Period tests](check.py) · [Digit tests](check_digits.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1366)
