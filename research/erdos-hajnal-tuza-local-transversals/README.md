# Erdős–Hajnal–Tuza’s local transversal problem

[Erdős #616](https://www.erdosproblems.com/616) ·
[Research issue #1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019) ·
[Original paper](https://doi.org/10.1016/0097-3165%2891%2990074-Q)

**Unrestricted status: open.** The target is the optimal all-r
transversal bound under the span window 3r−3. We do not count
individual values already pinned by the 1991 bounds or treat a
conditional construction obstruction as an answer.

| Note | What it rules out |
|---|---|
| [A core of size 3t](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/CORE-3T.md) and [review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/CORE-3T-AUDIT.md) | For sufficiently large t, if every edge hits a fixed 3t-set at least 2t times and the transversal number exceeds t, then 3r ≥ 16t. |
| [Choosing two pairs before the blocks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE.md) and [review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE-AUDIT.md) | For all ranks, the transversal number is at most the ceiling of 1500r/7501. The exact bound remains open. |
| [Linear propagation](LINEAR-ERRORS.md), [split symmetry](SPLIT-SYMMETRY.md) and [author checks](LINEAR-AUDIT.md) | Compares every edge and every pair of rows with linear error. The unrestricted ceiling bound has denominator 5 + 10⁻⁸. The construction threshold remains open. |
| [Explicit upper bound](EXPLICIT-GAP.md), [finite three-row lemma](FINITE-ROWS.md) and [author checks](EXPLICIT-AUDIT.md) | Makes the strict improvement effective for all ranks. The upper bound is the ceiling of (r+2) divided by (5+10⁻²⁸). |
| [Four subfamilies](FOUR-SUBFAMILIES.md) | Four subfamilies of large transversal number in which every choice of one edge from each has a common point. The bound also controls pair intersections after prescribed deletions. |
| [Repeated traces](MULTIPLICITY.md) and [the asymptotic bound](COVER.md) | A sequence approaching the unrestricted upper coefficient 1/5. The written candidate proves a strict asymptotic gap, without an explicit constant. |
| [Disjoint omissions](DISJOINT-OMISSIONS.md) | Any improvement on the classical threshold with a sufficiently dense core, even allowing arbitrary shared padding. [Sources and checks for the two bounds](GAP-AUDIT.md) |
| [Near-threshold petals](NEAR-THRESHOLD-PETALS.md) | A minimum pair without the required large, almost-disjoint exterior witnesses. |
| [Two-wing balance](TWO-WING-BALANCE.md) | Concentrating essentially all overlap of two disjoint-cut witnesses in only one wing, when r−5t is sublinear. |
| [Linear trace cliques](LINEAR-TRACE-CLIQUES.md) | Many minimum-neighbour traces with pair overlap s and no triple overlap when the petal inequality is saturated. |
| [Shared-petal abundance](SHARED-PETAL-ABUNDANCE.md) | A small shared support: at the first moving jump, one nearby minimum pair has linearly many disjoint exterior petals with shared points. |
| [Witness expansion](WITNESS-EXPANSION-DICHOTOMY.md) | A subquadratic minimum-pair component whose witness wings stay dispersed: a growing cluster must share almost all of both wings. |
| [Witness expansion with slack](WITNESS-EXPANSION-WITH-SLACK.md) | Extends the sparse-neighborhood versus wing-clustering dichotomy to all offsets 1 ≤ z ≤ t/4. |
| [Shared support versus order](SHARED-SUPPORT-VERSUS-ORDER.md) | Under wing separation, a subcubic example must share at least about 3t vertices outside any such minimum pair. |
| [Superlinear opposite-pivot expansion](SUPERLINEAR-OPPOSITE-PIVOT-EXPANSION.md) | For fixed offset, fewer than order t^(3/2) near-minimum neighbors on both sides, with no wing-separation assumption. |
| [Two-sided witness reuse](TWO-SIDED-REUSE.md) | Opposite-side high reuse without a common residual vertex; projective-plane incidence data show why counting absences alone is weaker. |
| [Quadratic shared-support dichotomy](QUADRATIC-SHARED-SUPPORT-DICHOTOMY.md) | A fixed-offset example of order o(t^(5/2)) with subquadratic shared support outside some minimum pair. |
| [Exponential neighbor tradeoff](EXPONENTIAL-NEIGHBOR-TRADEOFF.md) | A small common neighborhood at a controlled additive gap above the exact minimum intersection. |
| [Trace triangles with slack](TRACE-TRIANGLES-WITH-SLACK.md) | Three low-overlap traces with empty triple intersection, without assuming minimum neighbors. |
| [Minimum-triangle core bound](MINIMUM-TRIANGLE-CORE-BOUND.md) | Three pairwise near-minimum edges with a near-total common core; also gives a linear exterior-overlap lower bound for repeated minimum traces. |
| [Distinct-trace exterior bound](DISTINCT-TRACE-EXTERIOR-OVERLAP.md) | Exterior overlap above t at saturation, for pairs whose trace difference admits a separating cut. |
| [Binary-product links](BINARY-PRODUCT-MINIMUM-LINKS.md) and [Exterior-core packing](NEAR-COMMON-EXTERIOR-CORE.md) | Sparse binary-coordinate links, and polynomial-order realizations of their exponential trace family with an almost-common exterior t-set. |
| [Small-order minimum degree](SMALL-ORDER-MINIMUM-DEGREE.md) and [Saturated incidence degree](SATURATED-ORDER-INCIDENCE-DEGREE.md) | Low-degree vertices at or near the order bound; larger saturated cuts also have stable, representative-independent exterior pools. |
| [Sharper slack petal order](SHARPER-SLACK-PETAL-ORDER.md) and [Positive-slack equality](POSITIVE-SLACK-ORDER-EQUALITY.md) | Improves the nonzero-slack order bound and describes the exact abstract equality pattern for singleton cuts. |
| [Affine sharpness criterion](AFFINE-ORDER-SHARPNESS-CRITERION.md) | Classifies exactly when the abstract single-pair order bound can be asymptotically attained: iff the slack is divisible by s². This is not a construction for the original problem. |
| [Robust full-star locking](ROBUST-FULL-STAR-LOCKING.md) | At slack below the cut size, a near-full star cannot account for leading-order off-center sharing. |
| [High-degree minimum cores](HIGH-DEGREE-MINIMUM-CORES.md) and [Simultaneous high-degree core](SIMULTANEOUS-HIGH-DEGREE-CORE.md) | Nearly every point of every minimum intersection has high degree; witnesses for small cuts can avoid all low-degree intersections with many prescribed edges. |
| [Minimum-rank rigidity](MINIMUM-RANK-RIGIDITY.md) | Replacing the standard core by a different 3-wise intersecting core of rank at most 2t+1. Below the classical threshold even the whole light-edge subfamily must be t-transversal. |
| [Larger cores and four-fold padding](LARGER-CORE-PADDING.md) | Extending minimum-rank rigidity by even one; below the classical threshold, selected triples must share many padding vertices. |
| [Near-minimum dense-core barrier](NEAR-MINIMUM-DENSE-CORE.md) | For a wider fixed-core class, beating the classical construction near its start even with unrestricted shared padding and no core three-wise assumption. |
| [Shared-padding dense-core barrier](../erdos-hajnal-tuza-local-transversal/DENSE-CORE-SHARED-PADDING-BARRIER.md) | Beating the classical threshold near its start by arbitrary shared padding around a fixed dense core. |

The earlier asymptotic proof forces a common core in the hypothetical limit
at the old upper coefficient, where the local condition then fails.
The precise asymptotic coefficient and the optimal finite function
remain open. The argument has no independent review or Lean check.
