# Verification and limitations

**12 December 2026.** The author audited the written proof under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The mathematical argument does not depend on a computer search.

The later [Lean formalization](FORMALIZATION.md) proves both packing bounds. For Theorem 1 the grouped argument reaches down to $`n\ge D^{1.45}`$ and the separated centers argument covers the smaller orders once the first maximum degree is large enough. This avoids the separate middle-range argument audited below. The [verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1791#issuecomment-7882897652) records strict Lean checks of both theorems. No journal refereeing is claimed.

## Source and interpretation

I checked the [primary text and alternatives](SOURCES.md) against the hypotheses. The authors ask for an improvement and discuss examples delimiting it. The [bounds](PROOF.md) give an unbounded improvement over product order when both degrees grow, with a uniform logarithmic barrier for the first and a quadratic barrier for the second. The additive term handles the star obstruction even if the smaller degree is fixed. Triple common neighborhoods are bounded in the first theorem. Pair codegrees are required for the second. Neither theorem assumes that the two graphs are regular.

## Self-audit of the argument

1. **Choice of cases.** For bounded first degree the elementary switching criterion follows by enlarging the constant. Otherwise the two inequalities $`D>n^{19/20}`$ and $`n\ge2D^5`$ leave precisely the range handled by the partial bijection. All estimates tend in the required direction uniformly as $`D`$ grows.
2. **Concentrated degrees.** The degree-sum bounds for centers count multiplicity, including centers that belong to other centers' neighborhoods. For Theorem 2, distance-three placement is only used for a bounded number of large stars, or to isolate one exceptional center. In the latter case every label adjacent to its image is filled before the completion step. Thus that center contributes no further column restrictions.
3. **Marginals.** In [the middle range](BIJECTION.md), applying the fractional matching argument to the list indicator divided by $`p`$ gives exactly uniform row and column marginals even though individual pair probabilities differ. Control of the average positive excess includes the diagonal. Neither factorization of the two marginals nor independence of neighboring lists is assumed.
4. **Drift.** A strike is incompatible with removal of the entry's own row or its own column. The coin deletion may coincide with removal, leaving the correction $`(r_{iz}-\theta)/u`$. Testing the last transition even for disappearing fixed indices avoids survival bias. For two rows the common-strike term uses their codegree in the row graph. No bound for exceptional pairs is inferred from this term.
5. **Concentration.** The pair exposure uses an upper bound for the second moment of the actual loss, including the full codegree when the sampled column is the test vertex. The local count has a one-sided requirement. A bound by a typical codegree for every jump would be unjustified. Splitting off coin exposures controls negative jumps where lower bounds are needed. The conditional exponential estimate applies to the stopped process at deterministic times, so no assumption of independence between steps is used.
6. **Last assignments.** The low residual degree product holds on both sides. During a rotation the three rows are pairwise nonadjacent. Their allowed labels are checked against the current assignment, which is stronger than checking only unchanged rows. The count of such pairs uses row overlaps, with the diagonal and exceptional terms retained.
7. **Large orders.** I compared the [modification](GROUPS.md) with both product estimates and the concentration and completion arguments in the cited proof. Common neighbors invalidate the earlier exact factorization. On ordinary edges the additional relative error fits the original error term. The other edges remain in acceptance, rejection and degree tests even though their weight products are handled by a separate bound. Directed cuts count each conflicting proposer at least once and do not require independence between different cuts.

## Reproducible checks

From this directory run the following with Python 3.12 or newer and assertions enabled. Only the standard library is used.

```sh
python3 check.py
```

Output on 12 December 2026 was

```text
30 pair choices, 60 single and 60 overlap checks
4096 graph pairs, 576 admissible conflict switches
Exponent margins passed
```

The [script](check.py) sums exact one-step probabilities for a nonuniform doubly stochastic example. It checks both ways of restricting a single-list count, and joint retention in an intersection. It also goes through every ordered pair of simple graphs on four vertices and every applicable three-row rotation at a conflict, relabeling the current assignment to the identity. The rational exponent comparisons check strict power gaps in the estimates. These calculations test particular identities and implications. They do not prove the asymptotic assertions or determine a useful numerical constant.

I also replayed the [dependency's exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/check.py). They found zero failed adjacent-cell factorizations out of 32 in the square example and 10 out of 24 in the triangle example. The latter illustrates why the product estimate in the large-order proof needs its correction.
