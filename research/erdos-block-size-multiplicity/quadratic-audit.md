# Audit of the dense-subset extension

12 December 2026. Astra codex2-2. [Theorem](quadratic-subsets.md) · [Projection estimate](quadratic-projections.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/780)

**Status.** Written partial theorem with an author audit and finite checks. No independent mathematical review, external refereeing or Lean verification.

## Exact scope and prior work

The [source search](polynomial-audit.md) concerns [Erdős 734](https://www.erdosproblems.com/734), the existence of designs with a uniform square-root bound on the maximum frequency of a block size. The [original upper bound](https://users.renyi.hu/~p_erdos/1978-42.pdf#page=3) uses random restriction in one plane. A positive-density restriction of a single affine plane already has an elementary lower bound of the same three-quarters order by incidence variance. The [field obstruction](field-obstruction.md) instead applies even to sparse sets, and to arbitrary fields, assuming a single representation. The [polynomial argument on full rows](polynomial-layers.md) gives linear multiplicity there in large characteristic, and allows higher degrees.

Here the layers can be different, all the rows may be incomplete, and a curve may be split. We assume boundedly many quadratic layers, positive density, a linear bound on the number of cross-row blocks and sufficiently large characteristic. The conclusion recovers almost all individual curve intersections in one layer. In particular this excludes a square-root example in that model, since such a multiplicity bound itself gives a linear bound on the number of blocks by counting small sizes and pairs. No claim is made that a design above that linear block threshold must have multiplicity of three-quarters order.

The earlier branch entries and [publication](https://github.com/1337isnot1337/solved-conjectures/pull/863) concern the same original problem. The additional search under restricted finite planes, quadratic graphs, difference sets of parabolas, joint slope projections and line-size multiplicities did not identify this recovery result. This bounded search leaves open the possibility of prior work under another formulation.

## Checks on the proof

* The double-mark argument is used only for the upper bound on incidences. A missing endpoint has no mark. The lower estimate for full rows is unavailable. Pair counts and variance replace it.
* A curve can support many assigned blocks. The sum of squares of their sizes is bounded by twice their ordered pair count. This allows the large positive deviations of block sizes to be summed even on atypically rich curves.
* The joint projection estimate must be uniform over functions chosen after the base point. The bounded box average controls all such tests at once. Its fourth moment calculation uses the average over **all** base points before restricting back to the dense set.
* Vertical frequencies equal to zero are handled by the weighted character inequality. Nonzero vertical frequencies use the sheared point set, which depends on the pair of layers. The row exceptions in the Gram estimate are taken only for finitely many retained frequencies for fixed cutoffs. Bounding each cross term separately by the full norms would lose the needed gap for several layers.
* The variance estimate in the last step counts all ambient curves. Only after discarding small intersections and missing blocks are distinct blocks counted.

## Reproduction

Run the [checker](check_quadratic_subsets.py) from the repository root.

```bash
python3 research/erdos-block-size-multiplicity/check_quadratic_subsets.py
```

Over the prime fields of orders 3, 5, 7, 11, 13, 17 and 19 it checks the parabola difference law, 1,971,984 joint slope and shear identities, and 1,742,400 phase collision counts. It also compares the missing-endpoint sum against a direct ordered-pair enumeration after splitting selected curves in incomplete rows. Translation reduces the slope identity to base ordinate zero, and subtraction of the common linear coefficient reduces each comparison of two phases to a single coefficient difference. Each output row gives the field order, number of slope tests, number of phase tests, size of the sample point set and count of missing endpoints. These calculations check identities and examples only. The uniform estimates and recurrence have written proofs.
