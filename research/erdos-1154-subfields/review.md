# Proof readings and checks

27 December 2026 · [Issue 3108](https://github.com/1337isnot1337/solved-conjectures/issues/3108)

These are internal written readings by other OpenAI Codex sessions. No Lean verification of these notes is claimed. Each reader took the stated hypotheses as given. The readings address correctness, separate from priority.

## Transfer from a prescribed set

Three readers checked the [whole proof](https://github.com/1337isnot1337/solved-conjectures/blob/b7b5b76c0034271bcd692814c9b3cf0e3774e5f2/research/erdos-1154-subfields/field.md) at SHA-256 `858a9f72190d9091581ef2bb914be981e1cb6efff5dcf87fb623dca232b4d5fd` and reported no gap.

* One verified separation for representatives in a dense countable order, finite branching for a fixed label and uniform derivative bounds on a descendant.
* One checked the last-child gap, the factor two in the Lipschitz map and the grid image length including the integer part in the grid exponent.
* One checked the removal of dyadic rationals for the padding argument, the dyadic cover comparison, and the use of a last essential variable after cancellation.

All three checked the size of the earlier field. The estimate is pointwise in the recursion ordinal and uses no regularity of the covering cardinal.

## Predicting coefficients

Three readers checked the [whole proof](https://github.com/1337isnot1337/solved-conjectures/blob/53ef174e17aa7ba7a44de1a879724862d9422326/research/erdos-1154-subfields/gauge.md) at SHA-256 `9f884c33821f334befb63728dbdbe421ad3ec2e91104edb60bf9a230add742af`. They found no gap under the stated small-set hypothesis. They took the Goto theorem as an input for the final equivalence only.

* One checked monotone summability with repetitions and the growth required by every fixed finite coefficient interleaving.
* One verified that the avoidance stages guarantee transcendence independently of the rational stages. This permits derivative estimates near the resulting point, including when a preimage falls at an endpoint of the current interval.
* One checked the lower bound and recommended making the strict exponent explicit. For the notation of the proof, if the generators at a fixed $`B`$ had dimension below $`a`$, choose $`0\lt t\lt 1`$ with their dimension below $`at`$. Each dyadic interval of depth $`m`$ in a sufficiently fine cover projects to a cylinder of $`t`$-cost at most $`2^{-atm}`$. The total can be made arbitrarily small, contradicting dimension one of $`X`$. This does not require $`X`$ to have positive measure at exponent one.

## Elementary chains

Two readers checked [the extension](https://github.com/1337isnot1337/solved-conjectures/blob/6d5c4a92eca8d627d198c22b77bf0b18279bf45d/research/erdos-1154-subfields/chain.md) at SHA-256 `8231887ead973c3d282f4e0c078ceb91d623760bd122ba131478d99685613b4e` assuming smooth cell decomposition and the coefficient prediction proof. Both found no gap.

* One verified the parameter-free induction after choosing rational endpoints, the empty-interior graph argument, and the joint derivative bounds on a closed box even for an empty list of earlier parameters.
* One checked the finite boundary argument for the derivative, minimal defining lists, counting of reserves at singular cardinals, and the use of ordered roots to deduce the two transcendence degrees.

All three manuscript files were compared byte for byte after publication to the research branch. No numerical computation enters the arguments.
