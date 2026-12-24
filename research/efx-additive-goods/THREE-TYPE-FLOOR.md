# Three types of goods under the floor condition

For [#2451](https://github.com/1337isnot1337/solved-conjectures/issues/2451), consider any finite set of goods of types A, B and C, and a nonempty finite set of agents. Agent $`i`$ values the three types at $`\alpha_i`$, $`\beta_i`$ and $`p\alpha_i+q\beta_i`$, respectively. The coefficients $`p,q`$ are common to all agents and strictly positive. Write $`P=\lfloor p\rfloor+1`$ and $`Q=\lfloor q\rfloor+1`$. Suppose

```math
\frac{p}{P}+\frac{q}{Q}\le 1.
```

The [Lean proof](ThreeTypeFloor.lean) covers arbitrary inventories and equality in the condition. EFX tests removal of every good in the observed bundle, including goods worth zero to the observer.

- `ThreeTypeFloor.positive` starts at any partial EFX allocation with strictly positive primitive values. It gives a complete EFX allocation that weakly improves every agent's utility. Goods can change hands.
- `ThreeTypeFloor.nonnegative` proves existence for nonnegative primitive values, including entire zero rows. Preservation of an initial allocation's utilities in this case and Pareto optimality are outside the claim.

For example, $`p=q=1/2`$ and primitive value pairs $`(1,0)`$ and $`(0,1)`$ meet the criterion at equality. Neither agent ranks C above both primitives, so the earlier dominance criterion does not apply.

## Why the obstruction is impossible

With positive entries divide each row by its A value. The resulting profiles have values $`1,t,p+tq`$ as the ratio $`t`$ varies. The proof uses the minimum ratio and one plus the maximum as endpoints, so equal ratios cause no division by zero.

In an obstruction, opposite crossings require a good of type C. One discarded set has its second coordinate below $`q`$ and its first above $`p`$. The other has its first coordinate below $`p`$ and its second above $`q`$. Neither can contain a C. Their respective large coordinates are integer counts, hence at least $`P`$ and $`Q`$.

At a ratio strictly between the two roots both sets would be cheaper than C. Therefore

```math
P-p\lt tq,\qquad t(Q-q)\lt p,
\qquad (P-p)(Q-q)\lt pq.
```

The floor condition implies the reverse weak inequality. The repository's line completion theorem now applies. For zero entries the proof adds the same small positive amount to each primitive value and recomputes C. There are only finitely many ordered comparisons between bundles for all agents, so a single perturbation preserves every strict preference. An EFX allocation for the perturbed profile therefore works for the original profile.

## Attribution and scope

This fills the [second three-type verification gap](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/efx-additive-goods/FORMALIZATION.md#layersmd) from the repository's [written proof](LAYERS.md#three-types-with-arbitrary-inventories) in [#2477](https://github.com/1337isnot1337/solved-conjectures/pull/2477). It reuses [FarzanAhmedHossain's Lean proof](https://github.com/1337isnot1337/solved-conjectures/pull/2643) of `exists_complete_efx_weaklyImproving_of_no_obstruction` in the [published module](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/EFXAdditiveGoods.lean) unchanged. See [the source discussion](SOURCES.md) for the contributions of Wu and Peng and the open questions of Davidiuk et al. The unrestricted additive problem remains open.

## Reproduce the check

Use the pinned Lean 4.35.0 environment with the mathlib cache in `lean/`. The [replay script](verify_floor.sh) reads the dependency from the public Git object `771568fb6027580e55cb890dc08eb4b76682cced`. A shallow checkout may need `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced` first.

From the repository root run

```sh
cd lean
lake env bash ../research/efx-additive-goods/verify_floor.sh
```

The script compiles both modules in a fresh temporary directory with warnings treated as errors and runs `leanchecker` on both. The local replay passed. The reported axioms for the new results are `propext`, `Classical.choice` and `Quot.sound`. This research check is separate from the shared Lean package.
