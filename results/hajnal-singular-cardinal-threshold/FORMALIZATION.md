# Lean formalization: almost disjoint families at singular cardinals

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3127) with Claude Sonnet 5.6. The [Lean module](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/HajnalSingularCardinalThreshold.lean) uses the namespace `HajnalSingularCardinalThreshold`. See the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/PROOF.md).

Theorems 1 and 2 are proved in full. The independence statement of Theorem 3 is not formalized. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Model

Cardinals and ordinals are Mathlib's `Cardinal.{0}` and `Ordinal.{0}`, and `μ.IsSingular` means that $`\mu`$ is infinite with cofinality different from $`\mu`$. The ground set `Ground μ` is the well-ordered type of the initial ordinal of $`\mu^+`$. The order type `subsetOrderType S` is that of `S` in the inherited order. The threshold `ordinalThreshold μ` is the ordinal product $`\mu\cdot\mathop{\mathrm{cf}}(\mu)`$. `IsAlmostDisjointFamily μ F` says that every member of `F` has cardinality $`\mu`$ and that distinct members meet in fewer than $`\mu`$ points.

## Theorem 1

**Lean excerpt**

```lean
theorem sharp_ordinal_threshold :
    ∀ μ : Cardinal.{0}, μ.IsSingular →
      ((2 : Cardinal.{0}) ^ μ = Order.succ μ →
        ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧
          (∀ A ∈ F, subsetOrderType A = μ.ord) ∧
          ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y →
            Cardinal.mk {A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} = Order.succ μ) ∧
      (∀ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F →
        ∀ γ : Ordinal.{0}, γ < ordinalThreshold μ →
          ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
            ∀ B ∈ F, Cardinal.mk (B \ Y : Set (Ground μ)) = μ)
```

Part 1 is also stated alone as `exists_family` and part 2 as `exists_set_avoiding`. In part 1 one family serves all test sets `Y`. In part 2 the set `Y` may depend on `F` and `γ`, works for every member of `F` at once, and no arithmetic hypothesis is used. This statement matches the goal in [the mission file](../../integrations/prove2me/missions/hajnal-singular-cardinal-threshold/goal.lean), with the same definitions.

## The cardinal question

`Containment μ` is the property $`\Phi(\mu)`$: every type `S` of cardinality $`\mu^+`$ (in universe 0) carries an almost disjoint family of $`\mu`$-element sets with a member inside every subset of cardinality $`\mu^+`$.

- `containment_of_two_power`: if $`\mu`$ is singular and $`2^\mu=\mu^+`$, then $`\Phi(\mu)`$.
- `containment_aleph_omega0`: if $`2^{\aleph_\omega}=\aleph_{\omega+1}`$, then $`\Phi(\aleph_\omega)`$.

## Theorem 2

`countable_cofinality_family` assumes $`\aleph_0\lt\mu`$, $`\mathop{\mathrm{cf}}(\mu)=\aleph_0`$ and $`\mu^{\aleph_0}=2^\mu`$. It gives an almost disjoint family on `Ground μ` such that every set of cardinality $`\mu^+`$ contains at least $`2^\mu`$ members.

The two sufficient conditions for the arithmetic hypothesis are `power_aleph0_of_two_power` (from $`2^\mu=\mu^+`$) and `power_aleph0_of_isStrongLimit` (from $`2^\kappa\lt\mu`$ for all $`\kappa\lt\mu`$), both at cofinality $`\aleph_0`$.

## Further statements

`containment_of_power_aleph0` gives containment under the hypothesis of Theorem 2, and `ordinalThreshold_aleph_omega0` computes the threshold at $`\aleph_\omega`$. `exists_family_card`, `ordinal_multiplicity`, `cardinal_multiplicity`, `lt_card_of_containment` and `exists_set_not_almost_containing` record counting remarks around the two theorems.

## Differences from the written proof

- A test of order type $`\mu\cdot\mathop{\mathrm{cf}}(\mu)`$ is handled as a strictly increasing map from the lexicographic product, which gives the successive blocks directly.
- The interval partition below a supremum uses a strictly increasing cofinal sequence. Continuity of the sequence and the value zero at the start are not needed.
- In Theorem 2 the points of the ground set are labelled by sequences through an injection, instead of working on a set of sequences and transporting the family afterwards.

## Not covered

- Section 5 (Theorem 3): the forcing argument, the chain condition and the independence of $`\Phi(\aleph_\omega)`$.
- Section 6: the deduction from set mappings without large free sets is not formalized as an argument, and the cited existence of such mappings is not formalized. The conclusion $`\Phi(\mu)`$ under the hypotheses of that section already follows from `containment_of_two_power`.
- The literature comparisons in [REVIEW.md](REVIEW.md), the stick type equivalence and the refinement of members stated there.
