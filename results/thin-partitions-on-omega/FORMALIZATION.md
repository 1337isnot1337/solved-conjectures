# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3733) with Claude Opus 5.6.

The Lean development proves Theorem 1 of [PROOF.md](PROOF.md), both implications behind Corollary 2, and the closing remark. The independence statement of Corollary 2 is not formalized. It says that ZFC neither proves nor refutes the existence of the group, so it is a statement about ZFC and not a theorem inside it. The Lean theorems are the implications from Martin's axiom and from the continuum hypothesis. That each hypothesis is consistent with ZFC is quoted from the literature.

- [Main theorems and the existence of a group](../../lean/Conjectures/ThinPartitionsOnOmega.lean)
- [Definitions, the classes and Theorem 1](../../lean/Conjectures/ThinPartitionsOnOmega/Thin.lean)
- [Martin's axiom and the poset](../../lean/Conjectures/ThinPartitionsOnOmega/Martin.lean)
- [Kőnig's edge colouring theorem](../../lean/Conjectures/ThinPartitionsOnOmega/EdgeColouring.lean)
- [Almost disjoint refinements](../../lean/Conjectures/ThinPartitionsOnOmega/AlmostDisjoint.lean)

All names below are in the namespace `ThinPartitionsOnOmega`.

## Theorem 1

**Lean excerpt**

```lean
theorem isUnionOfThin_of_martin {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hMA : MartinSigmaLinked κ)
    (G : Subgroup (Equiv.Perm ℕ)) (hG : #G ≤ κ) {m : ℕ} (hm : 1 ≤ m) {T : Set ℕ}
    (hT : IsThin G m T) : IsUnionOfThin G m T

theorem isUnionOfThin_of_countable (G : Subgroup (Equiv.Perm ℕ)) (hG : #G ≤ ℵ₀) {m : ℕ}
    (hm : 1 ≤ m) {T : Set ℕ} (hT : IsThin G m T) : IsUnionOfThin G m T
```

The first theorem is Theorem 1. The axiom $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$ is its hypothesis `hMA`, as in the written statement. For $`\kappa=\aleph_0`$ the axiom is a theorem, `martinSigmaLinked_aleph0`. This gives the second theorem, which has no such hypothesis.

## Problem 6.7

**Lean excerpt**

```lean
theorem no_group_of_martinSigmaLinked (hMA : MartinSigmaLinked ℵ₁) :
    ¬ ∃ G : Subgroup (Equiv.Perm ℕ), #G = ℵ₁ ∧ IsThin G 2 univ ∧ ∀ n, ¬ IsUnionOfThin G n univ

theorem no_group_of_martinsAxiom (hMA : MartinsAxiom) (hc : (ℵ₁ : Cardinal.{0}) < 𝔠) :
    ¬ ∃ G : Subgroup (Equiv.Perm ℕ), #G = ℵ₁ ∧ IsThin G 2 univ ∧ ∀ n, ¬ IsUnionOfThin G n univ

theorem exists_group_reaping : ∃ G : Subgroup (Equiv.Perm ℕ),
    #G = reapingNumber ∧ IsThin G 2 univ ∧ ∀ n, ¬ IsUnionOfThin G n univ

theorem exists_group_of_reaping_eq (h : reapingNumber = ℵ₁) :
    ∃ G : Subgroup (Equiv.Perm ℕ), #G = ℵ₁ ∧ IsThin G 2 univ ∧ ∀ n, ¬ IsUnionOfThin G n univ

theorem exists_group_of_ch (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ G : Subgroup (Equiv.Perm ℕ), #G = ℵ₁ ∧ IsThin G 2 univ ∧ ∀ n, ¬ IsUnionOfThin G n univ
```

The first two theorems say that no group as in Problem 6.7 exists if $`\mathrm{MA}_{\omega_1}(\sigma\text{-linked})`$ holds, and so none exists under Martin's axiom with $`\mathfrak c\gt\omega_1`$.

`exists_group_reaping` needs no hypothesis. It is Theorem 6.3 of Banakh and Protasov, which the written proof quotes: there is a group of cardinality $`\mathfrak r`$ whose space is 2-thin and not a union of finitely many thin sets. The source also says that the group is almost Boolean and the space is cellular. The written proof does not use these two properties and they are not formalized. The last two theorems give a group of cardinality $`\omega_1`$ if $`\mathfrak r=\omega_1`$, in particular under the continuum hypothesis.

## The remark

**Lean excerpt**

```lean
theorem leastBad_le_reaping : leastBad ≤ reapingNumber

theorem not_martin_leastBad : ¬ MartinSigmaLinked leastBad
```

`leastBad` is the least cardinality of a group whose space is 2-thin and not a union of finitely many thin sets. `exists_leastBad` proves that such groups exist, and `aleph0_lt_leastBad` that this cardinality is uncountable. `lt_leastBad_of_martin` and `lt_reapingNumber_of_martin` give $`\kappa\lt`$ `leastBad` $`\le\mathfrak r`$ from $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$. `exists_group_iff_leastBad_eq` says that a group as in Problem 6.7 exists if and only if `leastBad` is $`\omega_1`$.

## Definitions

- `coarse G` is the finitary coarse structure $`\mathcal E_G`$ exactly as in the written proof, and `ball E x` is the set $`E(x)`$.
- `IsThin G m T` says that for every $`E\in\mathcal E_G`$ all but finitely many $`x\in T`$ satisfy $`|E(x)\cap T|\le m`$. `isThin_iff` is the equivalent description with finite sets of group elements.
- `IsUnionOfThin G n T` says that $`T`$ is a union of $`n`$ thin sets. They may overlap or be empty.
- `MartinSigmaLinked κ` says that for every nonempty σ-linked partial order and every family of at most $`\kappa`$ dense subsets there is a filter that meets all of them. The partial orders are those in the universe `Type`. Filters are Mathlib's `Order.PFilter`.
- `MartinCcc κ` is the same for all nonempty partial orders with the countable chain condition, and `MartinsAxiom` is `MartinCcc κ` for all $`\kappa\lt\mathfrak c`$.
- `reapingNumber` is the least cardinality of a family of infinite sets such that for every infinite $`a\subseteq\omega`$ some member is almost contained in $`a`$ or in $`\omega\setminus a`$.

## The parts of the proof

| Written proof | Lean |
|---|---|
| (2.1) | `classSystem` |
| The set of conditions and its order, with transitivity | `Cond` and its `PartialOrder` instance |
| Density in (2.2) and (2.3), compatibility in (2.4) | `exists_extension` |
| Kőnig's edge colouring theorem | `exists_edgeColouring` |
| The poset is σ-linked | `sigmaLinked_cond` |
| The function given by the filter | `exists_colouring` |
| Martin's axiom implies the axiom for σ-linked posets | `SigmaLinked.countableChains`, `MartinCcc.sigmaLinked` |

For `exists_group_reaping` the development also proves that fewer than $`\mathfrak c`$ infinite sets of natural numbers have an almost disjoint refinement (`exists_refinement`). This is Lemma 6.5 of the source, where it is quoted.

## Differences from the written proof

- The steps (2.2), (2.3) and (2.4) are one lemma. Two conditions with the same colouring have a common extension with any larger finite set of group elements and with any given point in the domain.
- A partial colouring is a finitely supported function with values in $`\{0,\dots,m\}`$, where 0 means that the point is not in the domain.
- The order on conditions has the extra clause that each old class is contained in a new class. For the classes of a permutation group this follows from $`F\subseteq F'`$.
- For $`\mathfrak r=\mathfrak c`$ the source uses an ultrafilter. The Lean proof lists all finite colourings along an almost disjoint family of size $`\mathfrak c`$ instead.

## What is not covered

- The consistency with ZFC of Martin's axiom with $`\mathfrak c\gt\omega_1`$, the consistency of the continuum hypothesis, and so the independence statement of Corollary 2.

## Checks

The files contain no `sorry` and no added axioms. The theorems displayed above depend only on `propext`, `Classical.choice` and `Quot.sound`. Martin's axiom, $`\mathfrak r=\omega_1`$ and the continuum hypothesis occur only as hypotheses.
