# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3716) with Claude Opus 5.6.

The Lean development proves every statement of [PROOF.md](PROOF.md), without unproved hypotheses. This includes Theorem 1, the lemmas and propositions behind it, and the closing remark about three thin subsets.

- [Main theorems and Section 4](../../lean/Conjectures/ThinSubsetsAlephOne.lean)
- [Definitions and basic facts on thin subsets](../../lean/Conjectures/ThinSubsetsAlephOne/Thin.lean)
- [The group](../../lean/Conjectures/ThinSubsetsAlephOne/Group.lean)
- [The set and Proposition 3.2](../../lean/Conjectures/ThinSubsetsAlephOne/Set.lean)
- [The exact form of (3.1)](../../lean/Conjectures/ThinSubsetsAlephOne/Words.lean)

All names below are in the namespace `ThinSubsetsAlephOne`.

## Main theorems

**Lean excerpt**

```lean
theorem thin_subsets_aleph_one : ∃ (G : Type) (_ : Group G), #G = ℵ₁ ∧
    (∀ n ≥ 2, ∃ X : Set (G × Multiplicative ℤ), IsNThin n X ∧ ¬ IsUnionOfThin n X) ∧
    ∃ X : Set G, IsNThin 2 X ∧ ¬ IsUnionOfThin 2 X ∧ IsUnionOfThin 3 X

theorem banakh_protasov_problem_6_10 (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ (Γ : Type) [Group Γ], #Γ = ℵ₁ → ∀ X : Set Γ, IsNThin n X →
      ∃ P : Fin n → Set Γ, (∀ i, IsNThin 1 (P i)) ∧ X = ⋃ i, P i ∧
        Pairwise fun i j => Disjoint (P i) (P j)
```

`thin_subsets_aleph_one` is Theorem 1. One group $`G`$ of cardinality $`\aleph_1`$ works for all $`n\ge2`$: the group $`G\times\mathbb Z`$ has an $`n`$-thin subset that is not a union of $`n`$ thin subsets. The group $`G`$ itself has a 2-thin subset that is not a union of two thin subsets but is a union of three.

`banakh_protasov_problem_6_10` is the negative answer to Problem 6.10 for each $`n\ge2`$, in the words of the question: not every $`n`$-thin subset of every group of cardinality $`\aleph_1`$ can be partitioned into $`n`$ thin subsets.

## Definitions

- `IsNThin n X` is the definition of the written proof. For every finite $`F`$, all but finitely many $`x\in X`$ satisfy $`|(\{x\}\cup Fx)\cap X|\le n`$. A thin set is a 1-thin set. The source defines $`n`$-thin sets through the entourages of the finitary coarse structure. `isNThin_iff_coarse` proves that its definition is equivalent to `IsNThin`.
- `IsUnionOfThin n X` says that $`X`$ is the union of $`n`$ thin subsets. They may overlap or be empty. `isUnionOfThin_iff_partition` shows that disjoint subsets give the same notion.
- `Multiplicative ℤ` is the group $`\mathbb Z`$ in multiplicative notation.
- `Omega1` is the well-ordered type of the countable ordinals.

## The parts of the proof

| Written proof | Lean |
|---|---|
| (1.1) | `isNThin_one_iff`, `isNThin_two_iff` |
| The variant with $`xF`$ in place of $`Fx`$ | `isNThinRight_inv_iff` |
| Lemma 2.1 | `exists_phi` |
| The group and its cardinality | `G`, `b_rel`, `G_universal`, `mk_G` |
| Britton's lemma for `G` | `britton` |
| (2.2) | `b_mul_notMem`, `b_mul_inj`, `b_conj_mem`, `b_conj_inj` |
| The words $`\pi_\xi(i)`$ are reduced and positive, of length $`i+1`$ | `pw_toWord` |
| (3.1) | `claim_3_1`, `claim_3_1_a`, `claim_3_1_h` |
| Proposition 3.2 | `prop_3_2_finite`, `prop_3_2_a`, `prop_3_2_a_inv`, `prop_3_2_h`, `prop_3_2_h_inv`, `prop_3_2_s`, `prop_3_2_s_inv`, `prop_3_2_b`, `prop_3_2_b_inv` |
| Corollary 3.3 | `T_two_thin` |
| Lemma 4.1 | `Tn_thin` |
| Proposition 4.2 | `Tn_not_union` |
| Remark on three thin subsets | `T_union_three` |

`IsUnionOfThin.isNThin` proves the remark of the landing page that a union of $`n`$ thin sets is $`n`$-thin.

## Differences from the written proof

- Mathlib has HNN extensions with one stable letter. The group `G` is the amalgamated product over the free group $`\mathbb F`$ of the HNN extensions with the single stable letters $`b_\eta`$. `G_universal` proves that it has the universal property of the presentation in the written proof, so it is the same group up to isomorphism.
- The main argument uses (3.1) only up to finitely many points, in the form `quotient_finite`. That form is proved with exponent sums. The exact statement (3.1) is proved separately and is not used in the main theorems. For the letters $`a_\xi`$ and $`h_k`$ it is stated for the letter itself; the inverse is the same statement with the two points exchanged.

## What is not covered

The results that the landing page quotes from other papers are not formalized and not used. These are the positive answers for countable groups and for abelian groups of cardinality $`\aleph_1`$, the bound $`n^2`$ at $`\aleph_1`$, and the example of G. Bergman at $`\aleph_2`$.

## Checks

The files contain no `sorry` and no added axioms. The two main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
