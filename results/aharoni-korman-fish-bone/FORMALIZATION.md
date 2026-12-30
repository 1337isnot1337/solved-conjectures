# Lean formalization of the fish bone theorem for finite width

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3890) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The Lean development proves [Theorem 1 and Theorem 2 of the written note](PROOF.md) for posets of finite width and arbitrary cardinality. No external theorem is assumed. The main file is [AharoniKormanFishBone.lean](../../lean/Conjectures/AharoniKormanFishBone.lean); the proof is in the files of the folder [AharoniKormanFishBone](../../lean/Conjectures/AharoniKormanFishBone/). All names below are in the namespace `AharoniKormanFishBone`.

## Main statements

`finite_width_has_spine` is Theorem 1. Let `P` be a partially ordered type in any universe, and let `w` be a natural number such that every finite antichain of `P` has at most `w` elements. Then `P` has a chain `C` and a partition into antichains that all meet `C`.

**Lean excerpt**

```lean
theorem finite_width_has_spine (w : ℕ)
    (hw : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w) :
    ∃ C : Set P, IsChain (· ≤ ·) C ∧ ∃ 𝒜 : Set (Set P), Setoid.IsPartition 𝒜 ∧
      ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A ∧ (A ∩ C).Nonempty
```

`finite_width_has_stable` is Theorem 2. For the same posets and every infinite cardinal $`\kappa`$ there is a set $`T`$ whose elements are exactly the elements of `P` that are incomparable to fewer than $`\kappa`$ elements of $`T`$.

**Lean excerpt**

```lean
theorem finite_width_has_stable (w : ℕ)
    (hw : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ T : Set P, ∀ x, x ∈ T ↔ #{y ∈ T | ¬ x ≤ y ∧ ¬ y ≤ x} < κ
```

`Setoid.IsPartition`, `IsChain`, `IsAntichain` and `Cardinal` are the Mathlib notions. The cardinal in Theorem 2 is in the universe of `P`. The bound on finite antichains is equivalent to a bound on all antichains. `exists_spine_of_mk_le` is Theorem 1 with the bound on arbitrary antichains, and it adds that every class meets the chain in exactly one element.

## Definitions

- The proof works with subsets of one type `P`. The class `ChainCover P` says that `P` is a union of finitely many chains. `dilworth` derives it from the bound on finite antichains, by compactness from the finite Dilworth theorem in `ShatteredMatchings/Separable.lean`.
- `Stable κ Q T` says that `T` is $`\kappa`$-stable in `Q`, and `Admissible κ Q K` that `K` is admissible in `Q`.
- `DEnd κ e` and `UEnd κ e` are the down-ends and up-ends of Section 3 of the note. From Section 8 on, `BEnd κ b e` treats both types together: `b = false` is a down-end and `b = true` an up-end.
- `SpinePartition T f` represents a spine partition of `T` by the function `f` that sends each element to the index of its class. `exists_isSpine_iff` shows that `P` has a spine in the sense of Theorem 1 if and only if the whole poset has such a partition.
- `sig`, `Room`, `Good`, `Tower` and `Lhd` are $`\sigma(e)`$, room at an end, good ends, towers and the relation $`e\lhd f`$ of Sections 9 and 11. `SpineUpTo ν` and `TowerSplit ν` are the statements $`(\mathrm M_\nu)`$ and $`(\mathrm S_\nu)`$.

## Numbered statements

| Written note | Lean |
| --- | --- |
| Lemma 3 | `lemma_3` |
| Lemma 4 | `lemma_4` |
| Lemma 5 | `lemma_5_1`, `lemma_5_2` |
| Lemma 6 | `lemma_6_1_down`, `lemma_6_1_up`, `lemma_6_2_down`, `lemma_6_2_up`, `lemma_6_3`, `lemma_6_3_glue` |
| Lemmas 7 and 8 | `Bad.lemma_7`, `Bad.lemma_8` |
| Lemma 9 | `Band.lemma_9` |
| Lemma 10 | `Band.lemma_10_1`, `Band.lemma_10_2` |
| Lemmas 11 to 14 | `Band.lemma_11`, `Band.lemma_12`, `Band.lemma_13`, `Band.lemma_14` |
| Theorem 2 | `theorem_2`, `finite_width_has_stable` |
| Lemma 15 | `lemma_15_1`, `lemma_15_2` |
| Lemma 16 | `lemma_16` |
| Proposition 17 | `proposition_17` |
| Lemma 18 | `lemma_18` |
| Lemma 19 | `lemma_19` |
| Lemma 20 | `lemma_20` |
| Lemma 21 | `lemma_21_1`, `lemma_21_2` |
| Lemma 22 | `lemma_22` |
| Proposition 23 | `proposition_23_1`, `proposition_23_2` |
| Lemma 24 | `lemma_24` |
| Corollary 25 | `corollary_25` |
| Proposition 26 | `proposition_26`, `proposition_26_split` |
| Proposition 27 | `proposition_27` |
| Theorem 1 | `hasSpine`, `finite_width_has_spine` |

Some statements are arranged differently from the note.

- Lemmas 7 to 14 are steps in a proof by contradiction. Their standing assumptions are the structures `Bad` (Section 4 of the note) and `Band` (the set $`B`$ and the up-end $`z`$ after Lemma 8). `Bad.false` and `Band.false` show that neither structure exists.
- Lemma 12 is stated for a term that has the property in Lemma 11. Lemma 14 is stated for one step of the construction in Section 6, for terms with that property and for any set with the covering property in Lemma 13. The step itself, with (6.1) and (6.2), is `Band.exists_step`.
- `lemma_19` uses, in place of connectedness of the incomparability graph, the equivalent condition that the set is not a union of two nonempty parts with every element of the first smaller than every element of the second (`Light.conn`). `light_of_connected` derives it from the hypotheses of the note.
- `lemma_16` does not need the sets $`R_i`$ to be pairwise disjoint.
- The induction on the cardinality is `spineUpTo_and_towerSplit`.

## Scope

All results that the note cites in its proofs are proved here: Dilworth's theorem for infinite posets, Kőnig's lemma in the form that is used, and Zaguia's theorem on posets in which every element is incomparable to only finitely many others (`hasSpine_of_finite_I`). The proofs use the axiom of choice, as in the note.

The remarks on earlier work in Section 14 of the note are not formalized. This includes the false statement for posets that only have no infinite antichain.
