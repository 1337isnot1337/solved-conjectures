import StarSharpNestedEqual

/-!
# Strictness after restriction to a row of minimum size

Equality in the shift-one bound would force each other row to omit
all s of its missing columns within the fixed row. Every row would then
have s omissions, and these omission sets would be pairwise disjoint.
There are more rows than columns and every omission set is nonempty.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V}

/-- Restricting a shift-two failure to a row with s omissions leaves
strictly fewer than twice as many rows as remaining columns. -/
theorem nested_strict {q s : ℕ} (hq : 0 < q) (fail : ¬ NestedRows I X C q 2)
    (mi : MaxMiss I X C s) (fit : Fit q 1 I.card X.card s) :
    X.card + 2*s ≤ 2*I.card := by
  by_contra! large
  have many := fit.many
  have pos := fit.ps
  have sub (i k : ι) : (I \ C i) ∩ C k ⊆ I ∩ C k :=
    subset_inter (inter_subset_left.trans sdiff_subset) inter_subset_right
  have fixed (i : ι) (hi : i ∈ X) (maxi : (I \ C i).card + s = I.card)
      (k : ι) (hk : k ∈ X) (ne : i ≠ k) :
      (I \ C k).card + s = I.card ∧ Disjoint (I ∩ C i) (I ∩ C k) := by
    have smaller : ¬ NestedRows (I \ C i) (X.erase i) C q 1 :=
      (nested_rules C q).row (j := 0) fail hi
    have count := card_erase_add_one hi
    have cap := nested_base smaller
    have eq : (X.erase i).card = 2 * (I \ C i).card := by omega
    have rows (j : ι) (hj : j ∈ X.erase i) : q ≤ ((I \ C i) \ C j).card := by
      have := card_sdiff_add_card_inter (I \ C i) (C j)
      have := card_sdiff_add_card_inter I (C j)
      have := card_le_card (sub i j)
      have := mi.2 j (mem_of_mem_erase hj)
      omega
    have pair := nested_equal hq smaller eq rows k (mem_erase.mpr ⟨ne.symm, hk⟩)
    have := card_sdiff_add_card_inter (I \ C i) (C k)
    have := card_sdiff_add_card_inter I (C k)
    have := card_le_card (sub i k)
    have := mi.2 k hk
    have all : (I \ C i) ∩ C k = I ∩ C k :=
      eq_of_subset_of_card_le (sub i k) (by omega)
    refine ⟨by omega, disjoint_left.mpr ?_⟩
    intro x xi xk
    rw [← all] at xk
    exact (mem_sdiff.mp (mem_inter.mp xk).1).2 (mem_inter.mp xi).2
  obtain ⟨i, hi, maxi⟩ := mi.1
  have every (k : ι) (hk : k ∈ X) : (I \ C k).card + s = I.card := by
    by_cases eq : i = k
    · exact eq ▸ maxi
    exact (fixed i hi maxi k hk eq).1
  have apart : (↑X : Set ι).PairwiseDisjoint (fun j => I ∩ C j) :=
    fun j hj k hk ne => (fixed j hj (every j hj) k hk ne).2
  have inside : X.biUnion (fun j => I ∩ C j) ⊆ I :=
    biUnion_subset.mpr fun _ _ => inter_subset_left
  have size (j : ι) (hj : j ∈ X) : (I ∩ C j).card = s := by
    have := card_sdiff_add_card_inter I (C j)
    have := every j hj
    omega
  have total := card_le_card inside
  rw [card_biUnion apart, sum_const_nat size] at total
  have := Nat.mul_le_mul_left X.card pos
  omega

end Stars.Extras.Sharp
