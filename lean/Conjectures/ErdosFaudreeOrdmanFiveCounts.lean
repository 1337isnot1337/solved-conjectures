import Conjectures.ErdosFaudreeOrdmanFiveGroups

/-! A neighbor is determined by its one label in the center and its
remaining labels in the complement. Counting those choices separately
bounds every group, including its numbers of each neighbor size. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset
open scoped Classical
noncomputable section

def number (i : Face) (c : Label) (b : ℕ) : ℝ :=
  ((cluster i c).filter fun k => k.card = b).card

variable {i j : Face} {c : Label}

theorem by_size (f : ℕ → ℝ) :
    (∑ k ∈ cluster i c, f k.card) =
    number i c 2 * f 2 + number i c 3 * f 3 + number i c 4 * f 4 := by
  simp only [number,← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hs := (edge_sizes (mem_cluster.mp hk).1).2
  have z : k.card = 2 ∨ k.card = 3 ∨ k.card = 4 := by omega
  rcases z with r|r|r <;> simp [r]

private theorem split_count (i : Face) (c : Label) (b : ℕ) :
    number i c b ≤
      ((if i.card = 2 ∧ b ≠ 4 ∧ c.isSome then 1 else i.card : ℕ) : ℝ) *
      ((if i.card = 3 ∧ b = 2 then 1 else (5-i.card).choose (b-1) : ℕ) : ℝ) := by
  let s : Finset Face := if i.card = 2 ∧ b ≠ 4 ∧ c.isSome then {{c.getD 0}}
    else i.powersetCard 1
  let t : Finset Face := if i.card = 3 ∧ b = 2 then {{c.getD 0}}
    else (univ \ i).powersetCard (b-1)
  have card : (univ \ i).card = 5-i.card := by
    simp [card_sdiff_of_subset (subset_univ _)]
  have bound : ((cluster i c).filter fun k => k.card = b).card ≤ (s ×ˢ t).card := by
    refine card_le_card_of_injOn (fun k => (i ∩ k,k \ i)) ?_ ?_
    · intro k hk
      obtain ⟨hkj,rfl⟩ := mem_filter.mp hk
      obtain ⟨he,hb⟩ := mem_cluster.mp hkj
      have hc := (edge_sizes he).1
      have hd : (k \ i).card = k.card-1 := by
        have eq := card_sdiff_add_card_inter k i
        rw [inter_comm] at eq
        omega
      apply mem_product.mpr
      constructor
      · unfold s
        split
        · next e =>
            cases c with
            | none => simp at e
            | some a =>
              have ha : a ∈ i ∩ k := by
                simpa [belongs,used,groupLabels,e.1,e.2.1] using hb
              exact mem_singleton.mpr (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
                (by simp [hc])).symm
        exact mem_powersetCard.mpr ⟨inter_subset_left,hc⟩
      unfold t
      split
      · next e =>
          cases c with
          | none => simp [belongs,e.1] at hb
          | some a =>
            have ha : a ∈ k \ i := by
              simp [belongs,used,groupLabels,e.1] at hb
              exact mem_sdiff.mpr ⟨hb.2,hb.1⟩
            exact mem_singleton.mpr (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
              (by simp [hd,e.2])).symm
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,hd⟩
    intro k _ l _ eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    ext u
    have h₃ := Finset.ext_iff.mp h₁ u
    have h₄ := Finset.ext_iff.mp h₂ u
    simp only [mem_inter,mem_sdiff] at h₃ h₄
    tauto
  rw [card_product] at bound
  have cs : s.card = if i.card = 2 ∧ b ≠ 4 ∧ c.isSome then 1 else i.card := by
    unfold s
    split <;> simp [card_powersetCard]
  have ct : t.card = if i.card = 3 ∧ b = 2 then 1 else (5-i.card).choose (b-1) := by
    unfold t
    split <;> simp [card_powersetCard,card]
  rw [cs,ct] at bound
  unfold number
  exact_mod_cast bound

private theorem absent (b : ℕ) (no : ∀ k ∈ cluster i c, k.card ≠ b) : number i c b ≤ 0 := by
  have he : (cluster i c).filter (fun k => k.card = b) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun k hk => no k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  simp [number,he]

theorem counts (hj : j ∈ cluster i c) :
    (i.card = 2 ∧ number i c 2 ≤ 3 ∧ number i c 3 ≤ 3 ∧ number i c 4 ≤ 2) ∨
    (i.card = 2 ∧ (number i c 2 ≤ 0 ∧ j.card ≠ 2) ∧ number i c 3 ≤ 6 ∧ number i c 4 ≤ 2) ∨
    (i.card = 3 ∧ number i c 2 ≤ 3 ∧ number i c 3 ≤ 3 ∧ number i c 4 ≤ 0) ∨
    (i.card = 4 ∧ number i c 2 ≤ 4 ∧ number i c 3 ≤ 0 ∧ number i c 4 ≤ 0) := by
  have hs := (edge_sizes (mem_cluster.mp hj).1).2
  have z : i.card = 2 ∨ i.card = 3 ∨ i.card = 4 := by omega
  have h₂ := split_count i c 2
  have h₃ := split_count i c 3
  have h₄ := split_count i c 4
  rcases z with e|e|e
  · cases c with
    | some a =>
      norm_num [e,Nat.choose] at h₂ h₃ h₄
      exact .inl ⟨e,h₂,h₃,h₄⟩
    | none =>
      have no (k : Face) (hk : k ∈ cluster i none) : k.card ≠ 2 := by
        have r := (mem_cluster.mp hk).2
        simp [belongs,e] at r
        omega
      norm_num [e,Nat.choose] at h₃ h₄
      exact .inr (.inl ⟨e,⟨absent _ no,no _ hj⟩,h₃,h₄⟩)
  · norm_num [e,Nat.choose] at h₂ h₃ h₄
    exact .inr (.inr (.inl ⟨e,h₂,h₃,h₄⟩))
  norm_num [e,Nat.choose] at h₂ h₃ h₄
  exact .inr (.inr (.inr ⟨e,h₂,h₃,h₄⟩))

end
end ErdosFaudreeOrdmanRectangle.Five
