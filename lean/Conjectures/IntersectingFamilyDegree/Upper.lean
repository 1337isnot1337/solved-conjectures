import Conjectures.IntersectingFamilyDegree.Layers

/-!
# Upper shadows above the size of a star

If a family of `a`-sets in a `(k+1)`-set has more members than a star, then so have the families of
larger sets that contain a member. This follows from the Kruskal-Katona theorem for the complements.
-/

open Finset
open scoped FinsetFamily

namespace IntersectingFamilyDegree

/-- A family of `r`-sets with more than `k.choose r` members has a shadow with more than
`k.choose (r-1)` members. -/
lemma shadow_gt {n k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) (h : k.choose r < #𝒜) :
    k.choose (r - 1) < #(∂ 𝒜) := by
  have hle : #𝒜 ≤ n.choose r := by simpa using h𝒜.card_le
  obtain ⟨𝒞, hCc, hC⟩ := exists_initSeg n r (k.choose r + 1) (by omega)
  refine lt_of_lt_of_le ?_ (kruskal_katona h𝒜 (by omega) hC)
  have hcf := card_first hkn
  have hfirst : powersetCard r (first n k) ⊆ 𝒞 := by
    rcases hC.total (isInitSeg_first n k r) with h1 | h1
    · have := card_le_card h1
      rw [card_powersetCard, hcf] at this; omega
    · exact h1
  obtain ⟨A, hA, hAf⟩ : ∃ A ∈ 𝒞, ¬ A ⊆ first n k := by
    by_contra hh
    push Not at hh
    have : 𝒞 ⊆ powersetCard r (first n k) := fun A hA =>
      mem_powersetCard.2 ⟨hh A hA, hC.1 (mem_coe.2 hA)⟩
    have := card_le_card this
    rw [card_powersetCard, hcf] at this; omega
  obtain ⟨x, hxA, hxf⟩ := not_subset.1 hAf
  have hAc : #A = r := hC.1 (mem_coe.2 hA)
  obtain ⟨y, hy⟩ : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]; omega
  have hB : A.erase y ∈ ∂ 𝒞 := mem_shadow_iff.2 ⟨A, hA, y, (mem_erase.1 hy).2, rfl⟩
  have hBn : A.erase y ∉ powersetCard (r - 1) (first n k) := fun hh =>
    hxf ((mem_powersetCard.1 hh).1 (mem_erase.2 ⟨(mem_erase.1 hy).1.symm, hxA⟩))
  have hsub : insert (A.erase y) (powersetCard (r - 1) (first n k)) ⊆ ∂ 𝒞 := by
    refine insert_subset hB fun D hD => ?_
    rw [mem_powersetCard] at hD
    obtain ⟨z, hz⟩ : (first n k \ D).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hD.1, hcf, hD.2]; omega
    rw [mem_sdiff] at hz
    refine mem_shadow_iff.2 ⟨insert z D, hfirst (mem_powersetCard.2
      ⟨insert_subset hz.1 hD.1, ?_⟩), z, mem_insert_self _ _, erase_insert hz.2⟩
    rw [card_insert_of_notMem hz.2, hD.2]; omega
  have := card_le_card hsub
  rw [card_insert_of_notMem hBn, card_powersetCard, hcf] at this
  omega

variable {α : Type*} [DecidableEq α]

/-- One step of the upper shadow. -/
lemma up_succ_gt {Y : Finset α} {𝒜 : Finset (Finset α)} {k a : ℕ} (hY : #Y = k + 1)
    (h𝒜 : 𝒜 ⊆ powersetCard a Y) (ha : 1 ≤ a) (hak : a + 1 ≤ k) (h : k.choose (a - 1) < #𝒜) :
    k.choose a < #(up Y 𝒜 (a + 1)) := by
  obtain ⟨e, he⟩ := exists_transport Y
  obtain ⟨ℬ, hℬ⟩ : ∃ ℬ, ℬ = 𝒜.image (Y \ ·) := ⟨_, rfl⟩
  have hK : ∀ K ∈ 𝒜, K ⊆ Y ∧ #K = a := fun K hK => mem_powersetCard.1 (h𝒜 hK)
  have hℬc : #ℬ = #𝒜 := by
    rw [hℬ]
    refine card_image_of_injOn fun K hK1 K' hK2 hh => ?_
    have := congrArg (Y \ ·) hh
    simpa [sdiff_sdiff_right_self, inter_eq_right.2 (hK K hK1).1, inter_eq_right.2 (hK K' hK2).1]
      using this
  have hpc := card_pull e (𝒜 := ℬ) (by
    rw [he, hℬ]
    intro A hA
    obtain ⟨K, -, rfl⟩ := mem_image.1 hA
    exact sdiff_subset)
  have hsz : (pull e ℬ : Set (Finset (Fin #Y))).Sized (k + 1 - a) := by
    intro A hA
    have h1 := (mem_filter.1 (mem_coe.1 hA)).2
    rw [hℬ] at h1
    obtain ⟨K, hK1, hK2⟩ := mem_image.1 h1
    rw [← card_map e, ← hK2, card_sdiff_of_subset (hK K hK1).1, (hK K hK1).2, hY]
  have h1 := shadow_gt (n := #Y) (k := k) (r := k + 1 - a) (by omega) (by omega) (by omega) hsz (by
    rw [hpc, hℬc, show k + 1 - a = k - (a - 1) by omega, Nat.choose_symm (by omega)]; exact h)
  rw [show k + 1 - a - 1 = k - a by omega, Nat.choose_symm (by omega)] at h1
  refine h1.trans_le (card_le_card_of_injOn (fun B => Y \ B.map e) ?_ ?_)
  · intro B hB
    obtain ⟨A, hA, x, hx, rfl⟩ := mem_shadow_iff.1 (mem_coe.1 hB)
    have h2 := (mem_filter.1 hA).2
    rw [hℬ] at h2
    obtain ⟨K, hK1, hK2⟩ := mem_image.1 h2
    have hxe : e x ∈ Y \ K := by rw [hK2]; exact mem_map_of_mem e hx
    have h3 : Y \ (A.erase x).map e = insert (e x) K := by
      rw [map_erase, ← hK2]
      ext y
      simp only [mem_sdiff, mem_erase, mem_insert, not_and, not_not]
      rw [mem_sdiff] at hxe
      constructor
      · rintro ⟨h4, h5⟩
        by_cases hy : y = e x
        · exact Or.inl hy
        · exact Or.inr (h5 hy h4)
      · rintro (rfl | h4)
        · exact ⟨hxe.1, fun h5 => absurd rfl h5⟩
        · exact ⟨(hK K hK1).1 h4, fun _ _ => h4⟩
    rw [mem_coe]
    simp only [h3]
    rw [mem_sdiff] at hxe
    exact mem_up.2 ⟨⟨insert_subset hxe.1 (hK K hK1).1, by
      rw [card_insert_of_notMem hxe.2, (hK K hK1).2]⟩, K, hK1, subset_insert _ _⟩
  · intro B _ B' _ hh
    have h2 : ∀ B : Finset (Fin #Y), B.map e ⊆ Y := fun B => by
      conv_rhs => rw [← he]
      exact map_subset_map.2 (subset_univ B)
    have := congrArg (Y \ ·) hh
    simp only [sdiff_sdiff_right_self, inf_eq_inter, inter_eq_right.2 (h2 B),
      inter_eq_right.2 (h2 B')] at this
    exact map_injective e this

/-- The upper shadow stays above the size of a star. -/
lemma up_gt {Y : Finset α} {𝒜 : Finset (Finset α)} {k a : ℕ} (hY : #Y = k + 1)
    (h𝒜 : 𝒜 ⊆ powersetCard a Y) (ha : 1 ≤ a) (h : k.choose (a - 1) < #𝒜) {b : ℕ} (hab : a ≤ b)
    (hbk : b ≤ k) : k.choose (b - 1) < #(up Y 𝒜 b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine h.trans_le (card_le_card fun K hK => ?_)
    exact mem_up.2 ⟨mem_powersetCard.1 (h𝒜 hK), K, hK, subset_rfl⟩
  | succ b hab ih =>
    have h1 := up_succ_gt hY (filter_subset _ _) (by omega) (by omega) (ih (by omega))
    refine h1.trans_le (card_le_card fun K hK => ?_)
    obtain ⟨h2, L, hL, hLK⟩ := mem_up.1 hK
    obtain ⟨-, M, hM, hML⟩ := mem_up.1 hL
    exact mem_up.2 ⟨h2, M, hM, hML.trans hLK⟩

end IntersectingFamilyDegree
