import Conjectures.IntersectingFamilyDegree.Large

/-!
# Fixed rank and a large ground set

For every `k ≥ 2` there is no counterexample with `n ≥ k³ + 2`. This covers the finitely many small
ranks in the consequence with an absolute constant.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The number of `k`-sets that contain three given points. -/
def triple (n k : ℕ) : ℕ := if 3 ≤ k then (n - 3).choose (k - 3) else 0

/-- The number of members that contain a given set. -/
def codeg (F : Finset (Finset α)) (S : Finset α) : ℕ := #(F.filter fun K => S ⊆ K)

namespace Counterexample

variable {F : Finset (Finset α)} {T : Finset α} {k : ℕ} (h : Counterexample F T k)

include h

lemma codeg_triple {S : Finset α} (hS : #S = 3) : codeg F S ≤ triple (Fintype.card α) k := by
  rw [codeg, triple]
  split_ifs with hk
  · refine (card_le_card (filter_subset_filter _ h.sized)).trans (le_of_eq ?_)
    rw [card_supersets (subset_univ _) k (by omega), card_univ, hS]
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro K hK hSK
    have := card_le_card hSK
    rw [hS, h.mem_card hK] at this; omega

/-- A pair that a member avoids lies in few members. -/
lemma codeg_pair {P A : Finset α} (hP : #P = 2) (hA : A ∈ F) (hd : Disjoint P A) :
    codeg F P ≤ k * triple (Fintype.card α) k := by
  have hsub : F.filter (fun K => P ⊆ K) ⊆ A.biUnion fun y => F.filter fun K => insert y P ⊆ K := by
    intro K hK
    rw [mem_filter] at hK
    obtain ⟨y, hy1, hy2⟩ := not_disjoint_iff.1 (h.inter (mem_coe.2 hK.1) (mem_coe.2 hA))
    exact mem_biUnion.2 ⟨y, hy2, mem_filter.2 ⟨hK.1, insert_subset hy1 hK.2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← h.mem_card hA, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  have := h.codeg_triple (S := insert y P) (by
    rw [card_insert_of_notMem (fun hh => disjoint_left.1 hd hh hy), hP])
  rwa [h.mem_card hA]

/-- **Fixed rank.** -/
theorem absurd_of_cube (hk : 2 ≤ k) (hn : k ^ 3 + 2 ≤ Fintype.card α) : False := by
  obtain ⟨c, hc⟩ : ∃ c, c = triple (Fintype.card α) k := ⟨_, rfl⟩
  -- a pair in more than `k c` members meets every member
  have hmeet : ∀ x y, x ≠ y → k * c < codeg F {x, y} → ∀ A ∈ F, x ∈ A ∨ y ∈ A := by
    intro x y hxy hh A hA
    by_contra hn
    push Not at hn
    refine absurd hh (not_lt.2 (hc ▸ h.codeg_pair (card_pair hxy) hA (disjoint_left.2 ?_)))
    intro z hz hzA
    rcases mem_insert.1 hz with rfl | hz
    · exact hn.1 hzA
    · exact hn.2 (mem_singleton.1 hz ▸ hzA)
  have hbig : k * (k * c) ≤ (Fintype.card α - 2).choose (k - 2) := by
    rw [hc, triple]
    split_ifs with h3
    · have e := Nat.add_one_mul_choose_eq (Fintype.card α - 3) (k - 3)
      have h27 : 3 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left h3 3
      rw [show Fintype.card α - 3 + 1 = Fintype.card α - 2 by omega,
        show k - 3 + 1 = k - 2 by omega] at e
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k - 2)
      rw [← e]
      calc k * (k * (Fintype.card α - 3).choose (k - 3)) * (k - 2)
          ≤ k * (k * (Fintype.card α - 3).choose (k - 3)) * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = k ^ 3 * (Fintype.card α - 3).choose (k - 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · simp
  -- every point of `T` lies in such a pair
  have hheavy : ∀ i ∈ T, ∃ y, y ≠ i ∧ k * c < codeg F {i, y} := by
    intro i hi
    by_contra hh
    push Not at hh
    obtain ⟨A, hA, hiA⟩ := h.exists_notMem hk i
    refine absurd (h.large i hi) (not_lt.2 (le_trans ?_ hbig))
    have hsub : F.filter (fun K => i ∈ K) ⊆ A.biUnion fun y => F.filter fun K => {i, y} ⊆ K := by
      intro K hK
      rw [mem_filter] at hK
      obtain ⟨y, hy1, hy2⟩ := not_disjoint_iff.1 (h.inter (mem_coe.2 hK.1) (mem_coe.2 hA))
      exact mem_biUnion.2 ⟨y, hy2, mem_filter.2 ⟨hK.1, insert_subset hK.2
        (singleton_subset_iff.2 hy1)⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ y ∈ A, #(F.filter fun K => {i, y} ⊆ K) ≤ ∑ _y ∈ A, k * c :=
          sum_le_sum fun y hy => hh y fun hyi => hiA (hyi ▸ hy)
      _ = _ := by rw [sum_const, smul_eq_mul, h.mem_card hA]
  -- two such pairs meet
  have hcross : ∀ x y u v, x ≠ y → u ≠ v → k * c < codeg F {x, y} → k * c < codeg F {u, v} →
      x = u ∨ x = v ∨ y = u ∨ y = v := by
    intro x y u v hxy huv h1 h2
    by_contra hh
    push Not at hh
    refine absurd h1 (not_lt.2 ?_)
    have hsub : F.filter (fun K => {x, y} ⊆ K) ⊆ (F.filter fun K => insert u {x, y} ⊆ K)
        ∪ F.filter fun K => insert v {x, y} ⊆ K := by
      intro K hK
      rw [mem_filter] at hK
      rw [mem_union, mem_filter, mem_filter]
      rcases hmeet u v huv h2 K hK.1 with h3 | h3
      · exact Or.inl ⟨hK.1, insert_subset h3 hK.2⟩
      · exact Or.inr ⟨hK.1, insert_subset h3 hK.2⟩
    have h3 : ∀ w, w ≠ x → w ≠ y → codeg F (insert w {x, y}) ≤ c := fun w hw1 hw2 => by
      rw [hc]
      exact h.codeg_triple (by rw [card_insert_of_notMem (by simp [hw1, hw2]), card_pair hxy])
    calc codeg F {x, y} ≤ codeg F (insert u {x, y}) + codeg F (insert v {x, y}) :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ c + c := Nat.add_le_add (h3 u hh.1.symm hh.2.2.1.symm) (h3 v hh.2.1.symm hh.2.2.2.symm)
      _ = 2 * c := by ring
      _ ≤ k * c := Nat.mul_le_mul_right _ hk
  -- all such pairs have a common point `z`
  have hstar : ∃ z, ∀ i ∈ T, i ≠ z → k * c < codeg F {i, z} := by
    have hTc := h.card_T
    obtain ⟨a, ha⟩ : T.Nonempty := card_pos.1 (by omega)
    obtain ⟨b, hba, hab⟩ := hheavy a ha
    obtain ⟨d, hd⟩ : (T \ {a, b}).Nonempty := by
      have := le_card_sdiff {a, b} T
      rw [card_pair hba.symm] at this
      exact card_pos.1 (by omega)
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hd
    obtain ⟨e, hed, hde⟩ := hheavy d hd.1
    -- name the common point `z` and the other point `u`
    obtain ⟨z, u, hzu, huz, hez, hpair⟩ : ∃ z u, z ≠ u ∧ k * c < codeg F {u, z} ∧ e = z ∧
        ({z, u} : Finset α) = {a, b} := by
      rcases hcross a b d e hba.symm hed.symm hab hde with h1 | h1 | h1 | h1
      · exact absurd h1.symm hd.2.1
      · exact ⟨a, b, hba.symm, by rwa [pair_comm], h1.symm, rfl⟩
      · exact absurd h1.symm hd.2.2
      · exact ⟨b, a, hba, hab, h1.symm, pair_comm _ _⟩
    have hdz : d ≠ z := fun hh => by
      have : d ∈ ({a, b} : Finset α) := hpair ▸ hh ▸ mem_insert_self _ _
      simp [hd.2.1, hd.2.2] at this
    have hdu : d ≠ u := fun hh => by
      have : d ∈ ({a, b} : Finset α) := hpair ▸ hh ▸ mem_insert_of_mem (mem_singleton_self _)
      simp [hd.2.1, hd.2.2] at this
    rw [hez] at hde
    refine ⟨z, fun i hi hiz => ?_⟩
    by_cases hid : i = d
    · rw [hid]; exact hde
    by_cases hiu : i = u
    · rw [hiu]; exact huz
    obtain ⟨y, hyi, hy⟩ := hheavy i hi
    have c1 := hcross i y u z hyi.symm hzu.symm hy huz
    have c2 := hcross i y d z hyi.symm hdz hy hde
    have hyz : y = z := by
      rcases c1 with c1 | c1 | c1 | c1
      · exact absurd c1 hiu
      · exact absurd c1 hiz
      · rcases c2 with c2 | c2 | c2 | c2
        · exact absurd c2 hid
        · exact absurd c2 hiz
        · exact absurd (c2.symm.trans c1) hdu
        · exact c2
      · exact c1
    rwa [hyz] at hy
  obtain ⟨z, hz⟩ := hstar
  obtain ⟨A, hA, hzA⟩ := h.exists_notMem hk z
  have hsub : T.erase z ⊆ A := by
    intro i hi
    rw [mem_erase] at hi
    exact (hmeet i z hi.1 (hz i hi.2 hi.1) A hA).resolve_right hzA
  have h1 := card_le_card hsub
  have h2 := pred_card_le_card_erase (s := T) (a := z)
  rw [h.mem_card hA] at h1
  rw [h.card_T] at h2
  omega

end Counterexample

end IntersectingFamilyDegree
