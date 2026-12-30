import Conjectures.DeepIntersectingShadows.Compress

/-!
# Reduction to full downsets

A downset in which every union of two members has at most `s` points can be compressed until it
contains every set that is smaller than some member.
-/

open Finset

namespace DeepIntersectingShadows

variable {α : Type*} [DecidableEq α]

/-- An involution that exchanges two disjoint sets of the same size. -/
lemma exists_exchange {S T : Finset α} (hST : Disjoint S T) (h : #S = #T) :
    ∃ σ : α → α, (∀ x, σ (σ x) = x) ∧ (∀ x ∈ S, σ x ∈ T) ∧ (∀ x ∈ T, σ x ∈ S) ∧
      ∀ x, x ∉ S → x ∉ T → σ x = x := by
  let e : S ≃ T := S.equivOfCardEq h
  let σ : α → α := fun x => if hx : x ∈ S then e ⟨x, hx⟩ else if hx : x ∈ T then e.symm ⟨x, hx⟩ else x
  have h1 : ∀ x (hx : x ∈ S), σ x = e ⟨x, hx⟩ := fun x hx => by simp [σ, hx]
  have h2 : ∀ x (hx : x ∈ T), σ x = e.symm ⟨x, hx⟩ := fun x hx => by
    simp [σ, hx, disjoint_right.1 hST hx]
  have h3 : ∀ x, x ∉ S → x ∉ T → σ x = x := fun x hx hx' => by simp [σ, hx, hx']
  refine ⟨σ, fun x => ?_, fun x hx => by rw [h1 x hx]; exact (e _).2,
    fun x hx => by rw [h2 x hx]; exact (e.symm _).2, h3⟩
  by_cases hx : x ∈ S
  · rw [h1 x hx, h2 _ (e _).2]; simp
  · by_cases hx' : x ∈ T
    · rw [h2 x hx', h1 _ (e.symm _).2]; simp
    · rw [h3 x hx hx', h3 x hx hx']

lemma card_pair (Z : Finset α) {a b : α} (hab : a ≠ b) :
    #Z = #((Z.erase a).erase b) + (if a ∈ Z then 1 else 0) + if b ∈ Z then 1 else 0 := by
  have h1 : ∀ (Y : Finset α) (c : α), #Y = #(Y.erase c) + if c ∈ Y then 1 else 0 := fun Y c => by
    split_ifs with h
    · exact (card_erase_add_one h).symm
    · rw [erase_eq_of_notMem h, add_zero]
  rw [h1 Z a, h1 (Z.erase a) b]
  have : b ∈ Z.erase a ↔ b ∈ Z := by rw [mem_erase]; exact and_iff_right hab.symm
  simp only [this]
  have : a ∈ Z.erase a ↔ False := by simp
  omega

/-- The union bound after one compression step, in the case that uses the minimal distance. -/
lemma union_core {D : Finset (Finset α)} {s : ℕ} (hs : ∀ A ∈ D, ∀ B ∈ D, #(A ∪ B) ≤ s)
    {S T : Finset α} (hST : Disjoint S T) {σ : α → α} {v : α} (hσ : Pairing σ v)
    (h1 : ∀ x ∈ S, σ x ∈ T) (h2 : ∀ x ∈ T, σ x ∈ S) (h3 : ∀ x, x ∉ S → x ∉ T → σ x = x)
    (hT : T.Nonempty) (hmin : ∀ U ∈ D, ∀ W, #W + 1 = #U → #(W \ U) < #T → W ∈ D)
    {X Y : Finset α} (hvX : v ∉ X) (hX : insert v X ∈ D) (hvY : v ∉ Y) (hY : Y ∈ D) :
    #(X.image σ ∪ Y) ≤ s := by
  by_contra hcon
  -- few new elements when one pair is left alone
  have hnew : ∀ W Z : Finset α, ∀ b ∈ T, (∀ x ∈ W \ Z, (x ∈ S ∨ x ∈ T) ∧ x ≠ b ∧ x ≠ σ b ∧ σ x ∈ Z) →
      #(W \ Z) < #T := by
    intro W Z b hb hW
    rw [← card_erase_add_one hb, Nat.lt_succ_iff]
    refine card_le_card_of_injOn (fun x => if x ∈ T then x else σ x) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_)
    · obtain ⟨h4, h5, h6, h7⟩ := hW x hx
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff]
      split_ifs with h8
      · exact ⟨h8, h5⟩
      · exact ⟨h1 x (h4.resolve_right h8), fun h9 => h6 (by rw [← h9, hσ.invol])⟩
    · obtain ⟨-, -, -, h7⟩ := hW x hx
      obtain ⟨-, -, -, h7'⟩ := hW y hy
      have hx' := (mem_sdiff.1 (mem_coe.1 hx)).2
      have hy' := (mem_sdiff.1 (mem_coe.1 hy)).2
      simp only at hxy
      split_ifs at hxy
      · exact hxy
      · exact absurd (hxy ▸ h7') hx'
      · exact absurd (hxy ▸ h7) hy'
      · exact hσ.inj hxy
  have hne : ∀ b ∈ T, σ b ≠ b := fun b hb h => disjoint_left.1 hST (h2 b hb) (by rw [h]; exact hb)
  -- `X` and `Y` contain the same member of every pair
  have hcl : ∀ b ∈ T, (b ∈ X ∧ b ∈ Y ∧ σ b ∉ X ∧ σ b ∉ Y) ∨ (σ b ∈ X ∧ σ b ∈ Y ∧ b ∉ X ∧ b ∉ Y) := by
    intro b hb
    let ρ : α → α := fun x => if x = b ∨ x = σ b then x else σ x
    have hρ1 : ∀ {x}, x ≠ b → x ≠ σ b → ρ x = σ x := fun h4 h5 => ite_eq_right (by tauto)
    have hρb : ρ b = b := ite_eq_left (Or.inl rfl)
    have hρa : ρ (σ b) = σ b := ite_eq_left (Or.inr rfl)
    have hρi : ∀ x, ρ (ρ x) = x := fun x => by
      by_cases h4 : x = b
      · rw [h4, hρb, hρb]
      by_cases h5 : x = σ b
      · rw [h5, hρa, hρa]
      rw [hρ1 h4 h5, hρ1 (fun h6 => h5 (by rw [← h6, hσ.invol])) (fun h6 => h4 (hσ.inj h6)), hσ.invol]
    have hmem : ∀ {x}, x ∈ X.image ρ ↔ ρ x ∈ X := fun {x} => by
      rw [mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [hρi], fun hx => ⟨_, hx, hρi x⟩⟩
    have hW : X.image ρ ∈ D := by
      refine hmin _ hX _ ?_ (hnew _ _ b hb fun x hx => ?_)
      · rw [card_image_of_injective _ (fun x y hxy => by rw [← hρi x, hxy, hρi]),
          card_insert_of_notMem hvX]
      · obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
        rw [hmem] at h4
        have h6 : x ≠ b := by
          rintro rfl; rw [hρb] at h4; exact h5 (mem_insert_of_mem h4)
        have h7 : x ≠ σ b := by
          rintro rfl; rw [hρa] at h4; exact h5 (mem_insert_of_mem h4)
        rw [hρ1 h6 h7] at h4
        refine ⟨?_, h6, h7, mem_insert_of_mem h4⟩
        by_contra h8
        push Not at h8
        rw [h3 x h8.1 h8.2] at h4
        exact h5 (mem_insert_of_mem h4)
    have h4 := hs _ hW _ hY
    have h5 : ((X.image ρ ∪ Y).erase b).erase (σ b) = ((X.image σ ∪ Y).erase b).erase (σ b) := by
      ext x
      simp only [mem_erase, mem_union, hmem, hσ.mem_image]
      refine and_congr_right fun h6 => and_congr_right fun h7 => ?_
      rw [hρ1 h7 h6]
    have h6 := card_pair (X.image ρ ∪ Y) (hne b hb).symm
    have h7 := card_pair (X.image σ ∪ Y) (hne b hb).symm
    simp only [mem_union, hmem, hσ.mem_image, hρa, hρb, hσ.invol] at h6 h7
    rw [h5] at h6
    by_cases q1 : b ∈ X <;> by_cases q2 : b ∈ Y <;> by_cases q3 : σ b ∈ X <;>
      by_cases q4 : σ b ∈ Y <;> simp [q1, q2, q3, q4] at h6 h7 ⊢ <;> omega
  -- remove one more element
  obtain ⟨b, hb⟩ := hT
  obtain ⟨z, hz, hzX, hzY, hzY'⟩ : ∃ z, (z = b ∨ z = σ b) ∧ z ∉ X ∧ z ∉ Y ∧ σ z ∈ Y := by
    rcases hcl b hb with ⟨-, h5, h6, h7⟩ | ⟨-, h5, h6, h7⟩
    · exact ⟨σ b, Or.inr rfl, h6, h7, by rwa [hσ.invol]⟩
    · exact ⟨b, Or.inl rfl, h6, h7, h5⟩
  have hzm : z ∈ Y.image σ := hσ.mem_image.2 hzY'
  have hY' : (Y.image σ).erase z ∈ D := by
    refine hmin _ hY _ ?_ (hnew _ _ b hb fun x hx => ?_)
    · rw [card_erase_add_one hzm, card_image_of_injective _ hσ.inj]
    · obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
      obtain ⟨h6, h7⟩ := mem_erase.1 h4
      rw [hσ.mem_image] at h7
      have h9 : x ≠ σ z := fun h => h5 (h ▸ hzY')
      refine ⟨?_, ?_, ?_, h7⟩
      · by_contra h8
        push Not at h8
        rw [h3 x h8.1 h8.2] at h7
        exact h5 h7
      · rcases hz with rfl | rfl
        · exact h6
        · rwa [hσ.invol] at h9
      · rcases hz with rfl | rfl
        · exact h9
        · exact h6
  have h4 := hs _ hX _ hY'
  have hzv : z ≠ v := by
    rintro rfl
    have : σ z = z := hσ.fix
    exact hzY (this ▸ hzY')
  have h5 : insert v X ∪ (Y.image σ).erase z = insert v ((X ∪ Y.image σ).erase z) := by
    ext x
    simp only [mem_union, mem_insert, mem_erase]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨fun h' => hzX (h' ▸ h), Or.inl h⟩
      · exact Or.inr ⟨h.1, Or.inr h.2⟩
    · tauto
  have h6 : (X.image σ ∪ Y).image σ = X ∪ Y.image σ := by
    rw [image_union, image_image, (funext hσ.invol : σ ∘ σ = id), image_id]
  rw [h5, card_insert_of_notMem (fun h => by
    rcases mem_union.1 (mem_erase.1 h).2 with h | h
    · exact hvX h
    · rw [hσ.mem_image, hσ.fix] at h; exact hvY h),
    card_erase_add_one (mem_union_right _ hzm), ← h6, card_image_of_injective _ hσ.inj] at h4
  exact hcon h4

variable [Fintype α]

/-- A compression that keeps the union bound. -/
lemma exists_compression {D : Finset (Finset α)} (hD : Down D) {s : ℕ}
    (hs : ∀ A ∈ D, ∀ B ∈ D, #(A ∪ B) ≤ s) (hfull : ∃ A ∈ D, ∃ B, #B < #A ∧ B ∉ D) :
    ∃ (σ : α → α) (v : α), Pairing σ v ∧ cmp σ v D ≠ D ∧
      ∀ A ∈ cmp σ v D, ∀ B ∈ cmp σ v D, #(A ∪ B) ≤ s := by
  -- a closest pair
  have hne : ((D ×ˢ univ).filter fun q : Finset α × Finset α => #q.2 + 1 = #q.1 ∧ q.2 ∉ D).Nonempty := by
    obtain ⟨A, hA, B, h1, h2⟩ := hfull
    obtain ⟨A', h3, h4⟩ := exists_subset_card_eq (s := A) (n := #B + 1) h1
    exact ⟨(A', B), by simp [hD A hA A' h3, h4, h2]⟩
  obtain ⟨⟨A, B⟩, hq, hmin'⟩ := exists_min_image _ (fun q => #(q.2 \ q.1)) hne
  simp only [mem_filter, mem_product, mem_univ, and_true] at hq
  obtain ⟨hA, hAB, hB⟩ := hq
  have hmin : ∀ U ∈ D, ∀ W, #W + 1 = #U → #(W \ U) < #(B \ A) → W ∈ D := fun U hU W h1 h2 =>
    by_contra fun h3 => absurd (hmin' (U, W) (by simp [hU, h1, h3])) (not_le.2 h2)
  have hT : (B \ A).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun h => hB (hD A hA B h)
  have hcard : #(A \ B) = #(B \ A) + 1 := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2; omega
  obtain ⟨v, hv⟩ : (A \ B).Nonempty := card_pos.1 (by omega)
  obtain ⟨hvA, hvB⟩ := mem_sdiff.1 hv
  set S := (A \ B).erase v
  set T := B \ A
  have hST : Disjoint S T := disjoint_left.2 fun x hx hx' =>
    (mem_sdiff.1 hx').2 (mem_sdiff.1 (mem_erase.1 hx).2).1
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_exchange hST (by
    have := card_erase_add_one hv; change #S + 1 = _ at this; omega)
  have hσ : Pairing σ v := ⟨s1, s4 v (by simp [S]) (by simp [T, hvA])⟩
  have hpt : pt σ v B = A := by
    ext x
    rw [hσ.mem_pt]
    split_ifs with hx
    · subst hx; simp [hvA, hvB]
    · by_cases h1 : x ∈ S
      · have h2 := mem_sdiff.1 (mem_erase.1 h1).2
        exact iff_of_true (mem_sdiff.1 (s2 x h1)).1 h2.1
      · by_cases h2 : x ∈ T
        · exact iff_of_false (mem_sdiff.1 (mem_erase.1 (s3 x h2)).2).2 (mem_sdiff.1 h2).2
        · rw [s4 x h1 h2]
          simp only [S, T, mem_erase, mem_sdiff] at h1 h2
          tauto
  have key : ∀ X ∈ cmp σ v D, ∀ Y ∈ cmp σ v D, X ∉ D → #(X ∪ Y) ≤ s := by
    intro X hX Y hY hXD
    rw [mem_cmp] at hX hY
    have hvX : v ∉ X := fun h => by rw [ite_eq_left h] at hX; exact hXD hX.1
    rw [ite_eq_right hvX] at hX
    have hX' := hX.resolve_left hXD
    have e1 : pt σ v X = insert v (X.image σ) := by rw [pt, ite_eq_right hvX]
    have hvi : ∀ {Z : Finset α}, v ∉ Z → v ∉ Z.image σ := fun h => by rwa [hσ.mem_image, hσ.fix]
    have hii : ∀ Z : Finset α, (Z.image σ).image σ = Z := fun Z => by
      rw [image_image, (funext hσ.invol : σ ∘ σ = id), image_id]
    split_ifs at hY with hvY
    · have h1 := hs _ hX' _ hY.2
      have e2 : pt σ v X ∪ pt σ v Y = (X ∪ Y).image σ := by
        ext x
        rw [mem_union, hσ.mem_pt, hσ.mem_pt, hσ.mem_image, mem_union]
        split_ifs with hx
        · subst hx; rw [hσ.fix]; simp [hvX, hvY]
        · rfl
      rwa [e2, card_image_of_injective _ hσ.inj] at h1
    · by_cases hYD : Y ∈ D
      · have := union_core hs hST hσ s2 s3 s4 hT hmin (hvi hvX) (e1 ▸ hX') hvY hYD
        rwa [hii] at this
      · have h1 := hs _ hX' _ (hY.resolve_left hYD)
        have e2 : pt σ v X ∪ pt σ v Y = insert v ((X ∪ Y).image σ) := by
          rw [e1, pt, ite_eq_right hvY, image_union]; ext x; simp only [mem_union, mem_insert]; tauto
        rw [e2, card_insert_of_notMem (hvi (by simp [hvX, hvY])),
          card_image_of_injective _ hσ.inj] at h1
        omega
  refine ⟨σ, v, hσ, fun h => hB ?_, fun X hX Y hY => ?_⟩
  · rw [← h, mem_cmp, ite_eq_right hvB, hpt]
    exact Or.inr hA
  · by_cases h1 : X ∈ D
    · by_cases h2 : Y ∈ D
      · exact hs X h1 Y h2
      · rw [union_comm]; exact key Y hY X hX h2
    · exact key X hX Y hY h1

/-- **Reduction to full downsets.** -/
theorem exists_full {k s m : ℕ} : ∀ {D : Finset (Finset α)}, Down D →
    (∀ A ∈ D, ∀ B ∈ D, #(A ∪ B) ≤ s) → (∃ F ⊆ D, KSperner k F ∧ m ≤ #F) →
    ∃ D' : Finset (Finset α), Down D' ∧ (∀ A ∈ D', ∀ B ∈ D', #(A ∪ B) ≤ s) ∧
      (∀ A ∈ D', ∀ B, #B < #A → B ∈ D') ∧ ∃ F ⊆ D', KSperner k F ∧ m ≤ #F := by
  intro D
  induction hN : ∑ X ∈ D, #X using Nat.strong_induction_on generalizing D with
  | _ N ih =>
    intro hD hs hF
    by_cases hfull : ∃ A ∈ D, ∃ B, #B < #A ∧ B ∉ D
    · obtain ⟨σ, v, h1, h2, h3⟩ := exists_compression hD hs hfull
      exact ih _ (hN ▸ h1.sum_cmp h2) rfl (h1.down_cmp hD) h3 (h1.exists_kSperner hD hF)
    · push Not at hfull
      exact ⟨D, hD, hs, hfull, hF⟩

end DeepIntersectingShadows
