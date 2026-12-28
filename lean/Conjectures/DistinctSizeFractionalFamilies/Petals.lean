import Conjectures.DistinctSizeFractionalFamilies.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Ring

/-!
# Cores and petals of the sets that are not exceptional (Lemma 1)
-/

namespace DistinctSizeFractionalFamilies

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `A` is normal in `F` if some larger member of `F` meets `A` in `θ |A|` points. -/
def IsNormal (θ : ℚ) (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∃ B ∈ F, A.card < B.card ∧ ((A ∩ B).card : ℚ) = θ * A.card

omit [DecidableEq α] [Fintype α] in
theorem ne_of_card_lt {A B : Finset α} (h : A.card < B.card) : A ≠ B :=
  fun e => by rw [e] at h; exact lt_irrefl _ h

/-- A member that is not normal is exceptional. -/
theorem isExceptional_of_not_isNormal {θ : ℚ} {F : Finset (Finset α)}
    (hF : IsClosedIntersecting θ 3 F) (hd : DistinctSizes F) {A : Finset α} (hA : A ∈ F)
    (hn : ¬ IsNormal θ F A) : IsExceptional θ F A := by
  intro B hB hBA hle
  have hlt : A.card < B.card := lt_of_le_of_ne hle fun e => hBA (hd A hA B hB e).symm
  rcases hF.pair (by norm_num) hA hB (ne_of_card_lt hlt) with h | h
  · exact absurd ⟨B, hB, hlt, h⟩ hn
  · exact h

section
variable {θ : ℚ} {F : Finset (Finset α)}

theorem pair_bounds (hθ : 0 < θ) (hF : IsClosedIntersecting θ 3 F) {A B : Finset α} (hA : A ∈ F)
    (hB : B ∈ F) (hAB : A.card < B.card) :
    θ * A.card ≤ (A ∩ B).card ∧ ((A ∩ B).card : ℚ) ≤ θ * B.card := by
  have h1 : θ * (A.card : ℚ) < θ * B.card :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hAB) hθ
  rcases hF.pair (by norm_num) hA hB (ne_of_card_lt hAB) with h | h
  · exact ⟨h.ge, h.le.trans h1.le⟩
  · exact ⟨h1.le.trans h.ge, h.le⟩

/-- The triple part of (3.1). -/
theorem triple_values (hθ : 0 < θ) (hF : IsClosedIntersecting θ 3 F) {A B D : Finset α}
    (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F) (hAB : A.card < B.card) (hBD : B.card < D.card) :
    (((A ∩ B) ∩ D).card : ℚ) = θ * A.card ∨ (((A ∩ B) ∩ D).card : ℚ) = θ * B.card := by
  rcases hF.triple le_rfl hA hB hD (ne_of_card_lt hAB) (ne_of_card_lt (hAB.trans hBD))
    (ne_of_card_lt hBD) with h | h | h
  · left; rw [inter_assoc]; exact h
  · right; rw [inter_assoc]; exact h
  · exfalso
    have h1 : θ * (B.card : ℚ) < θ * D.card :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hBD) hθ
    have h2 := (pair_bounds hθ hF hA hB hAB).2
    have h3 : (((A ∩ B) ∩ D).card : ℚ) ≤ (A ∩ B).card := by
      exact_mod_cast card_le_card inter_subset_left
    rw [inter_assoc] at h3
    linarith

theorem triple_ge (hθ : 0 < θ) (hF : IsClosedIntersecting θ 3 F) {A B D : Finset α}
    (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F) (hAB : A.card < B.card) (hBD : B.card < D.card) :
    θ * A.card ≤ (((A ∩ B) ∩ D).card : ℚ) := by
  have h1 : θ * (A.card : ℚ) < θ * B.card :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hAB) hθ
  rcases triple_values hθ hF hA hB hD hAB hBD with h | h
  · exact h.ge
  · exact h1.le.trans h.ge

/-- The core of a normal set. -/
theorem exists_core (hθ : 0 < θ) (hF : IsClosedIntersecting θ 3 F) (hd : DistinctSizes F)
    {A : Finset α} (hA : A ∈ F) (hn : IsNormal θ F A) :
    ∃ C ⊆ A, (C.card : ℚ) = θ * A.card ∧ (∀ B ∈ F, A.card < B.card → C ⊆ B) ∧
      ∀ B ∈ F, A.card < B.card → ((A ∩ B).card : ℚ) = θ * A.card → A ∩ B = C := by
  obtain ⟨L, hL, hAL, hc⟩ := hn
  have key : ∀ B ∈ F, A.card < B.card → A ∩ L ⊆ B := by
    intro B hB hAB
    rcases eq_or_ne B L with rfl | hBL
    · exact inter_subset_right
    have hge : θ * A.card ≤ (((A ∩ L) ∩ B).card : ℚ) := by
      rcases lt_trichotomy B.card L.card with h | h | h
      · have := triple_ge hθ hF hA hB hL hAB h
        rwa [inter_right_comm] at this
      · exact absurd (hd B hB L hL h) hBL
      · exact triple_ge hθ hF hA hL hB hAL h
    have h2 : (A ∩ L) ∩ B = A ∩ L := by
      apply eq_of_subset_of_card_le inter_subset_left
      rw [← hc] at hge
      exact_mod_cast hge
    exact inter_eq_left.1 h2
  refine ⟨A ∩ L, inter_subset_left, hc, key, ?_⟩
  intro B hB hAB h
  symm
  apply eq_of_subset_of_card_le (subset_inter inter_subset_left (key B hB hAB))
  have : ((A ∩ B).card : ℚ) = (A ∩ L).card := h.trans hc.symm
  exact_mod_cast this.le

/-- **Lemma 1.** The petals `P A = A \ C A` of the normal members. -/
theorem exists_petals (hθ : 0 < θ) (hF : IsClosedIntersecting θ 3 F) (hd : DistinctSizes F) :
    ∃ P : Finset α → Finset α,
      (∀ A ∈ F, IsNormal θ F A → P A ⊆ A ∧ ((P A).card : ℚ) = (1 - θ) * A.card) ∧
      (∀ A ∈ F, ∀ B ∈ F, IsNormal θ F A → IsNormal θ F B → A.card < B.card →
        (P A ∩ P B).Nonempty → ((P A ∩ P B).card : ℚ) = θ * (B.card - A.card)) ∧
      (∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, IsNormal θ F A → IsNormal θ F B → IsNormal θ F D →
        A.card < B.card → B.card < D.card →
        ((P A ∩ P B) ∩ P D).Nonempty → P A ∩ P B ⊆ P D) := by
  classical
  have hcore : ∀ A : Finset α, ∃ C, A ∈ F → IsNormal θ F A →
      C ⊆ A ∧ (C.card : ℚ) = θ * A.card ∧ (∀ B ∈ F, A.card < B.card → C ⊆ B) ∧
      ∀ B ∈ F, A.card < B.card → ((A ∩ B).card : ℚ) = θ * A.card → A ∩ B = C := by
    intro A
    by_cases h : A ∈ F ∧ IsNormal θ F A
    · obtain ⟨C, h1, h2⟩ := exists_core hθ hF hd h.1 h.2
      exact ⟨C, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C hC using hcore
  -- `Q = (A \ C A) ∩ B`
  have hQ : ∀ A ∈ F, IsNormal θ F A → ∀ B ∈ F, A.card < B.card →
      ((A \ C A) ∩ B).Nonempty → (((A \ C A) ∩ B).card : ℚ) = θ * (B.card - A.card) := by
    intro A hA hAn B hB hAB hne
    obtain ⟨h1, h2, h3, h4⟩ := hC A hA hAn
    have hs : C A ⊆ A ∩ B := subset_inter h1 (h3 B hB hAB)
    have heq : (A \ C A) ∩ B = (A ∩ B) \ C A := by
      ext x; simp only [mem_inter, mem_sdiff]; tauto
    rcases hF.pair (by norm_num) hA hB (ne_of_card_lt hAB) with h | h
    · rw [heq, h4 B hB hAB h, sdiff_self] at hne
      exact absurd hne (by simp)
    · rw [heq, cast_card_sdiff hs, h, h2]; ring
  have hQ2 : ∀ A ∈ F, IsNormal θ F A → ∀ B ∈ F, A.card < B.card → ∀ D ∈ F, B.card < D.card →
      (((A \ C A) ∩ B) ∩ D).Nonempty → (A \ C A) ∩ B ⊆ D := by
    intro A hA hAn B hB hAB D hD hBD hne
    obtain ⟨h1, h2, h3, h4⟩ := hC A hA hAn
    have hs : C A ⊆ (A ∩ B) ∩ D :=
      subset_inter (subset_inter h1 (h3 B hB hAB)) (h3 D hD (hAB.trans hBD))
    rcases triple_values hθ hF hA hB hD hAB hBD with h | h
    · exfalso
      have : C A = (A ∩ B) ∩ D := by
        apply eq_of_subset_of_card_le hs
        have := h.trans h2.symm
        exact_mod_cast this.le
      obtain ⟨x, hx⟩ := hne
      simp only [mem_inter, mem_sdiff] at hx
      apply hx.1.1.2
      rw [this]; simp only [mem_inter]; tauto
    · have h5 : (A ∩ B) ∩ D = A ∩ B := by
        apply eq_of_subset_of_card_le inter_subset_left
        have h6 := (pair_bounds hθ hF hA hB hAB).2
        rw [← h] at h6
        exact_mod_cast h6
      have h7 := inter_eq_left.1 h5
      exact (inter_subset_inter_right sdiff_subset).trans h7
  have hPP : ∀ A ∈ F, IsNormal θ F A → ∀ B ∈ F, IsNormal θ F B → A.card < B.card →
      ((A \ C A) ∩ (B \ C B)).Nonempty → (A \ C A) ∩ (B \ C B) = (A \ C A) ∩ B := by
    intro A hA hAn B hB hBn hAB hne
    obtain ⟨h1, h2, h3, h4⟩ := hC B hB hBn
    obtain ⟨L, hL, hBL, hc⟩ := hBn
    have h5 := h4 L hL hBL hc
    apply subset_antisymm (inter_subset_inter_left sdiff_subset)
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    refine mem_inter.2 ⟨hx1, mem_sdiff.2 ⟨hx2, fun hxC => ?_⟩⟩
    have hxL := h3 L hL hBL hxC
    have h6 := hQ2 A hA hAn B hB hAB L hL hBL ⟨x, mem_inter.2 ⟨hx, hxL⟩⟩
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    obtain ⟨hy3, hy4⟩ := mem_sdiff.1 hy2
    apply hy4
    rw [← h5]
    exact mem_inter.2 ⟨hy3, h6 (mem_inter.2 ⟨hy1, hy3⟩)⟩
  refine ⟨fun A => A \ C A, ?_, ?_, ?_⟩
  · intro A hA hAn
    obtain ⟨h1, h2, -, -⟩ := hC A hA hAn
    refine ⟨sdiff_subset, ?_⟩
    simp only
    rw [cast_card_sdiff h1, h2]; ring
  · intro A hA B hB hAn hBn hAB hne
    simp only at hne ⊢
    have e := hPP A hA hAn B hB hBn hAB hne
    rw [e] at hne ⊢
    exact hQ A hA hAn B hB hAB hne
  · intro A hA B hB D hD hAn hBn hDn hAB hBD hne
    simp only at hne ⊢
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hy1, hyD⟩ := mem_inter.1 hy
    obtain ⟨hyA, hyB⟩ := mem_inter.1 hy1
    have hAD := hPP A hA hAn D hD hDn (hAB.trans hBD) ⟨y, mem_inter.2 ⟨hyA, hyD⟩⟩
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_inter.1 hx
    have hxD : x ∈ D := hQ2 A hA hAn B hB hAB D hD hBD
      ⟨y, mem_inter.2 ⟨mem_inter.2 ⟨hyA, (mem_sdiff.1 hyB).1⟩, (mem_sdiff.1 hyD).1⟩⟩
      (mem_inter.2 ⟨hxA, (mem_sdiff.1 hxB).1⟩)
    have : x ∈ (A \ C A) ∩ (D \ C D) := by rw [hAD]; exact mem_inter.2 ⟨hxA, hxD⟩
    exact (mem_inter.1 this).2

end

/-- Petals indexed by the sizes of their sets: a finite set `I` of positive integers and sets
`P i`, `i ∈ I`, with the properties of Lemma 1. -/
structure PetalSystem (θ : ℝ) (I : Finset ℕ) (P : ℕ → Finset α) : Prop where
  pos : ∀ i ∈ I, 0 < i
  card : ∀ i ∈ I, ((P i).card : ℝ) = (1 - θ) * i
  pair : ∀ i ∈ I, ∀ j ∈ I, i < j → (P i ∩ P j).Nonempty →
    ((P i ∩ P j).card : ℝ) = θ * ((j : ℝ) - i)
  triple : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i < j → j < k → ∀ y, y ∈ P i → y ∈ P j → y ∈ P k →
    P i ∩ P j ⊆ P k

open Classical in
/-- The normal members of a closed family give a petal system on their sizes. -/
theorem exists_petalSystem {θ : ℚ} {F : Finset (Finset α)} (hθ : 0 < θ)
    (hF : IsClosedIntersecting θ 3 F) (hd : DistinctSizes F) (h0 : ∅ ∉ F) :
    ∃ P : ℕ → Finset α, PetalSystem (θ : ℝ) ((F.filter (IsNormal θ F)).image card) P := by
  obtain ⟨P, h1, h2, h3⟩ := exists_petals hθ hF hd
  have hinv : ∀ i : ℕ, ∃ A : Finset α, i ∈ (F.filter (IsNormal θ F)).image card →
      A ∈ F ∧ IsNormal θ F A ∧ A.card = i := by
    intro i
    by_cases h : i ∈ (F.filter (IsNormal θ F)).image card
    · obtain ⟨A, hA, hc⟩ := mem_image.1 h
      obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
      exact ⟨A, fun _ => ⟨hA1, hA2, hc⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using hinv
  refine ⟨fun i => P (S i), ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, b, c⟩ := hS i hi
    rw [← c, card_pos]
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at a
    exact h0 a
  · intro i hi
    obtain ⟨a, b, c⟩ := hS i hi
    have := (h1 _ a b).2
    rw [c] at this
    exact_mod_cast this
  · intro i hi j hj hij hne
    obtain ⟨a, b, c⟩ := hS i hi
    obtain ⟨a', b', c'⟩ := hS j hj
    have := h2 _ a _ a' b b' (by omega) hne
    rw [c, c'] at this
    exact_mod_cast this
  · intro i hi j hj k hk hij hjk y hy1 hy2 hy3
    obtain ⟨a, b, c⟩ := hS i hi
    obtain ⟨a', b', c'⟩ := hS j hj
    obtain ⟨a'', b'', c''⟩ := hS k hk
    exact h3 _ a _ a' _ a'' b b' b'' (by omega) (by omega)
      ⟨y, mem_inter.2 ⟨mem_inter.2 ⟨hy1, hy2⟩, hy3⟩⟩

end DistinctSizeFractionalFamilies
