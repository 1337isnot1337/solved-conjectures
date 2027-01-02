import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Counting pairs of witnesses with a common site
-/

open Finset

namespace Erdos104UnitCircles

variable {ι α : Type*} [DecidableEq α]

/-- Remove from a finite set the large subsets with a given property. Each of them carries few witnesses. -/
lemma exists_pruned (T : Finset ι) (p : ι → α) (On : Finset α → Prop) {h B : ℝ} (hh : 0 ≤ h)
    (P : Finset α) (hP : ∀ A ⊆ P, On A → (#{c ∈ T | p c ∈ A} : ℝ) ≤ B) :
    ∃ P₀ ⊆ P, (∀ A ⊆ P₀, On A → (#A : ℝ) ≤ h) ∧
      ((#{c ∈ T | p c ∈ P} : ℝ) - #{c ∈ T | p c ∈ P₀}) * h ≤ ((#P : ℝ) - #P₀) * B := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    by_cases hcon : ∀ A ⊆ P, On A → (#A : ℝ) ≤ h
    · exact ⟨P, Finset.Subset.refl _, hcon, by simp⟩
    push Not at hcon
    obtain ⟨A, hAP, hA, hAh⟩ := hcon
    have hA0 : A.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast hh.trans_lt hAh
    obtain ⟨P₀, h1, h2, h3⟩ := ih (P \ A) (Finset.sdiff_ssubset hAP hA0) fun A' hA' =>
      hP A' (hA'.trans Finset.sdiff_subset)
    refine ⟨P₀, h1.trans Finset.sdiff_subset, h2, ?_⟩
    have h4 : (#(P \ A) : ℝ) = #P - #A := by
      rw [Finset.card_sdiff_of_subset hAP, Nat.cast_sub (Finset.card_le_card hAP)]
    have h5 : (#{c ∈ T | p c ∈ P} : ℝ) ≤ #{c ∈ T | p c ∈ P \ A} + #{c ∈ T | p c ∈ A} := by
      rw [← Nat.cast_add, Nat.cast_le]
      refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
      by_cases hcA : p c ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc1, hcA⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc1, Finset.mem_sdiff.mpr ⟨hc2, hcA⟩⟩)
    have h6 := hP A hAP hA
    rw [h4] at h3
    have h7 : (#{c ∈ T | p c ∈ A} : ℝ) * h ≤ #A * B := by
      rw [mul_comm]; exact mul_le_mul hAh.le h6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h5 hh]

/-- The number of pairs of witnesses with a common first site. -/
lemma sq_card_le {T : Finset ι} {r s p : ι → α} {R P : Finset α} (hr : ∀ c ∈ T, r c ∈ R) (hp : ∀ c ∈ T, p c ∈ P)
    (h₁ : ∀ a b, #{c ∈ T | r c = a ∧ p c = b} ≤ 2) (h₂ : ∀ a b, #{c ∈ T | s c = a ∧ p c = b} ≤ 2)
    (bad : α → α → Prop) {h : ℝ}
    (hbad : ∀ c ∈ T, ∀ A ⊆ P, (∀ b ∈ A, bad (p c) b) → (#A : ℝ) ≤ h) (J : Finset ((α × α) × (α × α)))
    (hJ : ∀ c ∈ T, ∀ c' ∈ T, r c = r c' → ¬ bad (p c) (p c') → ((s c, s c'), (p c, p c')) ∈ J) :
    (#T : ℝ) ^ 2 ≤ #R * (2 * h * #T + 4 * #J) := by
  classical
  have h0 : (#T : ℝ) ^ 2 ≤ #R * ∑ a ∈ R, (#{c ∈ T | r c = a} : ℝ) ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hr]
    push_cast
    exact sq_sum_le_card_mul_sum_sq
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have e1 : ∑ a ∈ R, (#{c ∈ T | r c = a} : ℝ) ^ 2 = #{x ∈ T ×ˢ T | r x.1 = r x.2} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => r x.1) (t := R) fun x hx =>
      hr _ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, ← Nat.cast_mul, ← Finset.card_product]
    congr 2
    ext ⟨c, c'⟩
    simp only [Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4.symm.trans h2⟩
  rw [e1]
  have hsplit := Finset.card_filter_add_card_filter_not (s := {x ∈ T ×ˢ T | r x.1 = r x.2}) fun x => bad (p x.1) (p x.2)
  have hX : (#{x ∈ {x ∈ T ×ˢ T | r x.1 = r x.2} | bad (p x.1) (p x.2)} : ℝ) ≤ 2 * h * #T := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := T) fun x hx =>
      (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1]
    push_cast
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
    have h3 := hbad c hc {b ∈ P | bad (p c) b} (Finset.filter_subset _ _) fun b hb => (Finset.mem_filter.mp hb).2
    have h4 : #{x ∈ {x ∈ {x ∈ T ×ˢ T | r x.1 = r x.2} | bad (p x.1) (p x.2)} | x.1 = c} ≤ 2 * #{b ∈ P | bad (p c) b} := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => p x.2) (fun x hx => ?_) 2 fun b _ => ?_
      · simp only [Finset.mem_filter, Finset.mem_product] at hx
        obtain ⟨⟨⟨⟨-, h5⟩, -⟩, h6⟩, h7⟩ := hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp _ h5, h7 ▸ h6⟩)
      · refine le_trans (Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy hxy => ?_) (h₁ (r c) b)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
          obtain ⟨⟨⟨⟨⟨-, h5⟩, h8⟩, h6⟩, h7⟩, h9⟩ := hx
          exact ⟨h5, by rw [← h8, h7], h9⟩
        · simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
          exact Prod.ext (hx.1.2.trans hy.1.2.symm) hxy
    have h5 : (#{x ∈ {x ∈ {x ∈ T ×ˢ T | r x.1 = r x.2} | bad (p x.1) (p x.2)} | x.1 = c} : ℝ)
        ≤ 2 * #{b ∈ P | bad (p c) b} := by exact_mod_cast h4
    linarith
  have hY : #{x ∈ {x ∈ T ×ˢ T | r x.1 = r x.2} | ¬ bad (p x.1) (p x.2)} ≤ 4 * #J := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun x => ((s x.1, s x.2), (p x.1, p x.2))) (fun x hx => ?_) 4 fun b _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_product] at hx
      exact Finset.mem_coe.mpr (hJ _ hx.1.1.1 _ hx.1.1.2 hx.1.2 hx.2)
    · refine (Finset.card_le_card (t := {c ∈ T | s c = b.1.1 ∧ p c = b.2.1} ×ˢ {c ∈ T | s c = b.1.2 ∧ p c = b.2.2})
        fun x hx => ?_).trans ?_
      · simp only [Finset.mem_filter, Finset.mem_product] at hx
        obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h3⟩ := hx
        rw [← h3]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl, rfl⟩, Finset.mem_filter.mpr ⟨h2, rfl, rfl⟩⟩
      · rw [Finset.card_product]; exact Nat.mul_le_mul (h₂ _ _) (h₂ _ _)
  have hY' : (#{x ∈ {x ∈ T ×ˢ T | r x.1 = r x.2} | ¬ bad (p x.1) (p x.2)} : ℝ) ≤ 4 * #J := by exact_mod_cast hY
  rw [← hsplit, Nat.cast_add]
  linarith

end Erdos104UnitCircles
