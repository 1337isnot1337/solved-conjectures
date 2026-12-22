import Conjectures.FourierIterClasses
import Conjectures.FourierIterCosts
import Conjectures.FourierIterInduct
import Conjectures.FourierGainResult

/-! One subspace for all answers. At each step the chosen answer is used
only to find a subspace of the current quotient. -/

namespace FourierDim.Iter
open Filter Finset Module Real
open scoped Classical

theorem dimension_of_projection :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (S : Finset G),
    (∀ A : Submodule (ZMod 2) G, ∃ g : (G ⧸ A) → ℝ,
      (∀ t, t ≠ 0 → ∑ x, g x * g (x+t) = 0) ∧
      Pairs.support g ⊆ S.image A.mkQ ∧
      (S.image A.mkQ).card^2 ≤ S.card * (Pairs.support g).card) →
    (finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set G)):ℝ) ≤ C*sqrt S.card := by
  obtain ⟨N,large⟩ := eventually_atTop.1 gain
  refine ⟨(N:ℝ)+1+2001, by positivity, ?_⟩
  intro G _ _ _ _ S project
  by_cases hs : S.card = 0
  · exact (Nat.cast_le.mpr (finrank_span_finset_le_card S)).trans (by rw [hs]; simp)
  have ps := Nat.pos_of_ne_zero hs
  refine iterate (classes S) (fun A => finrank (ZMod 2) A) (sqrt S.card) ((N:ℝ)+1) _
    (by positivity) (by simp) ?_ ?_ ⊥ (by simp)
  · intro A
    exact_mod_cast span_le S A
  intro A above
  obtain ⟨g,corr,sub,size⟩ := project A
  have scale := rate (N := N) ps above size
  obtain ⟨D,drop⟩ := large _ scale.1 g (Pairs.support g) rfl rfl corr
  refine ⟨lift A D, ?_, ?_⟩
  · rw [rank_lift]
    exact Nat.le_add_right _ _
  · rw [rank_lift,Nat.cast_add,add_sub_cancel_left]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right scale.2 (Nat.cast_nonneg _))
      (drop.trans_le (class_loss sub D))

end FourierDim.Iter
