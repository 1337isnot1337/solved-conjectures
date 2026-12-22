import Conjectures.FourierDepthCost

/-! The induction changes the frequency space at every recursive call.
Different assignments on the queried space may have different support
sizes, all bounded by the same projected cardinality. -/

namespace FourierDim.Depth
open Finset Module Project
open scoped Classical
noncomputable section

def Feasible (c : ℝ) (s : ℕ) :=
  ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
  (f : G → ℝ), (Pairs.support f).card = s →
  (∀ t, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
  ∃ T : Tree G, (T.depth:ℝ) ≤ c*(s:ℝ)^(0.49975:ℝ) ∧ Computes T (eval f)

theorem short {s : ℕ} {c : ℝ} (hc : 0 ≤ c) (small : (s:ℝ) ≤ c) : Feasible c s := by
  intro G _ _ _ _ f hs _
  obtain ⟨T,bound,ok⟩ := terminal f
  rw [hs] at bound
  refine ⟨T,bound.trans ?_,ok⟩
  rcases Nat.eq_zero_or_pos s with h|h
  · rw [h,Nat.cast_zero]; positivity
  have one : 1 ≤ (s:ℝ) := by exact_mod_cast h
  exact small.trans (le_mul_of_one_le_right hc (Real.one_le_rpow one (by norm_num)))

theorem reduce {c : ℝ} (hc : 3 ≤ c) {s : ℕ}
    (ih : ∀ j < s, Feasible c j)
    {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ)
    (corr : ∀ t, t ≠ 0 → ∑ x, f x * f (x+t) = 0)
    (D : Submodule (ZMod 2) G)
    (pay : (s:ℝ)^(0.50025:ℝ) * finrank (ZMod 2) D <
      (s:ℝ) - ((Pairs.support f).image D.mkQ).card) :
    ∃ T : Tree G, (T.depth:ℝ) ≤ c*(s:ℝ)^(0.49975:ℝ) ∧ Computes T (eval f) := by
  let m := ((Pairs.support f).image D.mkQ).card
  have drop : (m:ℝ) < s := sub_pos.mp (lt_of_le_of_lt (by positivity) pay)
  have h0 : 0 ≤ c := by linarith
  have sub (x : Input G) : ∃ T : Tree (G ⧸ D),
      (T.depth:ℝ) ≤ c*(m:ℝ)^(0.49975:ℝ) ∧ Computes T (eval (restrict D f x)) := by
    have bound := card_le_card (restrict_support D f x)
    obtain ⟨T,size,ok⟩ := ih _ (lt_of_le_of_lt bound (Nat.cast_lt.mp drop))
        (restrict D f x) rfl (restrict_corr corr D x)
    exact ⟨T,size.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr bound) (by norm_num)) h0),ok⟩
  obtain ⟨U,size,ok⟩ := query_subspace D f (c:=c*(m:ℝ)^(0.49975:ℝ)) (by positivity) sub
  exact ⟨U,size.trans (price ((Nat.cast_nonneg m).trans_lt drop) (Nat.cast_nonneg m) drop.le hc pay),ok⟩

end
end FourierDim.Depth
