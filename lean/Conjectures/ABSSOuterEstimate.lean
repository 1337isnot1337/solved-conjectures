import Conjectures.ABSSResult

/-! The balanced consequence when the same degree threshold applies to both graphs. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open SimpleGraph Real Filter Equiv

theorem balanced : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F H : SimpleGraph (Fin n), F.CliqueFree 3 →
    (F.maxDegree:ℝ) ≤ c*sqrt (n*log n) → (H.maxDegree:ℝ) ≤ c*sqrt (n*log n) →
    ∃ f : Perm (Fin n), ∀ ⦃x y⦄, F.Adj x y → ¬ H.Adj (f x) (f y) := by
  obtain ⟨C,pc,applyAt⟩ := packing
  let c := sqrt (1/(2*C))
  have pos : 0 < c := by unfold c; positivity
  have norm : 2*C*c^2 = 1 := by
    rw [show c^2 = 1/(2*C) from Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨c,pos,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*C))] with n hn ln
  change 2*C ≤ log (n:ℝ) at ln
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have lp := log_nonneg np
  let t := c*sqrt (n*log n)
  let d := ⌊t⌋₊
  have tp : 0 ≤ t := by unfold t; positivity
  have eq : 2*C*t^2 = n*log n := by
    unfold t
    rw [mul_pow,← mul_assoc,norm,one_mul,Real.sq_sqrt (by positivity)]
  have floor := Nat.floor_le tp
  have lt : t < (d:ℝ)+1 := Nat.lt_floor_add_one t
  have large : (n:ℝ) ≤ t^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_left ln (by positivity)
  have one : 1 ≤ d := Nat.le_floor (by norm_num; nlinarith)
  have big : log (n:ℝ) ≤ 2*log (2+(d:ℝ)) := by
    have h := log_le_log (show 0 < (n:ℝ) by positivity)
      (show (n:ℝ) ≤ (2+(d:ℝ))^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using h
  intro F H tri a b
  apply applyAt F H d d one one (Nat.le_floor a) (Nat.le_floor b) tri
  rw [min_self,Fintype.card_fin,div_le_iff₀ (Outer.logpos (by exact_mod_cast one))]
  have small : (d:ℝ)^2 ≤ t^2 := by gcongr
  linarith only [eq,mul_le_mul_of_nonneg_left big (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left small pc.le]

end
end ABSS
