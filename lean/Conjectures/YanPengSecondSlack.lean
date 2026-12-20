import Conjectures.YanPengSparsePerfection.Extraction

/-! Rescaling the collision estimate at order t−1. The constant term
absorbs the change from (t−1)² to t². -/

namespace YanPengSparsePerfection

open Finset

private theorem rescale {t b D R S : ℝ} (ht : 2 ≤ t) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (bound : (t-1)^2*R + b*(t-1)^2*S ≤ b*(t-1) + D) :
    t^2*R + b*t^2*S ≤ b*t + (2*b+4*D) := by
  have pos : 0 < (t-1)^2 := sq_pos_of_pos (by linarith)
  apply le_of_mul_le_mul_left _ pos
  have a : t^2 ≤ 4*(t-1)^2 := by nlinarith
  have c : t^2*(t-1) ≤ (t+2)*(t-1)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg t),
    mul_le_mul_of_nonneg_left c hb, mul_le_mul_of_nonneg_left a hD]

theorem slack_bounds {V : Type} [Fintype V] [DecidableEq V]
    {r t : ℕ} (hr : 3 ≤ r) (ht : r+3 ≤ t) {G : Finset (Finset V)}
    (hG : IsUniform r G) {x : V → ℝ} (hx : x ∈ simplex V)
    (hlink : ∀ i, 0 < x i → dval r (t-2) ≤ link r G i x) :
    let b := (r:ℝ)*(r-1)/2
    let D := 2*b + 4*(r:ℝ)^4*b^2
    (t:ℝ)*(1-dval r (t-2)) ≤ 2*b ∧
    (t:ℝ)^2*((r.factorial:ℝ)*missW r G x) + b*t^2*∑ i, x i^2 ≤ b*t+(2*b+4*D) := by
  have links : ∀ i, 0 < x i → dval r (t-1-1) ≤ link r G i x := hlink
  obtain ⟨_,coef,bound⟩ := analytic_bounds (t:=t-1) hr (by omega) hG hx links
  rw [Nat.cast_sub (by omega),Nat.cast_one] at coef bound
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast (by omega : 4 ≤ t)
  have hb : 0 ≤ (r:ℝ)*(r-1)/2 := by nlinarith
  dsimp only
  constructor
  · have le := dval_le_one (r:=r) (by omega : 0 < t-1-1)
    rw [show t-1-1 = t-2 by omega] at coef le
    nlinarith only [coef,mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr le)]
  exact rescale (by linarith) hb (by positivity) bound

end YanPengSparsePerfection
