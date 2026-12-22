import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The weight attached to an interval

`wt r a` is minus one for distances `a ≤ r` from the center. At distance
`r+h` with `h ≥ 2` it is the weight used in the written proof. Between them
the value is immaterial, and we interpolate linearly.
-/

namespace KMM

noncomputable def wt (r a : ℝ) : ℝ :=
  2*max (a-r) 0-1+max (max (a-r) 0*(max (a-r) 0-2)) 0/(r+1)

@[fun_prop] theorem wt_continuous (r : ℝ) : Continuous (wt r) := by unfold wt; fun_prop

theorem wt_inside {r a : ℝ} (h : a ≤ r) : wt r a = -1 := by
  simp [wt, max_eq_right (sub_nonpos.mpr h)]

theorem wt_outside {r a : ℝ} (h : r+2 ≤ a) :
    wt r a = 2*(a-r)-1+(a-r)*(a-r-2)/(r+1) := by
  have h₀ : 0 ≤ a-r := by linarith
  have h₁ : 0 ≤ (a-r)*(a-r-2) := mul_nonneg h₀ (by linarith)
  simp only [wt, max_eq_left h₀, max_eq_left h₁]

theorem wt_ge_three {r a : ℝ} (hr : 0 ≤ r) (h : r+2 ≤ a) : 3 ≤ wt r a := by
  rw [wt_outside h]
  have : 0 ≤ (a-r)*(a-r-2)/(r+1) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem wt_ge {r a : ℝ} (hr : 0 ≤ r) : -1 ≤ wt r a := by
  unfold wt
  have h₁ : 0 ≤ max (a-r) 0 := le_max_right _ _
  have h₂ : 0 ≤ max (max (a-r) 0*(max (a-r) 0-2)) 0/(r+1) :=
    div_nonneg (le_max_right _ _) (by linarith)
  linarith

/-- The distance is bounded by the half-integer radius plus half the weight. -/
theorem le_wt {r a : ℝ} (hr : 0 ≤ r) : a ≤ r+1/2+wt r a/2 := by
  unfold wt
  have h₁ : a-r ≤ max (a-r) 0 := le_max_left _ _
  have h₂ : 0 ≤ max (max (a-r) 0*(max (a-r) 0-2)) 0/(r+1) :=
    div_nonneg (le_max_right _ _) (by linarith)
  linarith

/-- The scalar comparison behind the weighted estimate. -/
theorem wt_key {r s : ℝ} (hr : 0 ≤ r) (hs : |s| ≤ r ∨ r+2 ≤ |s|) :
    (3/4+(3+2*r)/4 * wt r |s|) * (2*r+1+wt r |s|) ≤ wt r |s| * s^2 := by
  rw [← sq_abs s]
  rcases hs with hs | hs
  · rw [wt_inside hs]
    nlinarith [abs_nonneg s]
  · rw [wt_outside hs]
    obtain ⟨t, ht⟩ : ∃ t, |s| = r+t := ⟨|s|-r, by ring⟩
    have ht2 : 2 ≤ t := by linarith
    rw [ht]
    have hr1 : r+1 ≠ 0 := by linarith
    have e : (2*(r+t-r)-1+(r+t-r)*(r+t-r-2)/(r+1))*(r+t)^2-
        (3/4+(3+2*r)/4*(2*(r+t-r)-1+(r+t-r)*(r+t-r-2)/(r+1)))*
          (2*r+1+(2*(r+t-r)-1+(r+t-r)*(r+t-r-2)/(r+1))) =
        t*(t-2)*(t+2*r)*(2*r+1)*(t+2*r+2)/(4*(r+1)^2) := by
      field_simp; ring
    have : 0 ≤ t*(t-2)*(t+2*r)*(2*r+1)*(t+2*r+2)/(4*(r+1)^2) := by
      have : 0 ≤ t-2 := by linarith
      positivity
    linarith

/-- The reciprocal weights telescope. -/
theorem inv_wt_le {r a : ℝ} (hr : 0 ≤ r) (h : r+2 ≤ a) :
    (wt r a)⁻¹ ≤ 1/2*((a-r-1)⁻¹-(a+r+1)⁻¹) := by
  obtain ⟨t, rfl⟩ : ∃ t, a = r+t := ⟨a-r, by ring⟩
  have ht : 2 ≤ t := by linarith
  have h₁ : 0 < r+t-r-1 := by linarith
  have h₂ : 0 < r+t+r+1 := by linarith
  have h₃ := wt_ge_three hr h
  have e : wt r (r+t) = ((t-1)*(t+2*r+1)+r)/(r+1) := by
    rw [wt_outside h]; field_simp; ring
  have e₂ : 1/2*((r+t-r-1)⁻¹-(r+t+r+1)⁻¹) = (r+1)/((r+t-r-1)*(r+t+r+1)) := by
    field_simp; ring
  rw [e, e₂, inv_div]
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  nlinarith

end KMM
