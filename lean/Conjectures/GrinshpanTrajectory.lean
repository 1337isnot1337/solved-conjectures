import Conjectures.GrinshpanDifferential

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {R : ℝ → ℕ → ℂ} {T : ℝ → ℕ → ℝ} {x : ℝ}

open MeasureTheory Filter
open scoped Topology

/-- The time-dependent data needed for the energy argument. The differential
equations and local inequalities are needed only almost everywhere. -/
structure Trajectory (a : Parameters) (m : ℕ) (R : ℝ → ℕ → ℂ)
    (T : ℝ → ℕ → ℝ) : Prop where
  ac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval (potential a m R T) x 0
  initial : Tendsto (potential a m R T) atBot (𝓝 0)
  terminal : ∀ j ≤ m, T 0 j + T 0 (j+1) = ((m-j:ℕ):ℝ) + 1
  steps : ∀ᵐ x ∂volume, x ≤ (0:ℝ) → ∃ z v l b,
    Equations a m R T x z ∧ Recurs a (R x) z v l ∧
      Weights (T x) m ∧ Payment a (R x) z v b m

theorem Trajectory.increase (h : Trajectory a m R T) (hx : x ≤ 0) :
    potential a m R T x ≤ potential a m R T 0 := by
  rw [← sub_nonneg,← (h.ac x hx).integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hx
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h.steps] with s hs hsx
  obtain ⟨z,v,l,b,he,hr,ht,hb⟩ := hs hsx.2
  change 0 ≤ deriv (potential a m R T) s
  rw [derivative he]
  exact paid hr ht hb

theorem nonnegative (h : Trajectory a m R T) : 0 ≤ potential a m R T 0 :=
  le_of_tendsto h.initial ((eventually_le_atBot (0:ℝ)).mono fun _ hx => h.increase hx)

end
end Grinshpan.Flow
