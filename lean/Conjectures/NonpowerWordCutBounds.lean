import Conjectures.NonpowerWordMatchedDistance

/-! Compare the two cuts over their common interval. An additional saving
on any subinterval of the longer cut contributes its length times that saving. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P Q : ℝ → ℝ} {a b c d B : ℝ}

theorem integral_ceiling (hp : Continuous P) (hab : a ≤ b)
    (h : ∀ z ∈ Set.Icc a b, P z ≤ B) : (∫ z in a..b, P z) ≤ (b-a) * B := by
  have he := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => B) hab
    (hp.intervalIntegrable _ _) (intervalIntegrable_const) h
  rwa [intervalIntegral.integral_const,smul_eq_mul] at he

theorem integral_ceiling_pair (hp : Continuous P) (hq : Continuous Q)
    (hb : 0 ≤ b) (h : ∀ z ∈ Set.Icc 0 b, P z + Q z ≤ B) :
    (∫ z in (0 : ℝ)..b, P z) + (∫ z in (0 : ℝ)..b, Q z) ≤ b * B := by
  have he := integral_ceiling (hp.add hq) hb h
  rwa [show P + Q = (fun x => P x + Q x) from rfl,intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    sub_zero] at he

theorem integral_discount (hp : Continuous P) (hbc : b ≤ c) (hcd : c ≤ d) (hda : d ≤ a)
    (h : ∀ z ∈ Set.Icc b a, P z ≤ B) {L : ℝ} (hd : ∀ z ∈ Set.Icc c d, P z ≤ B - L) :
    (∫ z in b..a, P z) ≤ (a-b) * B - (d-c) * L := by
  have h1 := integral_ceiling hp hbc fun z hz => h z ⟨hz.1,hz.2.trans (hcd.trans hda)⟩
  have h2 := integral_ceiling hp hcd hd
  have h3 := integral_ceiling hp hda fun z hz => h z ⟨(hbc.trans hcd).trans hz.1,hz.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable b d)
    (hp.intervalIntegrable d a),← intervalIntegral.integral_add_adjacent_intervals
    (hp.intervalIntegrable b c) (hp.intervalIntegrable c d)]
  linarith

theorem integral_pair_split (hp : Continuous P) (hq : Continuous Q) (h0 : 0 ≤ b)
    (h : ∀ z ∈ Set.Icc 0 b, P z + Q z ≤ 2 * B)
    {L : ℝ} (hl : (∫ z in b..a, P z) ≤ (a-b) * (B+1) - L) :
    (∫ z in (0 : ℝ)..a, P z) + (∫ z in (0 : ℝ)..b, Q z) ≤ (a+b)*B + (a-b) - L := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable 0 b)
    (hp.intervalIntegrable b a)]
  linarith only [integral_ceiling_pair hp hq h0 h,hl]


end
end FerayNonpower
