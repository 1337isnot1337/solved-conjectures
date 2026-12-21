import Conjectures.SumCurveMeasureSlice

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def sample (μ : Measure ℝ) (c : ℝ) (n m : ℕ) :=
  times (c * Real.sqrt (n+m:ℝ) / m) (window m (bins n μ))

theorem ContinuousLaw.sample_bound (h : ContinuousLaw μ) (hn : 0 < n)
    (hm : 0 < m) (hc : 0 ≤ c) :
    score (n+m) (sample μ c n m) ≤ curve c * (n+m:ℝ) := by
  have hu := h.discrete hn
  have ha := (hu.toProfile.window m).times
    (by positivity : 0 ≤ c * Real.sqrt (n+m:ℝ) / m)
  have hl := ha.le_curve (by omega) (c:=c) (by
    rw [times_total,hu.toProfile.window_mass,hu.mass,mul_one,Nat.cast_add,
      div_mul_cancel₀ _ (by positivity)])
  rwa [Nat.cast_add] at hl

theorem Portion.cap (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m s : ℕ) :
    n * slice m (bins n ν) s ≤ (m+1:ℝ)^2 * capped (sample μ c n (m+1)) s := by
  rw [capped,mul_min_of_nonneg _ _ (sq_nonneg _),mul_one]
  apply le_min
  · have he := mul_le_mul_of_nonneg_left (h.volume_le n m s) (Nat.cast_nonneg (α:=ℝ) n)
    apply he.trans
    have hh : (n:ℝ) * (1/(n:ℝ)) = 1 := mul_one_div_cancel (by positivity)
    linarith only [congrArg (fun z : ℝ => z * (m+1:ℝ) * m) hh,Nat.cast_nonneg (α:=ℝ) m]
  have he : 0 ≤ slice m (bins n ν) s :=
    window_pos (window_pos (fun _ => measureReal_nonneg) _) _ _
  apply (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ n+(m+1:ℝ) by linarith) he).trans
  apply (mul_le_mul_of_nonneg_left (h.sum_le hu hn m s) (by positivity :
    0 ≤ (n:ℝ)+(m+1:ℝ))).trans
  rw [sample,times_square,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by field_simp)

theorem Portion.value (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (hc : 0 ≤ c) (m : ℕ) :
    n*((m+1:ℝ)*(m*ν.real Set.univ)) ≤ (m+1:ℝ)^2 * (curve c * (n+(m+1:ℝ))) := by
  have hl := sum_le_sum (s:=range (2*(n+(m+1)))) (fun i _ => h.cap hu hn m i)
  rw [← mul_sum,← mul_sum,← Rohrbach.total,h.total hu hn,← score] at hl
  have he := hu.sample_bound hn (Nat.succ_pos m) hc
  rw [Nat.cast_succ] at he
  exact hl.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem Portion.le_curve (h : Portion μ ν c) (hu : ContinuousLaw μ) (hc : 0 ≤ c) :
    ν.real Set.univ ≤ curve c := by
  have hl := overhead_limit.mul_const (curve c)
  rw [one_mul] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := h.value hu (by positivity : 0 < (m+1)^2) hc m
  push_cast at hh
  change ν.real Set.univ ≤ (1+2/(m:ℝ))*curve c
  rw [show (1:ℝ)+2/(m:ℝ) = ((m:ℝ)+2)/m by field_simp,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m+1:ℝ)^3)).mp
  linarith only [hh]

end
end SumCurve
