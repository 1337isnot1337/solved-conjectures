import Conjectures.MooreDoubleIntegral

/-! Normalizing the integral traces gives rational approximations
with errors tending to zero after multiplication by z². -/

namespace MooreGap.Double
open Filter
open scoped Topology
noncomputable section

variable {u : Filter ℕ} {z : ℕ → ℕ} {x y : ℝ} {a b : ℕ → ℤ} {D E : ℕ}

def entry (z : ℕ → ℕ) (D : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℚ :=
  (a n:ℚ) / ((D:ℚ)*z n)

theorem entry_cast (z : ℕ → ℕ) (D : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (entry z D a n:ℝ) = (a n:ℝ) / ((D:ℝ)*z n) := by
  simp [entry]

def Quality (u : Filter ℕ) (z : ℕ → ℕ) (x : ℝ) (q : ℕ → ℚ) :=
  Tendsto (fun n => (z n:ℝ)^2 * ((q n:ℝ)-x)) u (𝓝 0)

theorem quality (grow : Tendsto z u atTop) (hd : 0 < D)
    (good : Tendsto (fun n => (z n:ℝ)*((a n:ℝ) - (D:ℝ)*z n*x)) u (𝓝 0)) :
    Quality u z x (entry z D a) := by
  have lim := good.div_const (D:ℝ)
  rw [zero_div] at lim
  apply lim.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n hn
  rw [entry_cast]
  field_simp

theorem Quality.limit {q : ℕ → ℚ} (h : Quality u z x q) (grow : Tendsto z u atTop) :
    Tendsto (fun n => (q n:ℝ)) u (𝓝 x) := by
  have inf : Tendsto (fun n => (z n:ℝ)^2) u atTop :=
    (tendsto_pow_atTop (n:=2) (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp grow)
  have lim := ((show Tendsto _ _ _ from h).div_atTop inf).add_const x
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

theorem Quality.pair {q r : ℕ → ℚ} (h : Quality u z x q) (g : Quality u z (x^2-2) r)
    (grow : Tendsto z u atTop) :
    Tendsto (fun n => (z n:ℝ)^2 * ((q n:ℝ)^2 - 2 - (r n:ℝ))) u (𝓝 0) := by
  unfold Quality at g
  have limx := h.limit grow
  unfold Quality at h
  have lim := (h.mul (limx.add_const x)).sub g
  rw [zero_mul,sub_zero] at lim
  apply lim.congr'
  exact Eventually.of_forall fun n => by ring

end
end MooreGap.Double
