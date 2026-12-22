import Conjectures.MubayiEndpoint
import Conjectures.MubayiTreeOpt

/-! Bounds on the tree mass and the cone polynomial whenever its
value is at least the equal-parts test value. -/
namespace LiuMubayiNonjump.Canopy

variable {n : ℕ} {z x t p : ℝ}

private theorem apex_penalty (hz : 0 ≤ z) (hx : 0 ≤ x) :
    z*(1-z)^2 - 2*x ≤ z*(1-z-x)^2 := by
  have g : 0 ≤ 1-z*(1-z) := by nlinarith [sq_nonneg (z-1/2)]
  linarith only [mul_nonneg hx g, mul_nonneg hz (sq_nonneg x)]

private theorem link_term (hz : 0 ≤ z) (x t : ℝ) :
    z*x^2*t*(1-t) ≤ z*x^2/4 := by
  linarith only [mul_nonneg (mul_nonneg hz (sq_nonneg x)) (sq_nonneg (t-1/2))]

private theorem mass_lower (hn : n=8 ∨ n=16) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hs : z+x ≤ 1) (hu : p ≤ g) (lo : attachLo n ≤ 27*attached n z x t p) :
    1/10000 ≤ x := by
  by_contra! h
  have hi := apex_max (show z ≤ 1 by linarith)
  have cap := mul_le_mul_of_nonneg_left hu (pow_nonneg hx 3)
  have h₃ := pow_le_pow_left₀ hx h.le 3
  have ha := apex_penalty hz hx
  have hb := link_term hz x t
  have hc := mul_nonneg hz (sq_nonneg x)
  unfold g at cap
  rcases hn with rfl|rfl <;>
    norm_num [attachLo, attached] at lo <;>
    linarith only [hi,cap,h₃,ha,hb,hc,h,lo]

private theorem mass_upper (hn : n=8 ∨ n=16) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hs : z+x ≤ 1) (hu : p ≤ g) (he : x ≤ 4*z/3) :
    27*attached n z x t p ≤ attachHi n := by
  have hi := apex_max (show z ≤ 1 by linarith)
  have cap := mul_le_mul_of_nonneg_left hu (pow_nonneg hx 3)
  have cub := mul_le_mul_of_nonneg_left he (sq_nonneg x)
  have hr := link_term hz x t
  unfold g at cap
  rcases hn with rfl|rfl
  · norm_num [attachHi, attached]
    linarith only [hi,cap,cub,hr, mul_nonneg hz (sq_nonneg (322*x-90*(1-z)))]
  norm_num [attachHi, attached]
  linarith only [hi,cap,cub,hr, mul_nonneg hz (sq_nonneg (554*x-90*(1-z)))]

theorem attach_range {T : Tree} (hn : n=8 ∨ n=16)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hs : z+x ≤ 1)
    (hp : Feasible T t p) (lo : attachLo n ≤ 27*attached n z x t p) :
    1/10000 ≤ x ∧ 3*x/4 ≤ z ∧ 27*attached n z x t p ≤ attachHi n := by
  have he : x ≤ 4*z/3 := by
    by_contra! h
    have le := lo.trans (attach_endpoint hz hx hs hp.basic.2 hp.upper h.le)
    rcases hn with rfl|rfl <;> norm_num [attachLo] at le
  have cap := hp.upper.trans (A_le_g _)
  exact ⟨mass_lower hn hz hx hs cap lo, by linarith, mass_upper hn hz hx hs cap he⟩

end LiuMubayiNonjump.Canopy
