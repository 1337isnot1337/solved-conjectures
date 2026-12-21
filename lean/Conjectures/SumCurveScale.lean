import Conjectures.SumCurveInfimum

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def times (a : ℝ) (w : ℕ → ℝ) (i : ℕ) := a * w i

theorem times_total (a : ℝ) (n : ℕ) (w : ℕ → ℝ) : total n (times a w) = a * total n w := by
  simp only [total,times,mul_sum]

theorem times_square (a : ℝ) (w : ℕ → ℝ) (s : ℕ) :
    Rohrbach.square (times a w) s = a^2 * Rohrbach.square w s := by
  rw [Rohrbach.square,Rohrbach.square,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold times;ring

theorem Profile.times (h : Profile n w) (ha : 0 ≤ a) :
    Profile n (SumCurve.times a w) :=
  ⟨fun i => mul_nonneg ha (h.pos i),fun i hi => by
    rw [SumCurve.times,h.stop _ hi,mul_zero]⟩

theorem Law.score (h : Law n w) (a : ℝ) (hb : ∀ s, a^2 * Rohrbach.square w s ≤ 2) :
    SumCurve.score n (times a w) = a^2/2 := by
  have he : ∀ i, capped (times a w) i = a^2 * Rohrbach.square w i / 2 := by
    intro i
    rw [capped,times_square,min_eq_right (by linarith [hb i])]
  rw [SumCurve.score]
  simp only [he]
  rw [← divide_sum,← mul_sum,← total,h.area,mul_one]

theorem Law.no_loss (h : Law n w) (hb : Caps n w a) (ha : 0 < a) :
    1/a ≤ curve threshold := by
  let z := Real.sqrt (2/a) * Real.sqrt n
  have hz : z^2 = (2/a)*n := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hs : ∀ s, z^2 * Rohrbach.square w s ≤ 2 := by
    intro s
    rw [hz,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith only [hb s]
  have hl := (h.toProfile.times (show 0 ≤ z by unfold z;positivity)).le_curve
    (c:=threshold) h.length (by
      rw [times_total,h.mass,mul_one]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by norm_num) height_pos (height_le ⟨n,w,h,hb⟩)))
        (Real.sqrt_nonneg _))
  rw [h.score _ hs,hz] at hl
  apply (mul_le_mul_iff_left₀ (show 0 < (n:ℝ) by exact_mod_cast h.length)).mp
  convert hl using 1
  ring

end
end SumCurve
