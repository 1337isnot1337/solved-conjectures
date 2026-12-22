import Conjectures.MooreWalkResult
import Conjectures.MooreRootsPower

/-! Balancing the two list sizes and the squared residual. We use
q = d^(1/10), a small positive constant a and a threshold near q². -/

namespace MooreGap.Norm
open Finset Real
noncomputable section

variable {a q t f n : ℝ}

theorem rectangle (ha : 0 < a) (la : a ≤ 1) (hq : 1 ≤ q)
    (lt : q^2 ≤ t) (small : f ≤ a^2*q^8) {x y : ℝ}
    (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x ≤ 2*f/t^2) (hy : y ≤ 2*f/t) :
    √(x*y) ≤ 2*a*q^5 := by
  have p := zero_lt_one.trans_le hq
  have pt := (pow_pos p 2).trans_le lt
  have u : x ≤ 2*a*q^4 := by
    refine hx.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ 2*(a^2*q^8) := by gcongr
      _ = 2*a*q^4 * (q^2)^2 * a := by ring
      _ ≤ 2*a*q^4 * t^2 * 1 := by gcongr
      _ = _ := mul_one _
  have v : y ≤ 2*a*q^6 := by
    refine hy.trans ((div_le_iff₀ pt).mpr ?_)
    calc
      _ ≤ 2*(a^2*q^8) := by gcongr
      _ = 2*a*q^6 * q^2 * a := by ring
      _ ≤ 2*a*q^6 * t * 1 := by gcongr
      _ = _ := mul_one _
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact (mul_le_mul u v ny (nx.trans u)).trans (by ring_nf; exact le_rfl)

theorem residual (ha : 0 < a) (la : a ≤ 1) (hq : 1 ≤ q)
    (lt : q^2 ≤ t) (ut : t ≤ 2*q^2) (nf : 0 ≤ f) (small : f ≤ a^2*q^8)
    (nn : 0 ≤ n) {b : ℝ} (hb : b ≤ (6*t+1)*n*f + 4*n*f^2/t^3) :
    √(n*b) ≤ 5*a*n*q^5 := by
  have p := zero_lt_one.trans_le hq
  have pt := (pow_pos p 2).trans_le lt
  have u : (6*t+1)*n*f ≤ 13*a^2*n*q^10 := by
    have le : 6*t+1 ≤ 13*q^2 := by nlinarith
    calc
      _ ≤ 13*q^2*n*(a^2*q^8) := by gcongr
      _ = _ := by ring
  have v : 4*n*f^2/t^3 ≤ 4*a^2*n*q^10 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 4*n*(a^2*q^8)^2 := by gcongr
      _ = 4*a^2*n*q^10 * (q^2)^3 * a^2 := by ring
      _ ≤ 4*a^2*n*q^10 * t^3 * 1^2 := by gcongr
      _ = _ := by ring
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ n*(13*a^2*n*q^10 + 4*a^2*n*q^10) :=
      mul_le_mul_of_nonneg_left (hb.trans (add_le_add u v)) nn
    _ = 17*(a*n*q^5)^2 := by ring
    _ ≤ 25*(a*n*q^5)^2 := by gcongr; norm_num
    _ = _ := by ring

end
end MooreGap.Norm
