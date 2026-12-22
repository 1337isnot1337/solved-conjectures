import Conjectures.GrinshpanSource

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

theorem source_pos (hp : 3 ≤ p) : 0 < (Scalar.source p : ℝ) := by
  have ht : 0 < 2*p-1 := by omega
  have hu : 0 < p := by omega
  unfold Scalar.source Scalar.invGamma
  split <;> positivity

theorem source_formula (hp : 4 ≤ p) :
    (Scalar.source p : ℝ) = 3*(2*(p:ℝ)-1)/p := by
  rw [Scalar.source,ite_eq_right (by omega : p ≠ 3),Scalar.invGamma]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*p)]
  rfl

def fraction (p : ℕ) : ℝ := 3*p / (2*(2*(p:ℝ)-1))

theorem grouped (hp : 4 ≤ p) (hl : ‖l‖ = 1) (hA : ‖A‖ ≤ 1)
    (hb : ‖B‖ ≤ 1 - fraction p + fraction p * (‖2*A+l‖/3)) : Source p l B A := by
  have ht : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 2*(p:ℝ)-1 := by linarith
  have hf : 0 < fraction p := by unfold fraction; positivity
  have he : fraction p ≤ 1 := by
    rw [fraction,div_le_iff₀ (by positivity)]
    linarith
  have hd' : 0 ≤ distance l A := by
    unfold distance
    nlinarith [norm_nonneg A,sq_nonneg ‖l-A‖]
  have ho := distance_eq hl A
  have hc : ‖2*A+l‖ / 3 ≤ 1 := by nlinarith
  have h1 : ‖B‖ ≤ 1 := by nlinarith
  refine ⟨h1,?_⟩
  refine (mul_le_of_le_one_left hd' (by nlinarith [norm_nonneg B] : ‖B‖^2 ≤ 1)).trans ?_
  have hx : 1-‖B‖^2 ≥ fraction p * (1 - (‖2*A+l‖/3)^2) := by
    have hN := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith only [hN,mul_nonneg (mul_nonneg hf.le (sub_nonneg.mpr he))
      (sq_nonneg (1-‖2*A+l‖/3))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (source_pos (by omega : 3 ≤ p)).le)
  rw [source_formula hp,fraction]
  have : 0 < (p:ℝ) := by linarith
  field_simp
  linarith

end
end Grinshpan.Flow
