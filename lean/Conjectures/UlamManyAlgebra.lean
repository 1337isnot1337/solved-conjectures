import Conjectures.UlamManyDefs
import Conjectures.UlamGain

/-! Normalize the m-axis by writing m/pivot as a sixth power. At the transition the alignment parameter equals log n. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


def ratio (k n m : ℕ) := ((m:ℝ)/pivot k n)^(1/6:ℝ)

theorem cube (m : ℕ) : s m ^ 3 = (m:ℝ) := by
  rw [s,← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem s_pos (hm : 0 < m) : 0 < s m := by unfold s; positivity

theorem threshold_pos (hn : 1 < (n:ℝ)) (k : ℕ) : 0 < threshold k n := by
  have pn : 0 < (n:ℝ) := by linarith
  have pl := log_pos hn
  unfold threshold
  positivity

theorem pivot_pos (hn : 1 < (n:ℝ)) (k : ℕ) : 0 < pivot k n :=
  pow_pos (threshold_pos hn _) _

theorem ratio_pos (hn : 1 < (n:ℝ)) (hm : 0 < m) (k : ℕ) : 0 < ratio k n m := by
  have top := pivot_pos hn k
  unfold ratio
  positivity

theorem ratio_six (hn : 1 < (n:ℝ)) (k m : ℕ) :
    ratio k n m ^ 6 * pivot k n = (m:ℝ) := by
  have pp := pivot_pos hn k
  rw [ratio,root_sixth (by positivity),div_mul_cancel₀ _ pp.ne']

theorem scale_s (hn : 1 < (n:ℝ)) (k m : ℕ) :
    s m = ratio k n m ^ 2 * threshold (k-1) n := by
  have tp := threshold_pos hn (k-1)
  apply (pow_left_inj₀ (by unfold s; positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [cube,mul_pow,← pow_mul]
  exact (ratio_six hn k m).symm

theorem scale_base (hn : 1 < (n:ℝ)) (k : ℕ) :
    threshold (k-1) n ^ 2 * (pivot k n/(n:ℝ)^3)^(k-1) = log n := by
  have pn : 0 < (n:ℝ) := by linarith
  rw [pivot,div_pow,← mul_div_assoc,← pow_mul,← pow_mul,← pow_add,
    add_comm 2,threshold_pow hn.le]
  field_simp

theorem scale_mu (hn : 1 < (n:ℝ)) (k m : ℕ) :
    μ k n m = ratio k n m ^ (6*(k-1)+4)*log n := by
  have rewrite_p : p n m = ratio k n m ^ 6 * (pivot k n/(n:ℝ)^3) := by
    rw [← mul_div_assoc,ratio_six hn,p]
  rw [μ,scale_s hn k,rewrite_p,mul_pow,mul_pow,← pow_mul,← pow_mul,
    show (2:ℕ)*2=4 by rfl,pow_add,← scale_base hn k]
  ring

end
end Ulam.Many
