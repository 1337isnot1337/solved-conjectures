import Conjectures.UlamManyScale
import Conjectures.UlamChoose

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

def factor (k : ℕ) : ℝ := 10*96^k + 4*k + 1

theorem triples_size (h : 6 ≤ n) : (n:ℝ)^3 ≤ 48*(n.choose 3:ℝ) := by
  have l : (n:ℝ) ≤ 2*((n+1-3:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-3) by omega)
  have a := pow_le_pow_left₀ (Nat.cast_nonneg n) l 3
  have b := Nat.pow_le_choose (α := ℝ) 3 n
  norm_num [Nat.factorial] at a b
  linarith only [a,b]

theorem many_room (h : 8 ≤ n) (u : 8*a ≤ n) : 2*a^3 ≤ n.choose 3 := by
  have h' : 8*(a:ℝ) ≤ n := by exact_mod_cast u
  have t := (pow_le_pow_left₀ (by positivity) h' 3).trans (triples_size (by omega))
  exact_mod_cast (show 2*(a:ℝ)^3 ≤ n.choose 3 by
    linarith only [t, show 0 ≤ (a:ℝ)^3 by positivity])

theorem many_mean {x y M : ℝ} (hx : 1 < x) (hy : 0 ≤ y) (hM : 0 < M)
    (lo : y ≤ threshold k x) (size : x^3 ≤ 48*M) :
    9*y^3*(2*y^3/M)^k ≤ factor k * y * log x := by
  have hn : 0 < x := by linarith
  have hl := log_pos hx
  have u : 2*y^3/M ≤ 96 * (y^3/x^3) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hM (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left size (show 0 ≤ y^3 by positivity)]
  have v := (pow_le_pow_left₀ hy lo (3*k+2)).trans_eq (threshold_pow hx.le k)
  have w : y^2 * (y^3/x^3)^k ≤ log x := by
    rw [div_pow,← mul_div_assoc,← pow_mul,← pow_mul,div_le_iff₀ (by positivity)]
    rw [pow_add,mul_comm] at v
    linarith only [v]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u k)
    (by positivity : 0 ≤ 9*y^3)).trans ?_
  rw [mul_pow]
  have f : 9*(96:ℝ)^k ≤ factor k := by
    unfold factor
    linarith only [show 0 ≤ (96:ℝ)^k by positivity,Nat.cast_nonneg (α := ℝ) k]
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ 9*(96:ℝ)^k*y by positivity),
    mul_le_mul_of_nonneg_right f (show 0 ≤ y*log x by positivity)]

end Examples
end
end Ulam
