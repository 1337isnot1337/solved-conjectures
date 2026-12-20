import Conjectures.UlamOddRoom
import Conjectures.UlamOddHost

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem height_pow (d : ℕ) (hx : 1 ≤ x)
    (hs : (height d:ℝ)*x ≤ s) (hq : 0 < q) :
    2^d*(loss (arity d):ℝ)*x^q ≤ (s:ℝ)^q := by
  have a : 0 < x := by linarith
  have h : 2^d*(loss (arity d):ℝ) ≤ (height d:ℝ) := by
    exact_mod_cast (show 2^d*loss (arity d) ≤ height d by unfold height; omega)
  have u : (1:ℝ) ≤ height d := by exact_mod_cast height_pos d
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs q)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ u hq.ne')) (by positivity)

theorem enough (hn : n ≤ 2*b*s) (hx : 1 ≤ x) (hm : (m:ℝ) ≤ n^d*x^(d+1))
    (hs : (height d:ℝ)*x ≤ s) (h : 2*arity d ≤ s) :
    m ≤ b^d*s.choose (arity d) := by
  have px : 0 < x := by linarith
  have v : (s:ℝ)^(arity d) ≤ loss (arity d)*(s.choose (arity d):ℝ) := by
    exact_mod_cast volume_full h
  have e : (n:ℝ) ≤ 2*b*s := by exact_mod_cast hn
  have p : (0:ℝ) < loss (arity d) := by exact_mod_cast loss_pos _
  have a := height_pow d hx hs (by omega : 0 < d+1)
  suffices (m:ℝ) ≤ (b:ℝ)^d*(s.choose (arity d):ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ p
  calc
    _ ≤ (loss (arity d):ℝ) * ((2*b*s)^d*x^(d+1)) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) e d) (by positivity))) p.le
    _ = (b:ℝ)^d*(s:ℝ)^d * (2^d*(loss (arity d):ℝ)*x^(d+1)) := by rw [mul_pow,mul_pow]; ring
    _ ≤ (b:ℝ)^d*(s:ℝ)^d * (s:ℝ)^(d+1) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = (b:ℝ)^d*(s:ℝ)^(arity d) := by
      rw [mul_assoc,← pow_add,show d+(d+1) = arity d by unfold arity; omega]
    _ ≤ (b:ℝ)^d * (loss (arity d)*(s.choose (arity d):ℝ)) :=
      mul_le_mul_of_nonneg_left v (by positivity)
    _ = _ := by ring

end
end Ulam.Odd.Construction
