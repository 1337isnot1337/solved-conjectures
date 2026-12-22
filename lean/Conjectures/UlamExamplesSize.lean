import Conjectures.UlamRange

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem sizes {x : ℝ} (hn : 16 ≤ n) (hm : m ≤ (n/8)^3)
    (hx : x = max 1 (sqrt ((m:ℝ)/n))) :
    ∃ a b : ℕ, 3*a ≤ n ∧ 3*b*a ≤ n ∧ m ≤ b*a^3 ∧ (a:ℝ) ≤ 4*x := by
  have pn : (16:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have x1 : 1 ≤ x := hx.symm ▸ le_max_left _ _
  have x2 : (m:ℝ) ≤ n*x^2 := by
    have l : sqrt ((m:ℝ)/n) ≤ x := hx.symm ▸ le_max_right _ _
    rw [← div_le_iff₀' p]
    exact (sq_sqrt (by positivity : 0 ≤ (m:ℝ)/n)).symm.trans_le
      (pow_le_pow_left₀ (sqrt_nonneg _) l 2)
  have x3 : 12*x ≤ n := by
    have y : 8*(((n/8:ℕ)):ℝ) ≤ n := by exact_mod_cast (show 8*(n/8) ≤ n by omega)
    have y' : (m:ℝ) ≤ ((n/8:ℕ):ℝ)^3 := by exact_mod_cast hm
    have v := pow_le_pow_left₀ (by positivity) y 3
    rw [hx,mul_max_of_nonneg _ _ (by norm_num)]
    refine max_le (by linarith) ?_
    rw [show (12:ℝ) * sqrt ((m:ℝ)/n) ≤ n ↔ sqrt ((m:ℝ)/n) ≤ n / 12 from
      (le_div_iff₀' (by norm_num)).symm]
    rw [sqrt_le_iff,div_le_iff₀ p]
    exact ⟨by positivity,by linarith only [v,y',show (0:ℝ) ≤ m by positivity]⟩
  let a := ⌈3*x⌉₊
  have lo : 3*x ≤ a := Nat.le_ceil _
  have hi : (a:ℝ) ≤ 4*x := by
    have t : (a:ℝ) < 3*x+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have small : 3*a ≤ n := by exact_mod_cast (show 3*(a:ℝ) ≤ n by linarith)
  have ha : 0 < a := Nat.ceil_pos.mpr (by linarith)
  let b := n/(3*a)
  have fit : 3*b*a ≤ n := by
    rw [Nat.mul_comm 3 b,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have wide : n ≤ 6*b*a := by
    have hb : 1 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using small)
    have w : n < (b+1)*(3*a) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self b)
    have l : 3*a ≤ b*(3*a) := by simpa using Nat.mul_le_mul_right (3*a) hb
    rw [show 6*b*a = b*(3*a)+b*(3*a) by ring]
    rw [Nat.add_mul,one_mul] at w
    omega
  refine ⟨a,b,small,fit,?_,hi⟩
  have z : (n:ℝ) ≤ 6*b*a := by exact_mod_cast wide
  have u := pow_le_pow_left₀ (by linarith : 0 ≤ 3*x) lo 2
  exact_mod_cast (show (m:ℝ) ≤ b*(a:ℝ)^3 by
    linarith only [x2,mul_le_mul_of_nonneg_left u p.le,mul_le_mul_of_nonneg_right z
      (sq_nonneg (a:ℝ)),show (0:ℝ) ≤ m by positivity])

end Examples
end
end Ulam
