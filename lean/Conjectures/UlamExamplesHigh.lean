import Conjectures.UlamRegime
import Conjectures.UlamTwoBudget

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem centers {b : ℕ} (hn : 16 ≤ n) (hm : 0 < m) (fit : m ≤ b^3)
    (size : (n-1).choose 2 < 2*m) (hb : n ≤ 16*b) :
    ∃ h : ℕ, h ≤ b ∧ m ≤ h*b^2 ∧ h*n^2 ≤ 272*m := by
  have p : 0 < b := by omega
  let j := (m-1)/b^2
  have pj : j < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [show b*b^2 = b^3 by ring]; omega)
  have a : m-1 < (j+1)*b^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self j)
  refine ⟨j+1,pj,by omega,?_⟩
  have l := pairs_size (n := n) (by omega)
  have t : n^2 ≤ 16*m := by
    have y : ((n-1).choose 2:ℝ) < 2*m := by exact_mod_cast size
    exact_mod_cast (show (n:ℝ)^2 ≤ 16*m by linarith)
  have v : n^2 ≤ 256*b^2 := by simpa only [mul_pow,show (16:ℕ)^2 = 256 by norm_num] using Nat.pow_le_pow_left hb 2
  have u : j*b^2 ≤ m := (Nat.div_mul_le_self (m-1) (b^2)).trans (Nat.sub_le _ _)
  have w := Nat.mul_le_mul_left j v
  rw [Nat.mul_left_comm j] at w
  rw [Nat.add_mul,one_mul]
  omega

theorem high_cost {t : ℝ} {h : ℕ} (hn : 16 ≤ n) (size : (n-1).choose 2 < 2*m)
    (ht : t = sqrt ((m:ℝ)/n)) (ha : (a:ℝ) ≤ 4*max 1 t)
    (hh : h*n^2 ≤ 272*m) :
    (h:ℝ)*(3*a)^2 ≤ 200000*(t^4/n) := by
  have pn : (16:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have z : 0 ≤ t := ht.symm ▸ sqrt_nonneg _
  have eq : (m:ℝ) = n*t^2 := by
    rw [ht,sq_sqrt (by positivity)]
    field_simp
  have l := pairs_size (n := n) (by omega)
  have s : ((n-1).choose 2:ℝ) < 2*m := by exact_mod_cast size
  have t1 : 1 ≤ t := by
    by_contra! v
    have d := pow_lt_pow_left₀ v z (by omega : 2 ≠ 0)
    linarith only [l,s,eq,mul_lt_mul_of_pos_left d p, mul_le_mul_of_nonneg_right pn p.le]
  rw [max_eq_right t1] at ha
  have u : (h:ℝ)*n^2 ≤ 272*m := by exact_mod_cast hh
  have v : (h:ℝ)*n ≤ 272*t^2 := by
    rw [eq] at u
    apply le_of_mul_le_mul_right _ p
    linarith only [u]
  have a' : (3*(a:ℝ))^2 ≤ 144*t^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg a) ha 2]
  rw [← mul_div_assoc,le_div_iff₀ p]
  linarith only [mul_le_mul v a' (sq_nonneg _) (by positivity),show 0 ≤ t^4 by positivity]

end Examples
end
end Ulam
