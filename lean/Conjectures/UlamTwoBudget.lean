import Conjectures.UlamTwoScale
import Conjectures.UlamChoose

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem scales {t : ℝ} (_big : 8 ≤ n) (h : 2 ≤ t) (u : 16*t^2 ≤ n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a:ℝ) ≤ t ∧ t ≤ 2*a ∧
      3*a ≤ n ∧ 3*b*a ≤ n ∧ n ≤ 6*b*a ∧ 16*a^2 ≤ n := by
  let a := ⌊t⌋₊
  have ha : 1 ≤ a := (Nat.le_floor (by norm_num; linarith))
  have ar : (1:ℝ) ≤ a := by exact_mod_cast ha
  have low : (a:ℝ) ≤ t := Nat.floor_le (by linarith)
  have high : t ≤ 2*(a:ℝ) := by linarith only [Nat.lt_floor_add_one t,ar]
  have z : 16*a^2 ≤ n := by
    have y := pow_le_pow_left₀ (Nat.cast_nonneg a) low 2
    exact_mod_cast (show 16*(a:ℝ)^2 ≤ n by linarith only [y,u])
  have s : 3*a ≤ n := by
    have := Nat.le_self_pow (show 2 ≠ 0 by omega) a
    omega
  let b := n / (3*a)
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using s)
  have v : 3*b*a ≤ n := by
    rw [Nat.mul_comm 3 b,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  refine ⟨a,b,ha,hb,low,high,s,v,?_,z⟩
  have w : n < (b+1)*(3*a) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self b)
  have l : 3*a ≤ b*(3*a) := by simpa using Nat.mul_le_mul_right (3*a) hb
  rw [show 6*b*a = b*(3*a)+b*(3*a) by ring]
  rw [Nat.add_mul,one_mul] at w
  omega

theorem pairs_size (h : 4 ≤ n) : (n:ℝ)^2 ≤ 8*((n-1).choose 2:ℝ) := by
  have le : n ≤ 2*(n-1+1-2) := by omega
  have l : (n:ℝ) ≤ 2*((n-1+1-2:ℕ):ℝ) := by exact_mod_cast le
  have a := pow_le_pow_left₀ (Nat.cast_nonneg n) l 2
  have b := Nat.pow_le_choose (α := ℝ) 2 (n-1)
  norm_num at a b
  linarith only [a,b]

theorem two_mean {x a b M : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hm : 0 < M) (r : 3*b*a ≤ x) (s : a^3 ≤ x*log x) (t : x^2 ≤ 8*M) :
    9*(3*a)^2*(2*(b*a^3)/M) ≤ 1500*a*log x := by
  have a' : 0 ≤ log x := by
    exact nonneg_of_mul_nonneg_right ((pow_nonneg ha 3).trans s) hx
  have h := mul_le_mul_of_nonneg_right r (pow_nonneg ha 4)
  have u := mul_le_mul_of_nonneg_right s (show 0 ≤ x*a by positivity)
  have w := mul_le_mul_of_nonneg_right t (show 0 ≤ a*log x by positivity)
  rw [← mul_div_assoc,div_le_iff₀ hm]
  linarith only [h,u,w,show 0 ≤ M*a*log x by positivity]

end Examples
end
end Ulam
