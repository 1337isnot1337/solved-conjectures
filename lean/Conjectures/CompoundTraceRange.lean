import Conjectures.CompoundTraceBisect
import Conjectures.CompoundTraceStable

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

theorem bracket {ε x : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) (ht : 0 < t)
    (hs : 16 * (n:ℝ) ≤ t * ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmin : (budget n b)⁻¹ ≤ y) (hmax : y ≤ budget n b)
    (hl : y ^ t ≤ 2 ^ (4*n) * x ^ t) (hu : x ^ t ≤ 2 ^ (4*n) * y ^ t) :
    ((2:ℝ) ^ (height n b+1))⁻¹ ≤ x ∧ x ≤ 2 ^ (height n b+1) := by
  have h2 : (2:ℝ) ^ (4*n) ≤ 2 ^ t :=
    (rate_bound he h1 hs).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hxy : y ≤ 2*x := by
    apply (pow_le_pow_iff_left₀ hy (by positivity) ht.ne').mp
    rw [mul_pow]
    exact hl.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _))
  have hyx : x ≤ 2*y := by
    apply (pow_le_pow_iff_left₀ hx (by positivity) ht.ne').mp
    rw [mul_pow]
    exact hu.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hy _))
  rw [pow_succ',mul_inv,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact ⟨hmin.trans hxy,hyx.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))⟩

theorem narrow {ε x : ℝ} (hn : 0 < n) (he : 0 < ε)
    (hs : 16 * (n:ℝ) ≤ t * ε) (hx : ((2:ℝ) ^ N)⁻¹ ≤ x) :
    (2:ℝ) ^ N / 2 ^ (2*N+t) ≤ ε / 4 * x := by
  have ht : (t:ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 4 ≤ ε * 2 ^ t := by
    linarith [mul_le_mul_of_nonneg_left ht he.le]
  have hq : ((2:ℝ)^t)⁻¹ ≤ ε/4 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa using hh
  refine le_trans ?_ (mul_le_mul hq hx (by positivity) (by positivity))
  rw [pow_add,mul_comm 2 N,pow_mul,sq]
  apply le_of_eq
  field_simp

end
end CompoundTrace
