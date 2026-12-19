import Conjectures.GrinshpanSharp
import Conjectures.GrinshpanColumns
import Conjectures.GrinshpanTriangular

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def Controlled (f g : PowerSeries ℂ) (P : ℕ) :=
  ∀ k, 0 < k → k ≤ P → Major (remainder f g P k) (remainder koebe inverse P k)

theorem controlled (hf : Major f koebe) (hg : Major g positiveInverse) (hg0 : constantCoeff g = 0)
    (h1 : First f g koebe inverse P) : Controlled f g P :=
  fun _ hk hp => columns hf hg0 inverse_zero twist hg h1 hk hp

theorem coordinate (f g : PowerSeries ℂ) (P k n : ℕ) :
    coeff n (initial f (g^k) P) =
      (if n = k then 1 else 0) + (-1:ℂ)^(P-k) * coeff n (remainder f g P k) := by
  rw [initial_remainder,map_add,coeff_X_pow]
  have hs : (-1:PowerSeries ℂ)^(P-k) = C ((-1:ℂ)^(P-k)) := by
    rw [map_pow,map_neg,map_one]
  rw [hs,coeff_C_mul]

theorem through (h : Controlled f g P) (hk : k ≤ P) (hn : n ≤ P) :
    coeff n (initial f (g^k) P) = if n = k then 1 else 0 := by
  rcases k with _|k
  · rw [pow_zero,initial_coeff,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [coeff_zero_one,pow_zero,one_mul,coeff_one]
    intro i _ hi
    rw [coeff_one,ite_eq_right hi,zero_mul]
  rw [coordinate,low (h _ (Nat.succ_pos _) hk) (Nat.succ_pos _) hk hn,mul_zero,add_zero]

theorem reconstruct (hf : constantCoeff f = 0) (h1 : coeff 1 f = 1)
    (h : Controlled f g P) (q : PowerSeries ℂ) :
    initial f q P = ∑ k ∈ range (P+1),
      C (coeff k (initial f q P)) * initial f (g^k) P := by
  rw [← initial_eval]
  apply get_initial hf h1
  intro n hn
  rw [initial_eval,map_sum,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,through h hn hn,ite_eq_left rfl,mul_one]
  intro k hk he
  rw [coeff_C_mul,through h (Nat.le_of_lt_succ (mem_range.mp hk)) hn,
    ite_eq_right (Ne.symm he),mul_zero]

end
end Grinshpan
