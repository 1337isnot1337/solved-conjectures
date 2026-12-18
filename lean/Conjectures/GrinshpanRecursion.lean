import Conjectures.GrinshpanKoebe
import Conjectures.GrinshpanWeights

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

theorem inverse_one : coeff 1 inverse = 1 := by
  rw [inverse,map_neg,coeff_rescale,positiveInverse]
  simp [cat_const]

theorem real_leading (hk : 0 < k) :
    remainder koebe inverse k k = koebe^k - X^k := by
  obtain _|k := k
  · omega
  rw [remainder,initial_next,initial_vanish inverse_zero (Nat.lt_succ_self _),
    power_diag inverse_zero,inverse_one,one_pow,map_one,one_mul,zero_add,Nat.sub_self,
    pow_zero,one_mul]

theorem adjust (hk : k ≤ p) :
    (-1 : PowerSeries ℝ)^(p-k) * C (coeff p (inverse^k)) =
      C (coeff p (positiveInverse^k)) := by
  rw [inverse_coeff,map_mul,map_pow,map_neg,map_one,← mul_assoc,← pow_add,
    show p-k+(k+p)=2*p by omega,pow_mul]
  simp

theorem adjacent (hk : k ≤ P) :
    remainder koebe inverse (P+1) k + remainder koebe inverse P k =
      C (coeff (P+1) (positiveInverse ^ k)) * koebe^(P+1) := by
  rw [remainder,remainder,initial_next,← adjust (hk.trans (Nat.le_succ P)),
    show P+1-k=P-k+1 by omega,pow_succ]
  ring

theorem product_eq (hk : 0 < k) (hp : k ≤ P) (hn : P ≤ n) :
    coeff P (positiveInverse ^ k) * coeff n (koebe ^ P) = raw n P k := by
  rw [reflected_power hk hp,koebe_power (hk.trans_le hp) hn,reflected,unrolled,raw]
  have hu := factorial_pos (2*P-1)
  have hv := factorial_pos (P-k)
  have hw := factorial_pos (P+k)
  have hx := factorial_pos (n-P)
  field_simp

theorem inverse_leading (k : ℕ) : coeff k (positiveInverse^k) = 1 := by
  rw [power_diag (by simp [positiveInverse]),positiveInverse]
  simp [cat_const]

end
end Grinshpan
