import Conjectures.PathPairProductBase
import Conjectures.PathPairScale
import Conjectures.PathPairLower

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Filter Real
variable {n m Q d : ℕ} {P σ : ℝ}

theorem product_height {Q P : ℝ} (pos : 0 < σ) (small : σ ≤ 1/100)
    (big : 8/σ ≤ D n) (large : 1 < D n)
    (ll : 1 ≤ log (log n))
    (su : D n ≤ log n) (sl : log n ≤ D n ^ (1 + σ/8))
    (pn : (n:ℝ)^(1/2:ℝ) ≤ P) (pu : P ≤ n)
    (ql : D n ^ (1-5*σ/4) ≤ Q) (qu : Q ≤ σ/8*D n)
    (p : 1 < P) (q : 1 < Q) :
    D n / 2 ≤ log P / log Q ∧ log P / log Q + 1 ≤ (1+2*σ)*D n := by
  have hD : 0 < D n := by linarith
  have hQ : 0 < Q := by linarith
  have hP : 0 < P := by linarith
  have hn := hP.trans_le pu
  have hy := log_pos q
  have id : D n * log (log n) = log n := by
    exact div_mul_cancel₀ _ (by linarith)
  constructor
  · have lw := log_le_log (by positivity) pn
    rw [log_rpow hn] at lw
    have h : Q ≤ log n := by nlinarith only [hD,small,su,qu]
    rw [le_div_iff₀ hy]
    linarith only [id,lw,mul_le_mul_of_nonneg_left (log_le_log hQ h) hD.le]
  have a := log_le_log (by positivity) ql
  have b := log_le_log (hD.trans_le su) sl
  rw [log_rpow hD] at a b
  have cmp : log (log n) ≤ (1+7*σ/4)*log Q := by
    have g : 1+σ/8 ≤ (1+7*σ/4)*(1-5*σ/4) := by nlinarith only [pos,small]
    linarith only [b,mul_le_mul_of_nonneg_right g (log_pos large).le,
      mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1+7*σ/4)]
  have bd : log P / log Q ≤ (1+7*σ/4)*D n := by
    rw [div_le_iff₀ hy]
    linarith only [log_le_log hP pu,id,mul_le_mul_of_nonneg_left cmp hD.le]
  linarith only [bd,(div_le_iff₀ pos).mp big]

end
end PathPair
