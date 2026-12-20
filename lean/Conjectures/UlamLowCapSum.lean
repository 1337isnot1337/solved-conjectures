import Conjectures.UlamLowHOne
import Conjectures.UlamLowHTwo

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

def unitCost (k : ℕ) := (800:ℝ) + 400*800^(k-1) + 200*200^(k-1)
def totalCost (k : ℕ) := (k:ℝ)*(4^k*(k*unitCost k))

theorem total_pos (hk : 4 ≤ k) : 0 < totalCost k := by
  have p : 0 < k := by omega
  unfold totalCost unitCost
  positivity

theorem cap_sum (g : Good k n m) (raw : Raw m i S) :
    k*rate S (yCost n m) (xCost n m i) (pairCost n m i) ≤ totalCost k/(s m*log n) := by
  have total (j : Fin k) :
      bill S (yCost n m) (xCost n m i) (pairCost n m i) j ≤ unitCost k/(s m*log n) := by
    rw [bill,unitCost,add_div,add_div]
    exact add_le_add (add_le_add le_rfl (cost_one g raw j)) (cost_two g raw j)
  unfold rate totalCost
  rw [mul_div_assoc,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun j _ => total j)

theorem price_piece (g : Good k n m) (raw : Raw m i S)
    {F : System (Fin n)}
    (one : 1 ≤ k * rate S (yCost n m) (xCost n m i) (pairCost n m i)*F.card) :
    (totalCost k)⁻¹*s m*log n ≤ F.card := by
  have ps := g.ps
  have pl := g.pl
  have p := total_pos g.hk
  have t := one.trans (mul_le_mul_of_nonneg_right (cap_sum g raw) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at t
  rwa [mul_assoc,inv_mul_le_iff₀ p]

end
end Ulam.Low
