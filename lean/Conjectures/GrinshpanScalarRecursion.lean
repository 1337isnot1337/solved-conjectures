import Conjectures.GrinshpanDifferences

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

theorem recurrence (hp : 3 ≤ p) (j : ℕ) :
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j := by
  have h0 := H_mul hp j
  have h1 := H_mul hp (j+1)
  have h2 := H_mul hp (j+2)
  have h3 := H_mul hp (j+3)
  have ht := congrArg ((p:ℚ) * ·) (third hp j)
  rw [h_eq,h_eq,d,W,e]
  push_cast [Nat.cast_sub (by omega : 2 ≤ p)] at *
  change ((p:ℚ)+(j+1)) * (pad (H p) (j+3) - 2 * pad (H p) (j+2) + pad (H p) (j+1)) = _
  linarith only [h0,h1,h2,h3,ht]

theorem h_start (hp : 3 ≤ p) : h p 0 = 1 := by
  have : (0:ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  simp [h,H,rise_eq,this.ne']

theorem initial (hp : 3 ≤ p) : W p 0 = p := by
  rw [W,mass_eq (by omega : 0 < p-1)]
  simp

theorem e_pos (hp : 3 ≤ p) (j : ℕ) : 0 < e p j := by
  rw [e]
  exact_mod_cast (by omega : 0 < p-2+j)

theorem d_pos (hp : 3 ≤ p) (j : ℕ) : 0 < d p j := by
  rw [d]
  exact_mod_cast (by omega : 0 < p+j)

theorem h_pos (hp : 3 ≤ p) (j : ℕ) : 0 < h p j := by
  induction j with
  | zero => rw [h_start hp]; norm_num
  | succ j ih =>
    apply pos_of_mul_pos_right _ (d_pos hp (j+1)).le
    rw [recurrence hp]
    exact add_pos (weight_pos hp _) (mul_pos (e_pos hp _) ih)

theorem h_le (hp : 3 ≤ p) (j : ℕ) : p*h p j ≤ W p j := by
  induction j with
  | zero => rw [h_start hp,initial hp,mul_one]
  | succ j ih =>
    apply le_of_mul_le_mul_left _ (d_pos hp (j+1))
    have he := mul_le_mul_of_nonneg_left ih (e_pos hp j).le
    have hW := next_weight hp j
    have ht := mul_nonneg (show 0 ≤ (p:ℚ) by positivity) (weight_pos hp j).le
    rw [mul_left_comm,recurrence hp]
    simp only [d,e,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_one,Nat.cast_ofNat] at *
    linarith only [hW,ht,he]

end
end Grinshpan.Scalar
