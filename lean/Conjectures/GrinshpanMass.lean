import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

theorem weight_pos (hp : 3 ≤ p) (j : ℕ) : 0 < W p j := by
  have hm : 0 < mass (p-1) j := by
    rw [mass_eq (by omega : 0 < p-1)]
    exact Nat.choose_pos (by omega)
  have : 0 < p := by omega
  unfold W
  positivity

theorem next_weight (hp : 3 ≤ p) (j : ℕ) :
    W p (j+1) * (j+1) = W p j * (2*(p:ℚ)-2+j) := by
  let n := 2*(p-1)+j-1
  have h := Nat.add_one_mul_choose_eq n j
  have hn : (↑(n+1) : ℚ) = 2*(p:ℚ)-2+j := by
    rw [show n+1=2*p-2+j by unfold n; omega]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2*p)]
    ring
  rw [W,W,mass_eq (by omega : 0 < p-1),mass_eq (by omega : 0 < p-1),
    show 2*(p-1)+(j+1)-1=n+1 by unfold n; omega,← hn]
  have ht := congrArg (Nat.cast (R:=ℚ)) h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ht ⊢
  rw [mul_assoc,← ht]
  change (p:ℚ) * ((n+1:ℚ) * n.choose j) = p * (n.choose j:ℚ) * (n+1:ℚ)
  ring

theorem growing (hp : 3 ≤ p) (j : ℕ) : W p j ≤ W p (j+1) := by
  have hg : (3:ℚ) ≤ p := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℚ)+1 by positivity)
  rw [next_weight hp]
  exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos hp j).le

theorem zero_cost (hp : 3 ≤ p) (j : ℕ) :
    zeroBound p j / W p (j+1) ≤ 1 / W p j := by
  have hg : (3:ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (weight_pos hp _) (weight_pos hp _),one_mul,zeroBound]
  split
  · rw [zero_mul]
    exact (weight_pos hp _).le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (j:ℚ)+1),next_weight hp]
  rw [mul_comm _ (W p j)]
  exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (j:ℚ) by positivity]) (weight_pos hp j).le

end
end Grinshpan.Scalar
