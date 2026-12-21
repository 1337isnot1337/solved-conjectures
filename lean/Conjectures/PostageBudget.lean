import Conjectures.PostageExceptions

namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


def cost (h Q : ℕ) := 2*(2*h) + (2*h^2+h+8)*(Q+1)^2*(2*h)
def threshold (h Q : ℕ) := max (2*Q) (cost h Q * (2*Q)^h)

theorem ratio_budget (hh : 0 < h) (hq : 0 < Q) (hk : threshold h Q ≤ k) :
    cost h Q * k^(h-1) ≤ (k/Q)^h := by
  have hu := (max_le_iff.mp hk).1
  have hv := (max_le_iff.mp hk).2
  have hr := Nat.mod_lt k hq
  have he := Nat.div_add_mod k Q
  have ht : k ≤ 2*Q*(k/Q) := by rw [mul_assoc];omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < 2*Q by omega) h)
  calc
    _ = (cost h Q * (2*Q)^h)*k^(h-1) := by ring
    _ ≤ k * k^(h-1) := Nat.mul_le_mul_right _ hv
    _ = k^h := by rw [← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ (2*Q*(k/Q))^h := Nat.pow_le_pow_left ht _
    _ = _ := mul_pow _ _ _

variable {U b : ℕ} {D : Finset (Fin U)}

theorem exception_budget (hh : 0 < h) (hq : 0 < Q) (hk : threshold h Q ≤ k)
    (hb : 0 < b) (hd : d ≤ h^2*k^(h-1)) (hD : D.card ≤ (2*d+h+8)*(Q+1)^2*b^h) :
    (exceptions h n (b^h) D).card ≤ (k/Q*b)^h := by
  have ht := (max_le_iff.mp hk).1
  have hp : 1 ≤ k^(h-1) := pow_pos (show 0 < k by omega) (h-1)
  have h1 : b^h+1 ≤ 2*k^(h-1)*b^h := by
    have hm := Nat.mul_le_mul_right (b^h) hp
    have hz := pow_pos hb h
    rw [mul_assoc]
    omega
  have h2 : 2*d+h+8 ≤ (2*h^2+h+8)*k^(h-1) := by
    have hm := Nat.mul_le_mul_left (h+8) hp
    rw [add_mul,add_mul,mul_assoc]
    rw [mul_one,add_mul] at hm
    omega
  rw [mul_pow]
  refine (exceptions_count _ _ _ _).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _
    (hD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))))).trans ?_
  exact le_trans (le_of_eq (by unfold cost;ring)) (Nat.mul_le_mul_right _ (ratio_budget hh hq hk))

end
end Postage.Place
