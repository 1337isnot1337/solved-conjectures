import Conjectures.GrinshpanMass

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

/-- Two leading zeroes let the third difference at j+1 include j=0,1. -/
def pad (u : ℕ → ℚ) : ℕ → ℚ
  | 0 | 1 => 0
  | n+2 => u n

def bin (a : ℕ) := pad fun j => (rise a j : ℚ)

theorem pascal (a j : ℕ) :
    bin (a+1) (j+1) - bin (a+1) j = bin a (j+1) := by
  match j with
  | 0 => simp [bin,pad]
  | 1 => simp [bin,pad,rise_eq]
  | j+2 =>
    simp only [bin,pad,rise_eq,← Nat.add_assoc]
    rw [show a+1+j=a+j+1 by omega,Nat.choose_succ_succ]
    push_cast
    ring

theorem third (hp : 3 ≤ p) (j : ℕ) :
    bin (2*p) (j+3) - 3 * bin (2*p) (j+2) + 3 * bin (2*p) (j+1) - bin (2*p) j =
      mass (p-1) (j+1) := by
  let a := 2*p-3
  have he : (mass (p-1) (j+1) : ℚ) = bin a (j+3) := by
    change (mass (p-1) (j+1) : ℚ) = (rise a (j+1) : ℚ)
    rw [mass,ite_eq_right (by omega : p-1 ≠ 0),show 2*(p-1)-1=a by unfold a; omega]
  rw [he,show 2*p=a+3 by unfold a; omega]
  linarith only [pascal (a+2) j,pascal (a+2) (j+1),pascal (a+2) (j+2),
    pascal (a+1) (j+1),pascal (a+1) (j+2),pascal a (j+2)]

theorem h_eq (p j : ℕ) :
    h p j = pad (H p) (j+2) - 2 * pad (H p) (j+1) + pad (H p) j := by
  match j with
  | 0 | 1 => simp [h,pad]
  | j+2 => simp [h,pad,show 1 ≤ j+2 by omega]

theorem H_mul (hp : 3 ≤ p) (j : ℕ) :
    ((p:ℚ)+j-2)*pad (H p) j = p*bin (2*p) j := by
  match j with
  | 0 | 1 => simp [pad,bin]
  | j+2 =>
    have : (0:ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    simp only [pad,H,bin,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [show (p:ℚ)+(j+2)-2=p+j by ring,mul_div_cancel₀ _ (by positivity)]

end
end Grinshpan.Scalar
