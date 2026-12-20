import Conjectures.UlamOddHighKernel

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

theorem gain {b z : ℕ} {D : ℝ} (hd : 0 < d) (pb : 0 < b) (pz : 0 < z)
    (sz : z ≤ (d*b)^d) (one : 1 ≤ D) :
    D + 2*log z ≤ (1+2*(d:ℝ)^2)*b*D := by
  have lo : (1:ℝ) ≤ b := by exact_mod_cast pb
  have cmp : log z ≤ (d:ℝ)^2*b := by
    apply (log_le_log (by positivity) (show (z:ℝ) ≤ ((d:ℝ)*b)^d by exact_mod_cast sz)).trans
    rw [log_pow,sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have y : D ≤ (b:ℝ)*D := le_mul_of_one_le_left (by linarith) lo
  have k : (d:ℝ)^2*b ≤ (d:ℝ)^2*b*D := le_mul_of_one_le_right (by positivity) one
  linarith only [cmp,y,k]

theorem blossom {z : ℕ} (hd : 0 < d) (pz : 0 < z) :
    ∃ b : ℕ, 0 < b ∧ b ≤ z ∧ z ≤ (d*b)^d ∧ (d*(b-1))^d < z := by
  have big : z ≤ (d*z)^d := by
    have w : z ≤ d*z := Nat.le_mul_of_pos_left _ hd
    exact w.trans (le_self_pow₀ (Nat.mul_pos hd pz) hd.ne')
  have ex : ∃ b, z ≤ (d*b)^d := ⟨z,big⟩
  let b := Nat.find ex
  have spec : z ≤ (d*b)^d := Nat.find_spec ex
  have pb : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_pow hd.ne'] at spec
    omega
  exact ⟨b,pb,Nat.find_min' ex big,spec,lt_of_not_ge (Nat.find_min ex (show b-1 < b by omega))⟩

theorem earn {b z k : ℕ} {D x y : ℝ} (hd : 0 < d)
    (pb : 0 < b) (pz : 0 < z) (sz : z ≤ (d*b)^d) (one : 1 ≤ D)
    (cost : x * (1+2*(d:ℝ)^2) ≤ y)
    (raw : y / (D + 2*log z) ≤ (k:ℝ)) : ⌈x/D⌉₊ ≤ k*b := by
  have p := log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast pz)
  have l := (div_le_iff₀ (by linarith : 0 < D + 2*log z)).mp raw
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*(d:ℝ)^2 by positivity)
  calc
    _ = x * (1+2*(d:ℝ)^2) := mul_comm _ _
    _ ≤ k*(D + 2*log z) := cost.trans l
    _ ≤ k*((1+2*(d:ℝ)^2)*b*D) := mul_le_mul_of_nonneg_left
      (gain hd pb pz sz one) (by positivity)
    _ = _ := by ring

end
end Ulam.Odd
