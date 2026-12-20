import Conjectures.PathPairMainScale

/-! Integer choices for the group and list sizes, access cutoff and radix. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

theorem counts (h : Scale n u σ δ t κ) :
    ∃ b r J Q, Counts n b r J Q u σ := by
  let b := ⌈u^8⌉₊
  have pu := h.pu
  have pD := h.pD
  have ps := h.slack
  have pb : 0 < (b:ℝ) := by unfold b; positivity
  let v := (1+10*σ)*D n/(2*b)
  refine ⟨b,⌈D n/u^12⌉₊,⌈σ*D n⌉₊,⌈v⌉₊,Nat.le_ceil _,?_,
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _),?_,Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by positivity)).le,(div_le_iff₀' (by positivity)).mp (Nat.le_ceil _),?_⟩
  · unfold b
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ u^8),one_le_pow₀ h.one (n:=8)]
  · have fit : 1 ≤ D n/u^12 := (one_le_div (by positivity)).mpr (h.pow (by decide))
    rw [← le_div_iff₀ (by positivity),mul_div_assoc]
    linarith only [fit,Nat.ceil_lt_add_one (by positivity : 0 ≤ D n/u^12)]
  · have cost := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (by unfold v; positivity : 0 ≤ v)).le
      (by positivity : 0 ≤ 2*(b:ℝ))
    rw [mul_add,mul_one,show 2*(b:ℝ)*v = (1+10*σ)*D n by
      unfold v
      field_simp] at cost
    exact cost

end
end PathPair.Tuning
