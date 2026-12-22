import Conjectures.Erdos1032UpperDefs

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


def price (n k m : ℕ) := (2*m+24*n)*9^(m/k)

variable {u m : ℕ}

theorem price_base (n k m : ℕ) : 24*n ≤ price n k m := by
  have pos : 1 ≤ 9^(m/k) := Nat.pow_pos (by decide)
  exact (show 24*n ≤ 2*m+24*n by omega).trans (Nat.le_mul_of_pos_right _ pos)

theorem price_strict (n k : ℕ) (lt : u < m) :
    price n k u + 2 ≤ price n k m := by
  have pos : 1 ≤ 9^(u/k) := Nat.pow_pos (by decide)
  have ex : 9^(u/k) ≤ 9^(m/k) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right lt.le)
  unfold price
  refine (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right 2 pos)).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul (by omega) ex

theorem price_factor (n : ℕ) (pk : 0 < k) (step : u+k ≤ m) :
    price n k u ≤ price n k m / 9 := by
  have gap : u/k + 1 ≤ m/k := by
    rw [Nat.le_div_iff_mul_le pk,add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self u k) le_rfl).trans step
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 9)]
  unfold price
  rw [mul_assoc,← pow_succ]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) gap)

theorem price_upper (I : Finset (ID n)) (f : ID n → Paint n) (k : ℕ) :
    price n k (mass I f) ≤ 30*n*9^(3*n/k) := by
  have h := mass_size I f
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h))
end
end Erdos1032.Upper
