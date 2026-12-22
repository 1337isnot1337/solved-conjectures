import Conjectures.CostelloCarry
import Conjectures.CostelloCube
import Mathlib.Tactic.Positivity

namespace Costello
open Finset
noncomputable section

open Filter
variable {h : ℕ}

def modulus (D n : ℕ) := D*n+1
instance (D n : ℕ) : NeZero (modulus D n) := ⟨Nat.succ_ne_zero _⟩

def nextN (n m t : ℕ) : ℕ := n + t*(m-n)

theorem modulus_line (D : ℕ) {n m : ℕ} (h : n < m) (t : ℕ) :
    (modulus D (nextN n m t):ℤ) = line (modulus D n) (modulus D m) t := by
  unfold modulus nextN line
  push_cast [Nat.cast_sub h.le]
  ring

abbrev Aff (h : ℕ) := ℤ × (Fin h → ℤ)

def evaluate {q : ℕ} (v : Aff h) (α : Fin h → ZMod q) : ZMod q :=
  v.1 + ∑ i, (v.2 i:ZMod q)*α i

def raw (v : Aff h) (α : Fin h → ℤ) : ℤ := v.1 + ∑ i, v.2 i * α i

theorem evaluate_cast {q : ℕ} (v : Aff h) (α : Fin h → ℤ) :
    evaluate v (fun i => (α i:ZMod q)) = (raw v α : ZMod q) := by
  simp [evaluate,raw]

theorem raw_bound (v : Aff h) {q : ℕ} [NeZero q] (α : Fin h → ZMod q) :
    |raw v (fun i => ((α i).val:ℤ))| ≤ (|v.1| + ∑ i, |v.2 i|) * (q:ℤ) := by
  rw [raw,add_mul,sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · have hp : (1:ℤ) ≤ q := by exact_mod_cast NeZero.pos q
    exact le_mul_of_one_le_right (abs_nonneg _) hp
  · apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (α i).val_lt.le) (abs_nonneg _)

theorem raw_line (v : Aff h) (α β : Fin h → ℤ) (t : ℕ) :
    raw v (fun i => line (α i) (β i) t) = line (raw v α) (raw v β) t := by
  unfold line raw
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (v.2 _) (t:ℤ),← mul_sum]
  simp_rw [mul_sub,sum_sub_distrib]
  ring

end
end Costello
