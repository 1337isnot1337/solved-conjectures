import Conjectures.UlamPairLabels

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

omit [DecidableEq V] in
/-- Count each column once per nonempty level. -/
theorem layer_count (cap : ∀ e ∈ R, (g e).card ≤ s) :
    ∑ j ∈ range s, (R.filter fun e => j+1 ≤ (g e).card).card =
      ∑ e ∈ R, (g e).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  have eq : (range s).filter (fun j => j+1 ≤ (g e).card) = range (g e).card := by
    ext j
    simp only [mem_filter,mem_range]
    have := cap e he
    omega
  rw [eq,card_range]

/-- Telescope instead of losing a logarithm in a uniform threshold choice. -/
theorem tier (f : ℕ → ℕ) (hm : 0 < m) (total : m ≤ 54 * ∑ j ∈ range s, f j) :
    ∃ j ∈ range s, m ≤ 216*(j+1)^2*f j := by
  by_contra! bad
  let w (j : ℕ) := (m:ℝ)/(j+1)
  have step (j : ℕ) (hj : j ∈ range s) : (108:ℝ)*f j ≤ w j - w (j+1) := by
    have h : 216*((j:ℝ)+1)^2*f j < m := by exact_mod_cast bad j hj
    unfold w
    push_cast
    field_simp
    nlinarith [show 0 ≤ (j:ℝ)*(j+1)*f j by positivity]
  have l := sum_le_sum step
  rw [← mul_sum,sum_range_sub'] at l
  have b : (m:ℝ) ≤ 54 * ∑ j ∈ range s, (f j:ℝ) := by exact_mod_cast total
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have a : 0 ≤ w s := by unfold w; positivity
  rw [show w 0 = m by simp [w]] at l
  linarith

end Pairs

end
end Ulam
