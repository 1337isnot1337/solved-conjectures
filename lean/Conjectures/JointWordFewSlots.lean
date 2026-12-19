import Conjectures.JointWordMissSlot

/-! The event of seeing too few slots is bounded by the probability
of missing at least one of the first k+1 slots. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

def fewTest (k n : ℕ) (w : Reading (Fin n) m) := ticket (Few k w.1)

theorem abs_total {F : Fin n → ℝ} (h : ∀ j, |F j| ≤ M) : |∑ j, F j| ≤ n * M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h j).trans_eq ?_)
  simp

theorem few_prob (k n : ℕ) (hx : GoodMass x) (v : ℕ → ZMod m) :
    |draw (fewTest k n) (x,v)| ≤ ∑ i : Fin (k+1), (1 - x i.val) ^ n := by
  let A := fun w : Fin n → ℕ => ticket (Few k (relationOf w))
  let F := fun (i : Fin (k+1)) (w : Fin n → ℕ) => ticket (∀ j, w j ≠ i.val)
  have hF (i w) : |F i w| ≤ 1 := ticket_abs _
  have hb (w) : |A w| ≤ (∑ i, F i w) + 0 := by
    rw [add_zero,abs_of_nonneg (show 0 ≤ A w from (ticket_range _).1)]
    have hn (j) (_ : j ∈ univ) : 0 ≤ F j w := (ticket_range _).1
    by_cases h : Few k (relationOf w)
    · obtain ⟨i,hi⟩ := absent_slot h
      refine le_trans ?_ (single_le_sum hn (mem_univ i))
      simp [F,A,ticket,h,hi]
    simpa only [A,ticket,ite_eq_right h] using sum_nonneg hn
  have ht := weight_abs_le (sample_weight hx n) (M := 1) (A := A) (fun _ => ticket_abs _)
    (fun w => abs_total fun i => hF i w) hb
  rw [weight_total (sample_weight hx n) hF,add_zero] at ht
  exact ht.trans_eq (sum_congr rfl fun i _ => miss_prob hx i.val n)

end
end FerayNonpower.Joint
