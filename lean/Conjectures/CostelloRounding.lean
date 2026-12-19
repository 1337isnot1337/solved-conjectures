import Conjectures.CostelloBinary
import Conjectures.CostelloRepeats

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def objective (a : I → ℤ) (f : Fin n → ℝ) :=
  OddEquation.count a f + OddEquation.count a (other f)

theorem obj_sum (a : I → ℤ) (f : Fin n → ℝ) :
    objective a f = ∑ x ∈ solutions a n, bothAt f x := by
  simp only [objective,OddEquation.count,solutions,bothAt,singleColor,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem obj_split (a : I → ℤ) (f : Fin n → ℝ) :
    objective a f = injectiveCount a f + ∑ x ∈ repeats a n, bothAt f x := by
  rw [obj_sum,injectiveCount,repeats,sum_filter_add_sum_filter_not]

theorem obj_binary [Nonempty I] (a : I → ℤ) (χ : Fin n → Bool) :
    objective a (red χ) = score a χ := by
  rw [obj_sum]
  simp only [both_eval,← sum_filter,score,monoSet,sum_const,nsmul_eq_mul,mul_one]

theorem round_least (ha : Rich a) {f : Fin n → ℝ} (hf : weights f) :
    (least a n:ℝ) ≤ objective a f + (Fintype.card I:ℝ)^2 * n^(Fintype.card I-1-1) := by
  have : Nonempty I := ⟨ha.choose⟩
  obtain ⟨χ,hχ⟩ := exact_choice hf a
  have hr : (∑ x ∈ repeats a n, bothAt (red χ) x) ≤ ((repeats a n).card:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => ?_).trans (by simp)
    rw [both_eval];split <;> simp
  have h0 : 0 ≤ ∑ x ∈ repeats a n, bothAt f x := by
    apply sum_nonneg;intro x _
    exact add_nonneg (prod_nonneg fun i _ => (hf _).1)
      (prod_nonneg fun i _ => sub_nonneg.mpr (hf _).2)
  have hs := repeats_le ha n
  have hs' : ((repeats a n).card:ℝ) ≤ (Fintype.card I:ℝ)^2 * n^(Fintype.card I-1-1) := by
    exact_mod_cast hs
  refine (Nat.cast_le.mpr (least_le a χ)).trans ?_
  rw [← obj_binary,obj_split,obj_split]
  linarith

end
end Costello
