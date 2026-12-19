import Conjectures.CostelloFlat
import Mathlib.Order.Interval.Finset.Fin

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

variable {k : ℕ}

def redness (χ : Fin n → Bool) := ∑ j, red χ j

theorem redness_bounds (χ : Fin n → Bool) :
    0 ≤ redness χ ∧ redness χ ≤ n := by
  refine ⟨sum_nonneg fun i _ => (red_ok χ i).1,?_⟩
  exact (sum_le_sum (fun i _ => (red_ok χ i).2)).trans (by simp)

theorem flat_total (hf : Flat a k) (n : ℕ) : (total a n:ℝ) = (n:ℝ)^k := by
  have h := hf (fun _ : Fin n => 1) (by simp)
  simpa [OddEquation.count,← sum_filter,total,solutions] using h

theorem flat_score [Nonempty I] (hf : Flat a k) (χ : Fin n → Bool) :
    (score a χ:ℝ) = redness χ ^ k + ((n:ℝ)-redness χ)^k := by
  rw [← obj_binary,objective,hf (red χ) (by intro j;unfold red;split <;> simp),
    hf (other (red χ)) (by intro j;unfold other red;split <;> simp)]
  simp [other,redness,sum_sub_distrib]

theorem split_red (hn : 0 < n) :
    ∃ χ : Fin n → Bool, redness χ ≤ (n:ℝ)/2+1 ∧ (n:ℝ) - redness χ ≤ (n:ℝ)/2+1 := by
  let p : Fin n := ⟨n/2,by omega⟩
  let χ := fun j : Fin n => decide (j < p)
  have hr : redness χ = ((n/2:ℕ):ℝ) := by
    have hh : univ.filter (fun j => j < p) = Iio p := by ext;simp
    simp only [redness,red,χ,decide_eq_true_eq,← sum_filter,hh,sum_const,nsmul_eq_mul,
      mul_one,Fin.card_Iio,p]
  refine ⟨χ,?_⟩
  rw [hr]
  have h1 : 2 * ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h2 : (n:ℝ) ≤ 2 * ((n/2:ℕ):ℝ) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  constructor <;> linarith

end
end Costello
