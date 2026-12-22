import Conjectures.MooreFactorBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The logarithm of the discriminant charges each ordered pair of
roots in the same cluster. The diagonal contributes no logarithm. -/

namespace MooreGap.Limit
open Finset Real
open scoped Classical
noncomputable section

theorem log_budget {S : Finset ℝ} (valid : Factor.Valid S) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, log |x-y| := by
  have nz (x : ℝ) (y : ℝ) (hy : y ∈ S.erase x) : |x-y| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_mem_erase hy).symm)
  have h := log_nonneg valid.discr
  rw [log_prod (fun x _ => prod_ne_zero_iff.mpr (nz x))] at h
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro x hx
  rw [log_prod (nz x)]
  simpa using sum_erase_add S (fun y => log |x-y|) hx

variable {k : ℕ}

def count (S : Finset ℝ) (bin : ℝ → Fin k) (i : Fin k) : ℝ :=
  ((S.filter fun x => bin x = i).card : ℝ)

theorem total (S : Finset ℝ) (bin : ℝ → Fin k) :
    ∑ i, count S bin i = S.card := by
  simpa [count] using sum_fiberwise_of_maps_to
    (s:=S) (t:=univ) (g:=bin) (fun _ _ => mem_univ _) (fun _ => (1:ℝ))

theorem pairs (S : Finset ℝ) (bin : ℝ → Fin k) :
    ∑ x ∈ S, count S bin (bin x) = ∑ i, count S bin i ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (g:=bin) (t:=univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  rw [sum_congr (s₂:=S.filter fun x => bin x = i) rfl
    (g:=fun _ => count S bin i) (fun x hx => by rw [(mem_filter.mp hx).2])]
  rw [sum_const,nsmul_eq_mul,sq]
  rfl

end
end MooreGap.Limit
