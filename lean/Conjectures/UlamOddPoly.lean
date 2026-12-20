import Conjectures.UlamOddDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

open Polynomial

variable [Fact b.Prime]

def poly (f : Fin d → ZMod b) : Polynomial (ZMod b) :=
  ∑ i, C (f i) * X ^ (i:ℕ)

theorem poly_coeff (f : Fin d → ZMod b) (i : Fin d) :
    (poly f).coeff i = f i := by
  rw [poly,finsetSum_coeff,sum_eq_single i]
  · simp only [coeff_C_mul_X_pow,ite_true]
  · intro j _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (fun eq => h (Fin.ext eq.symm))]
  · simp

theorem poly_degree (hd : 0 < d) (f : Fin d → ZMod b) : (poly f).natDegree < d := by
  have h : (poly f).natDegree ≤ d-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

theorem few_agree (hd : 0 < d) (ι : Fin s ↪ ZMod b) {f g : Fin d → ZMod b} (neq : f ≠ g) :
    (univ.filter fun i : Fin s => (poly f).eval (ι i) = (poly g).eval (ι i)).card < d := by
  have np : poly f - poly g ≠ 0 := by
    intro h
    apply neq
    funext i
    rw [← poly_coeff f i,← poly_coeff g i,sub_eq_zero.mp h]
  have sub : (univ.filter fun i : Fin s => (poly f).eval (ι i) =
      (poly g).eval (ι i)).map ι ⊆ (poly f - poly g).roots.toFinset := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    rw [Multiset.mem_toFinset,mem_roots np,IsRoot,eval_sub]
    exact sub_eq_zero.mpr (mem_filter.mp hi).2
  have h := card_le_card sub
  rw [card_map] at h
  exact lt_of_le_of_lt ((h.trans (Multiset.toFinset_card_le _)).trans (card_roots' _))
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (poly_degree hd f) (poly_degree hd g)))

end
end Ulam.Odd.Construction
