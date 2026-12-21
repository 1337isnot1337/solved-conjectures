import Conjectures.MooreNonlinearIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Garbe's shifted determinant. For an integral linear factor the
shift 2x+1 is an odd integer. For a nonlinear factor its product
is a nonzero integral resultant. -/

namespace MooreGap.Price
open Polynomial Finset Real

theorem factor {p : ℤ[X]} {S : Finset ℝ} (h : Factor.Record p S) :
    1 ≤ ∏ x ∈ S, |2*x+1| := by
  by_cases hs : 2 ≤ S.card
  · simpa using Nonlinear.linear_product h hs (by decide : (2:ℤ) ≠ 0) (-1)
  have pos := card_pos.mpr h.valid.nonempty
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨z,hz⟩ := h.valid.trace
  rw [sum_singleton] at hz
  rw [prod_singleton,hz]
  exact_mod_cast Int.one_le_abs (by omega : 2*z+1 ≠ 0)

theorem all_factors (T : Multiset (ℤ[X] × Finset ℝ)) (h : ∀ t ∈ T, Factor.Record t.1 t.2) :
    1 ≤ (((T.map fun t : ℤ[X] × Finset ℝ => t.2.val).sum).map fun x => |2*x+1|).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons q T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.prod_add]
    exact one_le_mul_of_one_le_of_one_le (factor (h q (Multiset.mem_cons_self _ _)))
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))

theorem determinant {V : Type} [Fintype V] {vals : V → ℝ} {p : ℤ[X]}
    (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = univ.val.map vals) :
    (∀ i, 2*vals i+1 ≠ 0) ∧ 0 ≤ ∑ i, log |2*vals i+1| := by
  obtain ⟨T,hT,_,eq⟩ := Factor.decompose hm sp
  have h := all_factors T hT
  rw [← eq,roots,Multiset.map_map] at h
  change 1 ≤ ∏ i, |2*vals i+1| at h
  have nz := prod_ne_zero_iff.mp (zero_lt_one.trans_le h).ne'
  refine ⟨fun i => abs_ne_zero.mp (nz i (mem_univ _)),?_⟩
  rw [← log_prod nz]
  exact log_nonneg h

end MooreGap.Price
