import Conjectures.MooreFactorPoly
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-! The sum of squared roots is an integer, including for a linear factor. -/

namespace MooreGap.Factor
open Finset Polynomial
noncomputable section

private theorem sum_square (s : Multiset ℝ) :
    (s.map (fun x => x^2)).sum = s.sum^2 - 2*s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.esymm_of_card_lt (by simp : (0 : Multiset ℝ).card < 2)]
    simp
  | cons a s ih =>
    have he : (a ::ₘ s).esymm 2 = s.esymm 2 + a*s.sum := by
      rw [Multiset.esymm,Multiset.powersetCard_cons,Multiset.powersetCard_one,
        Multiset.map_add,Multiset.sum_add,Multiset.map_map,Multiset.map_map]
      simp only [Function.comp_apply,Multiset.prod_cons,Multiset.prod_singleton]
      have hm := Multiset.sum_map_mul_left (f := id) (a := a) (s := s)
      rw [Multiset.map_id] at hm
      exact congrArg (s.esymm 2 + ·) hm
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih,he]
    ring

variable {p : ℤ[X]} {S : Finset ℝ}

theorem Record.pairs (h : Record p S) : ∃ z : ℤ, S.val.esymm 2 = (z:ℝ) := by
  let q := p.map (Int.castRingHom ℝ)
  by_cases small : q.natDegree < 2
  · have few : S.val.card < 2 := by rw [← h.roots,← h.splits.natDegree_eq_card_roots]; exact small
    exact ⟨0,by rw [Multiset.esymm_of_card_lt few,Int.cast_zero]⟩
  have two : q.natDegree - (q.natDegree - 2) = 2 := by omega
  have eq := coeff_eq_esymm_roots_of_splits h.splits (Nat.sub_le q.natDegree 2)
  rw [two,(h.monic.map _).leadingCoeff,h.roots,coeff_map] at eq
  refine ⟨p.coeff (q.natDegree-2),?_⟩
  simpa using eq.symm

theorem Record.squares (h : Record p S) : ∃ t : ℤ, ∑ x ∈ S, x^2 = (t:ℝ) := by
  obtain ⟨t,ht⟩ := h.valid.trace
  obtain ⟨z,hz⟩ := h.pairs
  have tr : S.val.sum = (t:ℝ) := by
    change (S.val.map id).sum = _ at ht
    rwa [Multiset.map_id] at ht
  refine ⟨t^2-2*z,?_⟩
  change (S.val.map (fun x => x^2)).sum = _
  rw [sum_square,tr,hz]
  push_cast
  rfl

end
end MooreGap.Factor
