import Conjectures.MooreFactorPoly
import Conjectures.MooreRootsBasic

/-! Restricting a root multiset to the complement of a polynomial zero set
retains or removes each irreducible factor as a whole. -/

namespace MooreGap.Det
open Polynomial Finset
noncomputable section

def test (z : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | m+2 => X * test z (m+1) - C (z:ℚ) * test z m

theorem eval_test (z m : ℕ) (x : ℝ) : aeval x (test z m) = Roots.P (z:ℝ) m x := by
  induction m using Nat.twoStepInduction with
  | zero => simp [test,Roots.P_zero]
  | one => simp [test,Roots.P_one]
  | more m ih jh => simp [test,Roots.P_step,ih,jh]

variable {p : ℤ[X]} {S : Finset ℝ}

theorem root_rat (h : Factor.Record p S) {x : ℝ} (hx : x ∈ S) :
    aeval x (p.map (Int.castRingHom ℚ)) = 0 := by
  have e : (p.map (Int.castRingHom ℝ)).IsRoot x := by
    apply (mem_roots (h.monic.map _).ne_zero).mp
    rw [h.roots]
    exact hx
  rw [← eval_map_algebraMap,Polynomial.map_map,show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℝ from Subsingleton.elim _ _]
  exact e

theorem dichotomy (h : Factor.Record p S) (q : ℚ[X]) :
    (∀ x ∈ S, aeval x q ≠ 0) ∨ (∀ x ∈ S, aeval x q = 0) := by
  have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    h.monic.isPrimitive).mp h.irreducible
  rcases hi.isCoprime_or_dvd q with ⟨a,b,eq⟩|dvd
  · left
    intro x hx bad
    have t := congrArg (aeval x) eq
    simp only [map_add,map_mul,root_rat h hx,bad,mul_zero,add_zero,map_one] at t
    exact zero_ne_one t
  · exact Or.inr fun _ hx => aeval_eq_zero_of_dvd_aeval_eq_zero dvd (root_rat h hx)

end
end MooreGap.Det
