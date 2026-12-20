import Conjectures.UlamSupportLemma

/-! An elementary telescoping bound selects many centres of high original degree, without imposing an ordering of ties. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}


theorem centre_increment {x r : ℝ} (one : 1 ≤ x) (hr : 0 ≤ r) :
    r/4*(1-1/x) + r/(8*x^2) ≤ r/4*(1-1/(x+1)) := by
  have hx : 0 < x := by linarith
  rw [← sub_nonneg,show r/4*(1-1/(x+1)) - (r/4*(1-1/x) + r/(8*x^2)) =
    r*(x-1)/(8*x^2*(x+1)) by field_simp; ring]
  exact div_nonneg (mul_nonneg hr (sub_nonneg.mpr one)) (by positivity)

omit [DecidableEq V] in
theorem centre_selection (S : Finset V) (f : V → ℝ) {r : ℝ}
    (pos : 0 < r) (large : r/4 ≤ ∑ x ∈ S, f x) :
    ∃ J ⊆ S, 0 < J.card ∧ ∀ x ∈ J, r/(8*(J.card:ℝ)^2) ≤ f x := by
  by_contra! none
  have bound (U : Finset V) (sub : U ⊆ S) :
      ∑ x ∈ U, f x ≤ r/4*(1-1/((U.card:ℝ)+1)) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases e : U = ∅
      · simp [e]
      have h := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      obtain ⟨x,hx,small⟩ := none U sub h
      have eq : ((U.erase x).card:ℝ) + 1 = U.card := by
        exact_mod_cast card_erase_add_one hx
      have prev := ih (U.erase x) (erase_ssubset hx) ((erase_subset x U).trans sub)
      rw [eq] at prev
      rw [← sum_erase_add _ f hx]
      refine (add_le_add prev small.le).trans ?_
      exact centre_increment (by exact_mod_cast h) pos.le
  have h := large.trans (bound S (Subset.refl _))
  have goal : 0 < r/4*(1/((S.card:ℝ)+1)) := by positivity
  linarith only [h,goal]

end
end Ulam.Duo
