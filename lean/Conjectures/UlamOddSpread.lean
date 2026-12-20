import Conjectures.UlamOddBudget
import Conjectures.UlamOddClosure
import Conjectures.UlamOddGenerate

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

theorem forcing {X : Finset ℕ} {f : Rule r} (eq : r = d+q+1) (le : q ≤ d)
    (miss : q ∉ X) (act : Rule.Active r X f) :
    ∃ S, Rule.cl f S = univ ∧ S.card = d := by
  have gap (S) (c : Rule.Closed f S) : S.card ≠ q := by
    intro e
    obtain ⟨x,out,j⟩ := act S (by omega) (by rwa [e])
    exact out (c S (Subset.refl _) _ j)
  obtain ⟨S,l,gen⟩ := Rule.generate f eq le gap
  exact Rule.widen gen l (by omega)

theorem covered {A : System (Fin n)} {X : Finset ℕ} {C} {b : ℕ}
    (a : Uniform r A) (eq : r = d+q+1) (le : q ≤ d) (miss : q ∉ X)
    (guide : Rule.Guide r X A C) (cost : ∀ T, (C T).card ≤ b) :
    A.card ≤ rules r * n^d * b^(q+1) := by
  rw [mul_assoc]
  apply Rule.sum_rules a guide
  intro f act
  obtain ⟨S,gen,l⟩ := forcing eq le miss act
  have k := Rule.simple cost gen l.le (by omega)
  rwa [show r-d = q+1 by omega] at k

theorem balanced {A : System (Fin n)} (a : Uniform r A) (eq : r = d+q+1) (le : q ≤ d)
    (miss : ¬ Available A q h) : A.card ≤ rules r * n^d * (r*h)^(q+1) := by
  obtain ⟨C,guide,cost⟩ := Rule.guide_of_missing a (Subset.refl (sizes A r h))
  exact covered a eq le (fun hq => miss (mem_sizes.mp hq).2) guide cost

end
end Ulam.Odd
