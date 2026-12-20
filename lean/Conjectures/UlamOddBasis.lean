import Conjectures.UlamOddBudget
import Conjectures.UlamOddClosure

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

theorem large_closure {A : System (Fin n)} (a : Uniform (arity d) A) (hd : 2 ≤ d)
    (big : rules (arity d) * n^(d-1) * (arity d*h)^(d+2) < A.card) :
    ∃ cl : Finset (Fin (arity d)) → Finset (Fin (arity d)),
      (∀ S, S ⊆ cl S) ∧ (∀ ⦃S T⦄, S ⊆ T → cl S ⊆ cl T) ∧
      (∀ S, cl (cl S) = cl S) ∧
      (∀ S, cl S = S → S ≠ univ → S.card ∈ sizes A (arity d) h) ∧
      (∀ S, cl S = univ → d ≤ S.card) := by
  obtain ⟨C,guide,cost⟩ := Rule.guide_of_missing a (Subset.refl (sizes A (arity d) h))
  by_contra no
  apply big.not_ge
  rw [mul_assoc]
  apply Rule.sum_rules a guide
  intro f act
  have fail : ¬ ∀ S, Rule.cl f S = univ → d ≤ S.card := fun p =>
    no ⟨Rule.cl f,Rule.extend f,Rule.mono f,Rule.fixed f,Rule.allowed act,p⟩
  push Not at fail
  obtain ⟨S,gen,l⟩ := fail
  have k := Rule.simple cost gen (show S.card ≤ d-1 by omega) (by unfold arity; omega)
  rwa [show arity d - (d-1) = d+2 by unfold arity; omega] at k

end
end Ulam.Odd
