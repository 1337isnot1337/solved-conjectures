import Conjectures.EightCycleReferences
import Conjectures.EightCycleAction

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [Field F] [Fintype J]
  {T : Finset (Board J S F)} {A : Finset (Board I J F)}
  {g : Board I J F → Board I S F} {X Y : Board I J F}

/-- Distinct selected points have two possible slopes with the same
prescribed change in value. -/
def Matched (T : Finset (Board J S F)) (A : Finset (Board I J F))
    (g : Board I J F → Board I S F) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, ∃ M ∈ T, ∃ M' ∈ T, (X ≠ Y → M ≠ M') ∧
    g X - g Y = act X M - act Y M ∧ g X - g Y = act X M' - act Y M'

theorem Matched.rows (h : Matched T A g) (hx : X ∈ A) (hy : Y ∈ A) {i : I}
    (he : ∀ j, X (i,j) = Y (i,j)) (s : S) : g X (i,s) = g Y (i,s) := by
  obtain ⟨M,_,_,_,_,hm,_⟩ := h X hx Y hy
  have e := congrFun hm (i,s)
  rw [Pi.sub_apply,Pi.sub_apply,same_act X Y M i s he,sub_self] at e
  exact sub_eq_zero.mp e

def Separates (I : Type*) (T : Finset (Board J S F)) : Prop :=
  ∀ M : Board J S F, (∀ j, ∃ M' ∈ T, ∀ s, M (j,s) = M' (j,s)) →
    ∃ Z : Board I J F, Z ≠ 0 ∧ ∀ M' ∈ T, act Z M' = act Z M → M' = M

end
end EightCycle.Copies
