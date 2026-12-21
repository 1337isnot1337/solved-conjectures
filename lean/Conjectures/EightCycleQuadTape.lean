import Conjectures.EightCycleQuadBound
import Conjectures.PCFFirstLaw

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type}

def keep (R : A → B → Prop) (c : Bool) (w : A × B → Bool) (a : A) (b : B) :=
  R a b ∧ w (a,b) = c

theorem keep_sub (R : A → B → Prop) (c : Bool) (w : A × B → Bool) :
    ∀ ⦃x b⦄, keep R c w x b → R x b := fun _ _ h => h.1

theorem force_prob {V : Type} [Fintype V] [DecidableEq V] (E : Finset V) (c : Bool) :
    prob (fun w : V → Bool => ∀ i ∈ E, w i = c) = (1/2:ℝ)^E.card := by
  have h : prob (fun b : Bool => b = c) = 1/2 := by
    cases c <;> norm_num [prob,avg_eq,Fintype.sum_bool]
  rw [prob_all E (fun _ b => b = c),prod_const,h]

variable [Fintype A] [Fintype B]

theorem half_incidence (R : A → B → Prop) (w : A × B → Bool) :
    ∃ c : Bool, (arcs R).card ≤ 2*(arcs (keep R c w)).card := by
  have eq : arcs R = arcs (keep R true w) ∪ arcs (keep R false w) := by
    ext p
    simp only [arc_iff,mem_union,keep,Prod.mk.eta]
    cases w p <;> simp
  rw [eq]
  have h := card_union_le (arcs (keep R true w)) (arcs (keep R false w))
  rcases le_total (arcs (keep R true w)).card (arcs (keep R false w)).card with hl | hl
  · exact ⟨false,by omega⟩
  · exact ⟨true,by omega⟩

end
end EightCycle.Quad
