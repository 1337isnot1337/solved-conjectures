import Conjectures.PathPairPortUse

namespace PathPair.Main
open Finset Real PCF
open scoped Classical
noncomputable section

variable {d b r : ℕ} {q : Fin d → ℕ} {P V : Type}

theorem of_resource {X : Type} {T : Finset P} {a c : P → Port q b} {k : ℕ}
    (bound : ∀ i, (T.filter fun p => i ∈ uses (a p) (c p)).card ≤ capacity i)
    (f : P → X) (w : X → Resource q b) (cost : ∀ x, capacity (w x) = k)
    (used : ∀ p, takes (a p) (c p) (w (f p))) :
    Cap (fun i : ↥T => f i) k := by
  intro x
  have h := (bound (w x)).trans_eq (cost x)
  refine le_trans ?_ h
  refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
  intro i hi
  refine mem_filter.mpr ⟨i.property,mem_uses.mpr ?_⟩
  have e : f i = x := (mem_filter.mp hi).2
  rw [← e]
  exact used i

theorem capacities {T : Finset P} {a c : P → Port q b}
    (bound : ∀ i, (T.filter fun p => i ∈ uses (a p) (c p)).card ≤ capacity i) :
    Cap (fun i : ↥T => a i) b ∧ Cap (fun i : ↥T => c i) b ∧
      ∀ j ≤ d, Cap (fun i : ↥T => splice j (a i).1 (c i).1) (b*b) := by
  refine ⟨of_resource bound a Sum.inl (fun _ => rfl) (fun _ => rfl),
    of_resource bound c (fun x => Sum.inr (Sum.inl x)) (fun _ => rfl) (fun _ => rfl),?_⟩
  intro j hj
  exact of_resource bound (fun p => splice j (a p).1 (c p).1)
    (fun w => Sum.inr (Sum.inr (⟨j,Nat.lt_succ_of_le hj⟩,w))) (fun _ => pow_two b)
    (fun _ => rfl)

end
end PathPair.Main
