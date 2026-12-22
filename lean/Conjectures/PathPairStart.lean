import Conjectures.PathPairAccess

namespace PathPair.Main
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {P V : Type} {x y : P → V}

theorem restrict_injective (h : Injective (Sum.elim x y)) (T : Finset P) :
    Injective (Sum.elim (fun i : ↥T => x i) (fun i : ↥T => y i)) := by
  let f : ↥T → P := Subtype.val
  have inj : Injective f := Subtype.val_injective
  have e : Sum.elim (fun i : ↥T => x i) (fun i : ↥T => y i) = Sum.elim x y ∘ Sum.map f f := by
    funext p
    cases p <;> rfl
  rw [e]
  exact h.comp (inj.sumMap inj)

variable [Fintype V] {d b r J : ℕ} {q : Fin d → ℕ} {G : SimpleGraph V}
    {inp out : Port q b → V} {Z : Finset V} {L K : V → Fin r → Port q b}
    {T : Finset P} {a c : ↥T → Port q b}

theorem Core.drive (h : Core q b G inp out Z) (inj : Injective (Sum.elim x y))
    (ha : Cap a b) (hc : Cap c b)
    (hj : ∀ j ≤ d, Cap (fun i => splice j (a i).1 (c i).1) (b*b))
    (entries : ∀ i : ↥T, Entry Z J L (x i) (a i) ∧ Entry Z J K (y i) (c i)) :
    Routes (augmented G inp out Z J L K) (fun i : ↥T => x i) (fun i : ↥T => y i) := by
  have hi (i : ↥T) : inp (a i) ∈ Z ∧ ∀ v, G.Adj (inp (a i)) v → v ∈ Z :=
    h.reserved (.inl (a i))
  have ho (i : ↥T) : out (c i) ∈ Z ∧ ∀ v, G.Adj (out (c i)) v → v ∈ Z :=
    h.reserved (.inr (c i))
  refine (h.route _ a c ha hc hj).access (Z:=Z) (H:=wiring Z J L inp ⊔ wiring Z J K out)
    (restrict_injective inj T) (fun i => ⟨(hi i).1,(ho i).1⟩)
    (fun i => ⟨(entries i).1.1,(entries i).2.1⟩) ?_ ?_ ?_ ?_
  · exact fun i => Or.inl ((entries i).1.adj (hi i).1)
  · exact fun i => Or.inr ((entries i).2.adj (ho i).1)
  · exact fun i e => (entries i).1.1 ((hi i).2 _ e.symm)
  · exact fun i e => (entries i).2.1 ((ho i).2 _ e.symm)

end
end PathPair.Main
