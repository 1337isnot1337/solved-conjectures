import Conjectures.PathPairPorts
import Conjectures.PathPairEntry

namespace PathPair.Main
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {V W : Type} {d b r J : ℕ} {q : Fin d → ℕ} {G : SimpleGraph V}
    {inp out : Port q b → V} {Z : Finset V}

/-- The reserved set contains the ports and their neighbors in the main network. -/
structure Core (q : Fin d → ℕ) (b : ℕ) (G : SimpleGraph V)
    (inp out : Port q b → V) (Z : Finset V) : Prop where
  distinct : Injective (Sum.elim inp out)
  reserved : ∀ p, Sum.elim inp out p ∈ Z ∧ ∀ v, G.Adj (Sum.elim inp out p) v → v ∈ Z
  route : ∀ (I : Type) [Fintype I] (x y : I → Port q b),
    Cap x b → Cap y b → (∀ j ≤ d, Cap (fun i => splice j (x i).1 (y i).1) (b*b)) →
      Routes G (inp ∘ x) (out ∘ y)

theorem Core.map (h : Core q b G inp out Z) (f : V ↪ W) :
    Core q b (G.map f) (f ∘ inp) (f ∘ out) (Z.map f) := by
  have eq (p) : Sum.elim (f ∘ inp) (f ∘ out) p = f (Sum.elim inp out p) := by cases p <;> rfl
  constructor
  · intro i j e
    rw [eq,eq] at e
    exact h.distinct (f.injective e)
  · intro p
    rw [eq]
    refine ⟨mem_map.mpr ⟨_,(h.reserved p).1,rfl⟩,?_⟩
    intro w hw
    obtain ⟨u,v,a,hu,hv⟩ := (map_adj _ _ _ _).mp hw
    exact mem_map.mpr ⟨v,(h.reserved p).2 v (f.injective hu ▸ a),hv⟩
  · intro I _ x y a c j
    exact (h.route I x y a c j).embed f

variable [Fintype V]

def augmented (G : SimpleGraph V) (inp out : Port q b → V) (Z : Finset V)
    (J : ℕ) (L K : V → Fin r → Port q b) :=
  G ⊔ (wiring Z J L inp ⊔ wiring Z J K out)

theorem join_bound (H A B : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel A.Adj] [DecidableRel B.Adj] (h : H = A ⊔ B)
    {u v : ℕ} (a : A.maxDegree ≤ u) (c : B.maxDegree ≤ v) :
    H.maxDegree ≤ u+v := by
  apply maxDegree_le_of_forall_degree_le
  intro w
  have sub : H.neighborFinset w ⊆ A.neighborFinset w ∪ B.neighborFinset w := by
    intro p hp
    rw [mem_union,mem_neighborFinset,mem_neighborFinset]
    rw [mem_neighborFinset,h] at hp
    exact hp
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((A.degree_le_maxDegree w).trans a) ((B.degree_le_maxDegree w).trans c)))

theorem Core.degree (h : Core q b G inp out Z) (J : ℕ)
    (L K : V → Fin r → Port q b) :
    (augmented G inp out Z J L K).maxDegree ≤ G.maxDegree + 2*r + 2*J := by
  obtain ⟨hi,ho⟩ := injective_ends h.distinct
  have a := wiring_degree hi Z J L
  have c := wiring_degree ho Z J K
  let A := wiring Z J L inp
  let B := wiring Z J K out
  have ar (u : ℕ) : u + (r + J + (r + J)) = u + 2*r + 2*J := by omega
  rw [← ar]
  exact join_bound (augmented G inp out Z J L K) G (A ⊔ B) rfl le_rfl (join_bound _ A B rfl a c)

end
end PathPair.Main
