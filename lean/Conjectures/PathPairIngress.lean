import Conjectures.PathPairEntry
import Conjectures.PathPairTournament

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

theorem attach (rt : Routes G a c) (inj : Injective (Sum.elim x y))
    (tag : V → Fin 7) (same : ∀ u v, G.Adj u v → tag u = tag v)
    (al : ∀ i, allow (tag (x i)) (tag (a i))) (ar : ∀ i, allow (tag (y i)) (tag (c i)))
    (left : ∀ i, H.Adj (x i) (a i)) (right : ∀ i, H.Adj (y i) (c i)) :
    Routes (G ⊔ H) x y := by
  have ok : ∀ p, allow (tag (Sum.elim x y p)) (tag (Sum.elim a c p)) := Sum.rec al ar
  have ext (v w : V) (h : allow (tag v) (tag w)) : ¬G.Adj v w := by
    intro e
    exact irrel (tag w) ((same v w e) ▸ h)
  refine rt.attach left right (fun i => ext _ _ (al i)) (fun i => ext _ _ (ar i)) ?_
  intro i j e hi hj
  obtain ⟨u,rfl,hu⟩ := hi.witness
  obtain ⟨v,rfl,hv⟩ := hj.witness
  rcases Sym2.eq_iff.mp (hu.symm.trans hv) with ⟨r,_⟩|⟨r,s⟩
  · exact congrArg (Sum.elim id id) (inj r)
  have t := ok u
  rw [r,s] at t
  exact (asym t (ok v)).elim

end Reserve
end
end PathPair
