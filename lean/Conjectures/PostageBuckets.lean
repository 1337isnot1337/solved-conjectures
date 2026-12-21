import Conjectures.PostageDecodeRow

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Alone (ω : G.Ω) (e : G.Edge) :=
  ∀ f, G.bucket ω f = G.bucket ω e → Meet (G.lab e) (G.lab f) → e = f

theorem remainder (hn : 0 < n) (ω : G.Ω) (e : G.Edge) :
    ∃ r : Fin n, G.value ω e = n * G.bucket ω e + r.val :=
  ⟨⟨G.value ω e % n,Nat.mod_lt _ hn⟩,(Nat.div_add_mod _ _).symm⟩

theorem width (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : G.bucket ω e = G.bucket ω f) :
    ((G.value ω e : ℤ) - (G.value ω f : ℤ)).natAbs ≤ n := by
  obtain ⟨i,hi⟩ := G.remainder hn ω e
  obtain ⟨j,hj⟩ := G.remainder hn ω f
  rw [he] at hi
  omega

theorem same_team (hn : 0 < n) (ω : G.Ω) (u : S) (x y : G.Row)
    (hb : G.bucket ω (u,x) = G.bucket ω (u,y))
    (hm : Meet (G.lab (u,x)) (G.lab (u,y))) : x = y := by
  obtain ⟨i,j,he⟩ := hm
  have hij : i = j := (G.P.team u).injective (congrArg Prod.fst he)
  subst j
  have hs := G.separate ω u x y (G.width hn ω hb) (.inr ⟨i,congrArg Prod.snd he⟩)
  exact G.row_eq ω u x y hs.1 hs.2

theorem different (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : e ≠ f) (hb : G.bucket ω f = G.bucket ω e)
    (hm : Meet (G.lab e) (G.lab f)) : f.1 ≠ e.1 := by
  obtain ⟨u,x⟩ := e
  obtain ⟨v,y⟩ := f
  intro hv
  change v = u at hv
  subst v
  exact he (Prod.ext rfl (G.same_team hn ω u x y hb.symm hm))

theorem fresh {u v : S} (hu : u ≠ v) :
    ∃ i, ∀ j, G.P.team u i ≠ G.P.team v j := by
  by_contra! ht
  exact hu (G.P.recover _ _ ht)

end
end Postage.Place.Stage
