import Conjectures.PostageSlots

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def lookup (ω : G.Ω) (a : Fin G.U) (v : (T × Fin m) × X) :=
  if h : ∃ p, G.incident ω a.val v p then some (Classical.choose h) else none

def board (ω : G.Ω) (F : G.Edge → Fin (s^h)) : Board h ((T × Fin m) × X) (Fin G.U) where
  mark := G.mark ω
  row a v := (G.lookup ω a v).map Prod.snd
  slot a v := match G.lookup ω a v with
    | some p => (F p.1).val
    | none => 0

theorem suitable (ω : G.Ω) (F : G.Edge → Fin (s^h)) (hs : 0 < s) :
    Suitable (G.board ω F) pos s := by
  refine ⟨fun hp => G.nonneg hp ω,?_⟩
  intro a v
  simp only [board]
  split
  · exact Fin.isLt _
  exact pow_pos hs _

theorem found (ω : G.Ω) (a : Fin G.U) {e : G.Edge} (he : G.Clean ω e)
    (hb : G.bucket ω e = a.val) (i : Fin h) :
    G.lookup ω a (G.vertex e i) = some (e,i) := by
  have hi : G.incident ω a.val (G.vertex e i) (e,i) := ⟨he,hb,rfl⟩
  have hx := Exists.intro _ hi
  rw [lookup,dite_eq_left hx,G.incident_unique _ _ _ _ _ (Classical.choose_spec hx) hi]

theorem fits (ω : G.Ω) (F : G.Edge → Fin (s^h)) (a : Fin G.U) {e : G.Edge}
    (he : G.Clean ω e) (hb : G.bucket ω e = a.val) :
    Fits (G.board ω F) a (G.vertex e) := by
  constructor
  · intro i
    simp [board,G.found ω a he hb]
  intro b hab
  have ha : b.val ≠ G.bucket ω e := by rw [hb];exact fun h => hab (Fin.ext h)
  obtain ⟨i,hi⟩ := G.not_covered ω e he b.val ha
  have hn : ¬∃ p, G.incident ω b.val (G.vertex e i) p := by
    rintro ⟨⟨f,j⟩,hf,hg,hh⟩
    exact hi f hf hg j hh.symm
  refine ⟨i,?_⟩
  simp only [board,lookup,dite_eq_right hn,Option.map_none]

end
end Postage.Place.Stage
