import Conjectures.PostageCoordinates
import Conjectures.PostageAverage

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def draw (f : G.Edge) (z : Fin h → G.Digit) : G.Ω :=
  (Function.extend (G.P.team f.1) (fun i => (z i).1) 0,
   Function.extend (G.lab f) (fun i => (z i).2) 0)

theorem draw_at (f : G.Edge) (z : Fin h → G.Digit) (ω : G.Ω) :
    G.points (ω+G.draw f z) f = G.points ω f + z := by
  funext i
  change ((G.M.mark _ _ : G.LowDigit) + (ω.1 (G.P.team f.1 i) +
      (G.draw f z).1 (G.P.team f.1 i)),
    (G.A.mark _ _ : G.HighDigit) + (ω.2 (G.lab f i) + (G.draw f z).2 (G.lab f i))) =
    (_,_) + z i
  dsimp only [draw]
  rw [(G.P.team f.1).injective.extend_apply,(G.lab f).injective.extend_apply,
    ← add_assoc,← add_assoc]
  rfl

theorem draw_away (e f : G.Edge) (h0 : ¬Meet (G.P.team e.1) (G.P.team f.1))
    (z : Fin h → G.Digit) (ω : G.Ω) :
    G.points (ω+G.draw f z) e = G.points ω e := by
  funext i
  have hl : ¬∃ j, G.P.team f.1 j = G.P.team e.1 i :=
    fun ⟨j,hj⟩ => h0 ⟨i,j,hj.symm⟩
  have hh : ¬∃ j, G.lab f j = G.lab e i :=
    fun ⟨j,hj⟩ => hl ⟨j,congrArg Prod.fst hj⟩
  have h1 : (G.draw f z).1 (G.P.team e.1 i) = 0 :=
    Function.extend_apply' (fun j => (z j).1) (0 : T → G.LowDigit) _ hl
  have h2 : (G.draw f z).2 (G.lab e i) = 0 :=
    Function.extend_apply' (fun j => (z j).2) (0 : T × Fin m → G.HighDigit) _ hh
  change (G.draw f z).1 (G.vertex e i).1.1 = 0 at h1
  simp only [points,digit,Prod.fst_add,Prod.snd_add,Pi.add_apply,h1,add_zero]
  change (G.draw f z).2 (G.vertex e i).1 = 0 at h2
  rw [h2,add_zero]

end
end Postage.Place.Stage
