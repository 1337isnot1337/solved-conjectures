import Conjectures.PostageCoordinates

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def base (u : S) (y : Fin h → Fin m) : ℤ := ∑ i, G.M.mark (G.P.team u i) (y i)
def lowSum (τ : T → G.LowDigit) (u : S) (y : Fin h → Fin m) :=
  (G.base u y : G.LowDigit) + ∑ i, τ (G.P.team u i)

theorem low (ω : G.Ω) (e : G.Edge) :
    (G.value ω e : G.LowDigit) = G.lowSum ω.1 e.1 e.2.1 := by
  simp [lowSum,base,value,total,fine,V,points,digit,vertex,sum_add_distrib]
  rfl

theorem difference (ω : G.Ω) (u : S) (x y : G.Row) :
    ((G.base u x.1 - G.base u y.1 : ℤ) : G.LowDigit) =
      ((G.value ω (u,x) : ℤ) - (G.value ω (u,y) : ℤ) : ℤ) := by
  simp only [Int.cast_sub, Int.cast_natCast, low,lowSum,add_sub_add_right_eq_sub]

theorem separate (ω : G.Ω) (u : S) (x y : G.Row)
    (hl : ((G.value ω (u,x) : ℤ) - (G.value ω (u,y) : ℤ)).natAbs ≤ n)
    (hh : G.value ω (u,x) = G.value ω (u,y) ∨ ∃ i, x.1 i = y.1 i) :
    x.1 = y.1 ∧ G.value ω (u,x) = G.value ω (u,y) := by
  have hd := (ZMod.intCast_eq_intCast_iff _ _ G.M.q).mp (G.difference ω u x y)
  have hc := G.M.separate (G.P.team u) x.1 y.1 _ hl hd
    (hh.imp_left fun he => by rw [he,sub_self])
  exact ⟨hc.1,Int.ofNat_inj.mp (sub_eq_zero.mp hc.2)⟩

def upper (e : G.Edge) := ∑ i, G.A.mark (G.lab e i) (e.2.2.val i)
def topSum (ω : G.Ω) (e : G.Edge) := ∑ i, (G.points ω e i).2.val

theorem top (ω : G.Ω) (e : G.Edge) :
    (G.topSum ω e : G.HighDigit) = (G.upper e : G.HighDigit) +
      ∑ i, ω.2 (G.lab e i) := by
  simp [topSum,points,digit,vertex,upper,sum_add_distrib]

end
end Postage.Place.Stage
