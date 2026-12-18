import Conjectures.PostageOverlap
import Conjectures.PostageJoint
import Conjectures.PostageTiles

namespace Postage.Place
open Finset
noncomputable section


structure Stage (pos : Bool) (h n m : ℕ) (S T X : Type) [Fintype S] [Fintype X] where
  P : Plan pos h n S T
  M : Low.Tile h T m n
  A : Code h (T × Fin m) X

namespace Stage

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


instance lowNZ : NeZero G.M.q := ⟨(Low.positive G.M).ne'⟩
instance highNZ : NeZero G.A.q := ⟨G.A.positive.ne'⟩

def V := G.M.q * G.A.q
def U := (n+h) * G.V
def b (_G : Stage pos h n m S T X) := m * Fintype.card X
def L := m^h * G.A.good.card

abbrev LowDigit := ZMod G.M.q
abbrev HighDigit := ZMod G.A.q
abbrev Digit := G.LowDigit × G.HighDigit
abbrev Ω := (T → G.LowDigit) × (T × Fin m → G.HighDigit)
abbrev Row := (Fin h → Fin m) × ↥G.A.good
abbrev Edge := S × G.Row

def aux (u : S) (y : Fin h → Fin m) : Fin h ↪ T × Fin m where
  toFun i := (G.P.team u i,y i)
  inj' _ _ he := (G.P.team u).injective (congrArg Prod.fst he)

def lab (e : G.Edge) := G.aux e.1 e.2.1
def vertex (e : G.Edge) (i : Fin h) := (G.lab e i,e.2.2.val i)

theorem vertex_inj (e : G.Edge) : Function.Injective (G.vertex e) :=
  fun _ _ h => (G.lab e).injective (congrArg Prod.fst h)

theorem neV : 0 < G.V := mul_pos (Low.positive G.M) G.A.positive
theorem posb : 0 < G.b := mul_pos G.M.pos G.A.pos

theorem L_le : G.L ≤ G.b^h := by
  unfold L b
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ G.A.count

theorem b_le : G.b^h ≤ G.V := by
  unfold V b
  rw [mul_pow]
  exact Nat.mul_le_mul G.M.lower G.A.size

theorem cardEdge : Fintype.card G.Edge = Fintype.card S * G.L := by
  simp [Edge,Row,L]

theorem cardDigit : Fintype.card G.Digit = G.V := by
  simp [V,Digit,LowDigit,HighDigit,ZMod.card]

end Stage

end
end Postage.Place
