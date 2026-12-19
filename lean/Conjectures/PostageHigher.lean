import Conjectures.PostageCoordinates

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


abbrev Cell := ZMod G.V

def up : G.HighDigit →+ G.Cell where
  toFun x := (↑(G.M.q * x.val) : G.Cell)
  map_zero' := by simp
  map_add' x y := by
    rw [← Nat.cast_add,← mul_add,ZMod.natCast_eq_natCast_iff]
    apply Nat.ModEq.mul_left'
    rw [← ZMod.natCast_eq_natCast_iff]
    simp

theorem up_inj : Function.Injective G.up := by
  intro x y he
  change (↑(G.M.q*x.val) : G.Cell) = ↑(G.M.q*y.val) at he
  rw [ZMod.natCast_eq_natCast_iff,V,Nat.ModEq.mul_left_cancel_iff' (Low.positive G.M).ne',
    ← ZMod.natCast_eq_natCast_iff] at he
  simpa using he

def part (ω : G.Ω) (a : T × Fin m) : G.Cell :=
  ((G.M.mark a.1 a.2 : G.LowDigit) + ω.1 a.1).val + G.up (ω.2 a)

theorem mark_mod (ω : G.Ω) (v : (T × Fin m) × X) :
    (G.mark ω v : G.Cell) = G.part ω v.1 + G.up (G.A.mark v.1 v.2) := by
  have hp (x : G.HighDigit) : (↑(G.M.q*x.val) : G.Cell) = G.up x := rfl
  simp only [mark,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    zero_add,fine,Nat.cast_add,hp,digit,part,map_add]
  rw [add_comm (G.up (G.A.mark v.1 v.2)),add_assoc]

theorem value_mod (ω : G.Ω) (f : G.Edge) :
    (G.value ω f : G.Cell) = ∑ i, (G.mark ω (G.vertex f i) : G.Cell) := by
  rw [← Int.cast_sum,G.sum_mark,Int.cast_natCast]

end
end Postage.Place.Stage
