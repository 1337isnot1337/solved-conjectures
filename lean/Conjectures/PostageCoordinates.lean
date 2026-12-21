import Conjectures.PostageStage

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)

def fine (d : G.Digit) := d.1.val + G.M.q * d.2.val

def digit (ω : G.Ω) (v : (T × Fin m) × X) : G.Digit :=
  ((G.M.mark v.1.1 v.1.2 : G.LowDigit) + ω.1 v.1.1,
    (G.A.mark v.1 v.2 : G.HighDigit) + ω.2 v.1)

def mark (ω : G.Ω) (v : (T × Fin m) × X) : ℤ :=
  G.P.mark v.1.1 * G.V + G.fine (G.digit ω v)

def points (ω : G.Ω) (e : G.Edge) (i : Fin h) := G.digit ω (G.vertex e i)

def total (u : S) (z : Fin h → G.Digit) := G.P.score u * G.V + ∑ i, G.fine (z i)

def value (ω : G.Ω) (e : G.Edge) := G.total e.1 (G.points ω e)
def bucket (ω : G.Ω) (e : G.Edge) := G.value ω e / n

theorem fine_lt (d : G.Digit) : G.fine d < G.V := by
  calc
    _ < G.M.q + G.M.q * d.2.val := Nat.add_lt_add_right d.1.val_lt _
    _ = G.M.q * (d.2.val+1) := by ring
    _ ≤ G.V := Nat.mul_le_mul_left _ d.2.val_lt

theorem fine_inj : Function.Injective G.fine := by
  intro x y hxy
  unfold fine at hxy
  have hx := x.1.val_lt
  have hy := y.1.val_lt
  have he : x.2.val = y.2.val := by
    rcases lt_trichotomy x.2.val y.2.val with h|h|h
    · have hu := Nat.mul_le_mul_left G.M.q h
      rw [Nat.mul_succ] at hu
      omega
    · exact h
    have hu := Nat.mul_le_mul_left G.M.q h
    rw [Nat.mul_succ] at hu
    omega
  rw [he] at hxy
  exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ he)

theorem nonneg (hp : pos = true) (ω : G.Ω) (v : (T × Fin m) × X) :
    0 ≤ G.mark ω v :=
  add_nonneg (mul_nonneg (G.P.allowed hp _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

theorem sum_mark (ω : G.Ω) (e : G.Edge) :
    ∑ i, G.mark ω (G.vertex e i) = (G.value ω e : ℤ) := by
  unfold mark
  rw [sum_add_distrib, ← sum_mul]
  change (∑ i, G.P.mark (G.P.team e.1 i)) * _ + _ = _
  rw [G.P.value]
  simp only [value,total,points,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]

theorem below (ω : G.Ω) (e : G.Edge) : G.value ω e < G.U := by
  unfold value total U
  rw [add_mul]
  have hm := sum_max fun i => (G.fine_lt (G.points ω e i)).le
  rw [Fintype.card_fin] at hm
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (G.P.below _) G.neV) hm

end
end Postage.Place.Stage
