import GrekosShortDefs
import Mathlib.Data.Nat.Log

/-! A segment retains one coordinate through consecutive insertions.
The unused entry of the indexing row makes all fibers uniform. -/

namespace GrekosScalar
open GrekosGroupOrders (Sums)

variable {m n : ℕ} {H Λ : Type*} [AddCommGroup H]

def Separated (x : Fin m → Fin n → H) : Prop :=
  ∀ i a j b, x i a = x j b → i = j ∧ a = b

def rowValue (x : Fin m → Fin n → H) (v : Λ → H) (z : H)
    (t : Row Λ m n) (i : Fin m) (b : Fin n) :=
  z + total x (swapIn t i b).2 - v t.1

def Segment [Fintype Λ] (A : Set H) (pool : Finset H) (x : Fin m → Fin n → H)
    (v : Λ → H) (i : Fin m) (P Q : ℕ) : Prop :=
  ∃ (z : H) (S : Finset (Row Λ m n)), Fintype.card (Row Λ m n) ≤ P*S.card ∧
    ∀ t ∈ S, ∃ U : Finset (Fin n), n ≤ Q*U.card ∧
      ∀ b ∈ U, rowValue x v z t i b ∈ Sums A m ∧
        rowValue x v z t i b ∉ Sums (↑pool : Set H) m

def segmentA (m : ℕ) := Nat.clog 2 (8*m)
def segmentL (m : ℕ) := 3^((m+4)/3)
def segmentN (m : ℕ) := 2^(16*(segmentA m+3)*segmentL m)
def segCost (m e r : ℕ) := r*e + (segmentA m+3)*r^2

def SegBudget (m u e : ℕ) : Prop :=
  (e + 8*(segmentA m+3))^3 ≤ 3^u*(2 + 8*(segmentA m+3))^3

end GrekosScalar
