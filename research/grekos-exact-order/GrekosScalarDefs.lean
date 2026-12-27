import Conjectures.GrekosGrowthUniform
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Scalar densities for arrays with an arbitrary finite label type. -/
namespace GrekosScalar

open GrekosGroupOrders (Sums)

abbrev Row (Λ : Type*) (m N : ℕ) := Λ × (Fin m → Fin N)

def swapIn {Λ : Type*} {m N : ℕ} (t : Row Λ m N) (i : Fin m) (b : Fin N) :
    Row Λ m N := (t.1, Function.update t.2 i b)

def D (m : ℕ) : ℕ → ℕ
  | 0 => 4
  | j+1 => 4*m^2*(D m j)^2

def N (m : ℕ) := D m (m+1)
def dim (m : ℕ) := 6*m^2*N m

def Good {H : Type*} [AddCommGroup H]
    (A : Set H) (m : ℕ) (y c : H) : Prop :=
  y ∈ Sums (A \ {c}) m ∧ y+c ∈ Sums (A \ {c}) (m+1)

end GrekosScalar
