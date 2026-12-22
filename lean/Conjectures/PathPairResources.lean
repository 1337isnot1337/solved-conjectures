import Conjectures.PathPairTwoLists
import Conjectures.PathPairWord

namespace PathPair.Main
open Finset Real PCF
open scoped Classical
noncomputable section

variable {d b : ℕ} {q : Fin d → ℕ}

/-- Individual input ports, individual output ports and bundles between layers. -/
abbrev Resource (q : Fin d → ℕ) (b : ℕ) :=
  Port q b ⊕ Port q b ⊕ Fin (d+1) × Word q

def capacity : Resource q b → ℕ
  | .inl _ => b
  | .inr (.inl _) => b
  | .inr (.inr _) => b^2

def takes (x y : Port q b) : Resource q b → Prop
  | .inl u => x = u
  | .inr (.inl v) => y = v
  | .inr (.inr (j,w)) => splice j.val x.1 y.1 = w

def uses (x y : Port q b) : Finset (Resource q b) := univ.filter (takes x y)

@[simp] theorem mem_uses {x y : Port q b} {i : Resource q b} :
    i ∈ uses x y ↔ takes x y i := by simp [uses]

theorem limits [NeZero b] (i : Resource q b) :
    b ≤ capacity i ∧ capacity i ≤ b^2 := by
  have h : b ≤ b^2 := by nlinarith [NeZero.pos b]
  rcases i with _|(_|_) <;> simp [capacity,h]

theorem card_port (q : Fin d → ℕ) (b : ℕ) :
    Fintype.card (Port q b) = b * Fintype.card (Word q) := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem card_resource (q : Fin d → ℕ) (b : ℕ) :
    Fintype.card (Resource q b) = (2*b+d+1)*Fintype.card (Word q) := by
  rw [Fintype.card_sum,Fintype.card_sum,card_port,Fintype.card_prod,Fintype.card_fin]
  ring

theorem sum_capacity (q : Fin d → ℕ) (b : ℕ) :
    (∑ i : Resource q b, (capacity i:ℝ)) =
      ((d:ℝ)+3)*b^2*Fintype.card (Word q) := by
  simp only [Fintype.sum_sum_type,capacity,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  ring

end
end PathPair.Main
