import GrekosScalarDefs

/-! Arrays and short representations for the accelerated iteration. -/
namespace GrekosScalar
open GrekosGroupOrders (Sums)

variable {H Λ : Type*} [AddCommGroup H] {m n k : ℕ}

def total (x : Fin m → Fin n → H) (t : Fin m → Fin n) :=
  ∑ i, x i (t i)

def Filled [Fintype Λ] (A : Set H) (pool : Finset H)
    (x : Fin m → Fin n → H) (v : Λ → H) (K : ℕ) : Prop :=
  ∃ (z : H) (U : Finset (Row Λ m n)), Fintype.card (Row Λ m n) ≤ K * U.card ∧
    ∀ t ∈ U, Function.Injective (fun i => x i (t.2 i)) ∧
      (let y := z + total x t.2 - v t.1
       y ∈ Sums A m ∧ y ∉ Sums (↑pool : Set H) m)

def absent [DecidableEq H] (x : Fin m → Fin n → H)
    (t : Fin m → Fin n) (F : Finset H) :=
  Finset.univ.filter fun i => x i (t i) ∉ F

def Short (A : Set H) (pool : Finset H) (m n b K : ℕ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin n → H) (s : H) (c : H) (S : Finset (Fin k → Fin n)),
    0 < k ∧ b*k ≤ m ∧ (∀ i a, x i a ∈ pool) ∧ (∀ i, Function.Injective (x i)) ∧
    c ∈ pool ∧ Fintype.card (Fin k → Fin n) ≤ K*S.card ∧
    ∀ t ∈ S, Good A k (s + total x t) c

def Joined (A : Set H) (m b : ℕ) (y c : H) : Prop :=
  ∀ j ≤ b, y + j • c ∈ Sums (A \ {c}) (m+j)

def batchN (m b : ℕ) := (256*b^2)^(2^(m+1))
def compressed (m K : ℕ) := 2^(m+1)*K
def shortCost (m K : ℕ) := 2*(compressed m K)^2
def restartCost (b J : ℕ) := 4*J^b

end GrekosScalar
