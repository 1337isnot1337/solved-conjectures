import Conjectures.ABSSPay

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- An observation of the round before rejected proposals are put back.
The denominator is kept separate to avoid dividing individual entries. -/
structure Trial (V I : Type) where
  T : Finset I
  c : I → ℝ
  E : I → Cell V → Prop
  scale : ℝ

namespace Trial
variable {I : Type} {S : State G} (D : Trial V I) (A : Round S)

def total (ω : V → Option V) :=
  ∑ i ∈ D.T, if ¬probed A.P (D.E i) ω then D.c i else 0

def expected := ∑ i ∈ D.T, D.c i * clear A.P A.θ (D.E i)

def near (η : ℝ) (ω : V → Option V) :=
  |D.total A ω - D.expected A| ≤ η * D.scale

def load (a : Cell V) := D.T.filter fun i => D.E i a

structure Sparse (τ : ℝ) : Prop where
  pos : 0 < D.scale
  size : (D.T.card:ℝ) ≤ 2*D.scale
  bounded : ∀ i ∈ D.T, 0 ≤ D.c i ∧ D.c i ≤ A.K^2
  mass : ∀ i ∈ D.T, risk A.P (D.E i) ≤ 5*A.H
  single : ∀ a, S.allowed a → ((D.load a).card:ℝ) ≤ τ * D.scale

theorem total_eq :
    D.total A = survive D.T D.c (fun i => hit A.P (D.E i)) := by
  funext ω
  simp only [total,probed,not_exists,survive]

theorem mean :
    avg (law (prop A.P A.θ)) (D.total A) = D.expected A := by
  rw [total_eq,survive_mean (prop_sum _ _)]
  rfl

theorem total_pos (τ : ℝ) (e : D.Sparse A τ) (ω : V → Option V) : 0 ≤ D.total A ω :=
  sum_nonneg fun i h => by split; exact (e.bounded i h).1; exact le_rfl

end Trial

end
end ABSS
