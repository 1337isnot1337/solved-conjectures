import Conjectures.CliqueFreePackingSharpLimits

/-! Invariants stored at the end of a successful prefix. Only surviving
resources carry a trace. The other bounds concern the current board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
open scoped Classical
noncomputable section

def Traced (a : Rates) (t : ℕ) (v : Stats) (y : ℝ) : Prop :=
  ∃ s : History, ∃ ρ : ℕ → ℝ, Prefix a s t ∧ Track a s ρ t ∧ ρ t = y ∧
    s.W t = v.W ∧ s.Y t = v.Y ∧ s.J t = v.J ∧ s.B t = v.B ∧ s.Q t = v.Q

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

structure Run (G : SimpleGraph V) (parts : B → Finset V) (D : B → Board k V)
    (f : Weights B k V) (a : Rates) (U η : ℝ) (t : ℕ) : Prop where
  part : ∀ b, (D b).part = parts b
  safe : SafeOld G D
  nn : ∀ i, 0 ≤ f.x i
  active : ∀ i, i ∈ support D i.1 ↔ 0 < f.x i
  cap : ∀ i, mass f.x (trimmed G D i) ≤ a.R
  count : ∀ i ∈ support D i.1, (f.counter i : ℝ)+1 ≤ a.K
  growth : ∀ i ∈ support D i.1, Controlled k (survival a.θ t) U η a.R (f.w i) (f.counter i)
  traces : ∀ b z, z ∈ sites D b → Traced a t (stats G D f a b z) (f.π b z)
  order : ∀ b, |(∑ i ∈ (D b).rows, 1/(k*f.πr b i))-1| ≤ t*a.E
  boxes : ∀ b, ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols,
    (∑ i ∈ box (support D b) row col X Y, f.w i) ≤
      X.card*(Y.card:ℝ)/k + t*a.E * max (X.card:ℝ) Y.card

variable {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {z : Fin k ⊕ V} {b : B}

theorem stats_nn (G : SimpleGraph V) (hx : ∀ i, 0 ≤ f.x i)
    (hc : ∀ i ∈ support D i.1, (f.counter i : ℝ)+1 ≤ a.K)
    (hp : 0 ≤ f.π b z) :
    let v := stats G D f a b z
    0 ≤ v.Y ∧ 0 ≤ v.J ∧ 0 ≤ v.B ∧ 0 ≤ v.Q := by
  have hu (i) : 0 ≤ f.u b z i := mul_nonneg hp (hx i)
  have hr (i) : 0 ≤ remaining (boardNeighbors G D) f a.K i :=
    sum_nonneg fun j hj => mul_nonneg (hx _) (sub_nonneg.mpr
      (by linarith only [hc j (neighbor_mem hj)]))
  exact ⟨sum_nonneg fun i _ => mul_nonneg (hu i) (sum_nonneg fun j _ => hx j),
    sum_nonneg fun i _ => mul_nonneg (hu i) (Nat.cast_nonneg _),
    sum_nonneg fun i _ => mul_nonneg (hu i) (hr i),
    sum_nonneg fun i _ => mul_nonneg (hu i) (sq_nonneg _)⟩

end
end CliqueFreePacking.Sharp
