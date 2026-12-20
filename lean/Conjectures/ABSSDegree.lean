import Conjectures.ABSSIndex

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

theorem tally_count (b : Bool) (U : Finset V) (u : ℝ) :
    ((U.filter (A.avail ω b)).card:ℝ) =
      (tally b U u).total A ω + (A.back ω b U).card := by
  have split (x : V) :
      (if A.avail ω b x then (1:ℝ) else 0) =
      (if ¬ probed A.P (atIndex b x) ω then 1 else 0) +
      (if A.avail ω b x ∧ probed A.P (atIndex b x) ω then 1 else 0) := by
    by_cases h : probed A.P (atIndex b x) ω
    · simp [h]
    simp [h,A.can_keep ω h]
  have e := sum_congr (s₁:=U) rfl (fun x _ => split x)
  rw [sum_add_distrib] at e
  simp only [Trial.total,tally,back]
  simp only [sum_boole] at e
  refine e.trans (congrArg (· + _) ?_)
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  congr 1

theorem tally_drift {b : Bool} {U : Finset V} {u γ : ℝ}
    (sub : U ⊆ S.live b) (sz : (U.card:ℝ) ≤ u) (cost : A.θ^2 ≤ γ)
    (near : (tally b U u).near A γ ω) (lost : A.few b U u γ ω) :
    |((U.filter (A.avail ω b)).card:ℝ) - (1-A.θ)*(U.card:ℝ)| ≤ 3*γ*u := by
  have r := A.tally_expected sub u
  obtain ⟨l,h⟩ := abs_le.mp near
  change _ ≤ γ*u at h lost
  change -(γ*u) ≤ _ at l
  rw [A.tally_count ω b U u,abs_le]
  have non := mul_nonneg ((sq_nonneg _).trans cost) ((Nat.cast_nonneg _).trans sz)
  constructor
  · linarith only [non,l,r.1,Nat.cast_nonneg (α:=ℝ) (A.back ω b U).card]
  · linarith only [h,lost,r.2,mul_le_mul cost sz (Nat.cast_nonneg _) ((sq_nonneg _).trans cost)]

end Round

end
end ABSS
