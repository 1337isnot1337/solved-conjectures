import Mathlib

namespace Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

def castPoint {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (x i : ℝ)

noncomputable def polytope {d : ℕ} (V : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (castPoint '' (V : Set (Fin d → ℤ)))

def dilate {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : Set (Fin d → ℝ) :=
  (fun x : Fin d → ℝ => (k : ℝ) • x) '' P

def IDP {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∀ (k : ℕ) (x : Fin d → ℤ), 0<k → castPoint x ∈ dilate P k →
    ∃ z : Fin k → Fin d → ℤ, (∀ i, castPoint (z i) ∈ P) ∧ ∑ i, z i=x

noncomputable def interiorCount {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : ℕ :=
  {x : Fin d → ℤ | castPoint x ∈ interior (dilate P k)}.ncard

end Prove2MeFerroniHigashitaniInteriorEhrhart
