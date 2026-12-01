import Mathlib

namespace Prove2MePointDegreeSpectrum

def LinearSpace {n : ℕ} (lines : Finset (Finset (Fin n))) : Prop :=
  (∀ L ∈ lines, 2 ≤ L.card ∧ L.card < n) ∧
  ∀ x y : Fin n, x ≠ y → ∃! L : Finset (Fin n), L ∈ lines ∧ x ∈ L ∧ y ∈ L

def degree {n : ℕ} (lines : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (lines.filter (fun L => x ∈ L)).card

def degreeSpectrum {n : ℕ} (lines : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.image (degree lines)).card

abbrev Point := ℝ × ℝ

def Collinear (p q x : Point) : Prop :=
  (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1)

noncomputable def radialDegree (V : Finset Point) (p : Point) : ℕ := by
  classical
  exact ((V.erase p).image (fun q => V.filter (Collinear p q))).card

noncomputable def planarSpectrum (V : Finset Point) : ℕ :=
  (V.image (radialDegree V)).card

end Prove2MePointDegreeSpectrum
