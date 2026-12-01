import Mathlib

namespace Prove2MeMeylenderThalmaierTruncatedSquare

abbrev Plane := ℝ × ℝ

def cutoff (a b : ℝ) : ℝ := a+b-a*b

def cutSquare (a b : ℝ) : Set Plane :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ b*p.1+a*p.2 ≤ cutoff a b}

noncomputable def normalTriangle (a b : ℝ) : Set Plane :=
  convexHull ℝ ({(0,0),(b/cutoff a b,0),(0,-a/cutoff a b)} : Set Plane)

def horizontal : Set Plane := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2=0}
def vertical : Set Plane := {p | p.1=0 ∧ p.2 ∈ Set.Icc 0 1}

def Fits (K T : Set Plane) (s : ℝ) : Prop :=
  ∃ t : Plane, ∀ p ∈ T, t+s • p ∈ K

noncomputable def coverScale (a b : ℝ) (K : Set Plane) : ℝ :=
  sSup {s | 0 ≤ s ∧ Fits K horizontal s ∧ Fits K vertical s ∧
    Fits K (normalTriangle a b) s ∧ Fits K ((fun p => -p) '' normalTriangle a b) s}

noncomputable def area (K : Set Plane) : ℝ := (MeasureTheory.volume K).toReal

noncomputable def inverseRatio (a b : ℝ) (K : Set Plane) : ℝ :=
  2*area K*area (cutSquare a b)/(coverScale a b K)^2

def parallelogram (a : ℝ) : Set Plane :=
  {p | |p.1-p.2| ≤ 1/2 ∧ |-p.2+(a-1)*p.1| ≤ 1/2}

noncomputable def trapezoidInverse (a b : ℝ) : ℝ :=
  let α := 1-b/cutoff a b
  let β := 1-a/cutoff a b
  let γ := 1-α-β
  1+(α^2+β^2)*γ^2/(1-α^2-β^2-γ^2)

end Prove2MeMeylenderThalmaierTruncatedSquare
