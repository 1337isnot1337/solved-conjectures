import Conjectures.PCFProb

/-! Total success weight and the weight charged to a particular target row. -/

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {S X I : Type} [Fintype S] [Fintype X] [Fintype I]

def Total (a : S → ℝ) (h : S → I → X → ℝ) :=
  ∑ s, a s * ∏ i, ∑ x, h s i x

def overlap (h : S → I → X → ℝ) (s t : S) (i : I) :=
  ∑ x, ∑ y, h s i x * h t i y

def diagonal (h : S → I → X → ℝ) (s t : S) (i : I) :=
  ∑ x, h s i x * h t i x

variable [DecidableEq I]

def Marginal (a : S → ℝ) (h : S → I → X → ℝ) (i : I) (x : X) :=
  ∑ s, a s * (∏ j ∈ univ.erase i, ∑ y, h s j y) * h s i x

end
end Ulam.Moment
