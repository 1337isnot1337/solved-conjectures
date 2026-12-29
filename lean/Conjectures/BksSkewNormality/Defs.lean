import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field

/-!
# Skew tableaux and the major index: definitions

A diagram is a finite set of cells `(row, column)`, rows numbered from the top.  It is a skew Young
diagram when it is order convex for the componentwise order (empty rows and columns are allowed),
and a straight one when it is a lower set.  A standard tableau is a bijection from `Fin n` to the
cells whose labels increase along every weak south-east step.  The label of the position `i` is
`i + 1`.
-/

open scoped Classical

namespace BksSkewNormality

/-- A finite set of cells `(row, column)`. -/
abbrev Diagram := Finset (ℕ × ℕ)

/-- A bijective filling: the cell of `f i` carries the label `i + 1`. -/
abbrev Filling (s : Diagram) := Fin s.card ≃ ↥s

/-- The standard tableaux of `s`. -/
noncomputable def tabs (s : Diagram) : Finset (Filling s) :=
  Finset.univ.filter fun f => ∀ i j, (f i).val ≤ (f j).val → i ≤ j

/-- The sum of the labels `i + 1` for which `i + 2` lies in a lower row. -/
def major {s : Diagram} (f : Filling s) : ℕ :=
  ∑ i : Fin s.card, ∑ j : Fin s.card,
    if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0

/-- A straight Young diagram. -/
def straight (s : Diagram) : Prop :=
  ∀ p ∈ s, ∀ q, q ≤ p → q ∈ s

/-- A skew Young diagram. -/
def skew (s : Diagram) : Prop :=
  ∀ p ∈ s, ∀ r ∈ s, ∀ q, p ≤ q → q ≤ r → q ∈ s

/-- The number of cells in row `i`. -/
def rowSize (s : Diagram) (i : ℕ) : ℕ := (s.filter fun q => q.1 = i).card

/-- The number of cells in column `j`. -/
def colSize (s : Diagram) (j : ℕ) : ℕ := (s.filter fun q => q.2 = j).card

/-- The largest number of cells in one row or one column. -/
def longest (s : Diagram) : ℕ :=
  s.sup fun p => max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card

/-- The number of cells outside a longest row or column. -/
def aft (s : Diagram) : ℕ := s.card - longest s

/-- The mean of the major index of a uniform standard tableau. -/
noncomputable def avg (s : Diagram) : ℝ :=
  (∑ f ∈ tabs s, (major f : ℝ)) / (tabs s).card

/-- The standard deviation of the major index of a uniform standard tableau. -/
noncomputable def sd (s : Diagram) : ℝ :=
  Real.sqrt ((∑ f ∈ tabs s, ((major f : ℝ) - avg s)^2) / (tabs s).card)

/-- The distribution function of the standardized major index. -/
noncomputable def cdf (s : Diagram) (x : ℝ) : ℝ :=
  (((tabs s).filter fun f => ((major f : ℝ) - avg s) / sd s ≤ x).card : ℝ) / (tabs s).card

end BksSkewNormality
