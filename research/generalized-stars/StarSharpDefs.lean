import StarExtraRows

/-!
# Data for the extra-row estimate

The parameter j is one less than the shift. On a nonfull failure the
maximum number s of omissions is positive. We represent the quantity
1 + x in the intersection estimate by its natural numerator and denominator.
-/

namespace Stars.Extras.Sharp
open Finset

def num (q j h n s : ℕ) := s*n + (n-(h+q+j))
def den (h s : ℕ) := s*h

structure Fit (q j h n s : ℕ) : Prop where
  ps : 1 ≤ s
  sh : s ≤ h
  many : h+q+j ≤ n

structure Step (q j h n s : ℕ) : Prop extends Fit q j h n s where
  hj : 1 ≤ j
  width : s+j+1 ≤ h
  heavy : h*(n-(h+q+j)+1) ≤ s*(n-h)
  one : s = 1 → (h+n)*(h+j) ≤ 2*h*(h+q+j)

def Basic (q j h n _s : ℕ) : Prop := j = 0 → n ≤ (q+1)*h

/-- The strict shift-one bound after removing a row with s omissions. -/
def Nested (_q j h n s : ℕ) : Prop := j = 1 → n + 2*s ≤ 2*h

/-- A column restriction may only increase the ratio. A row restriction
decreases the shift and gives the second scalar comparison. -/
inductive Path (q : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → ℕ → Prop
  | base {h n s : ℕ} (fit : Fit q 0 h n s) (extra : G q 0 h n s) : Path q G 0 h n s
  | mono {j h n s h' n' s' : ℕ}
      (fit : Fit q j h n s) (extra : G q j h n s)
      (child : Fit q j h' n' s')
      (score : num q j h n s * den h' s' ≤ num q j h' n' s' * den h s)
      (prior : Path q G j h' n' s') : Path q G j h n s
  | row {j h n s h' n' s' : ℕ}
      (step : Step q j h n s) (extra : G q j h n s)
      (child : Fit q (j-1) h' n' s') (cut : h'+s=h) (count : n'+1=n)
      (small : s' ≤ s)
      (score : num q j h n s * s' ≤ num q (j-1) h' n' s' * s)
      (prior : Path q G (j-1) h' n' s') : Path q G j h n s

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

def NestedRows (I : Finset V) (X : Finset ι) (C : ι → Finset V) (q d : ℕ) : Prop :=
  ∃ P ⊆ X, P.Nonempty ∧ (I \ P.biUnion C).card + d = P.card ∧
    ∃ Q ⊆ X, P ⊆ Q ∧ (I \ Q.biUnion C).card + (d+q) = Q.card

structure Rules (C : ι → Finset V) (q : ℕ) (F : Finset V → Finset ι → ℕ → Prop) : Prop where
  fail : ∀ {I X j}, F I X j → ¬ ExtraRows I X C q (j+1)
  row : ∀ {I X j i}, F I X (j+1) → i ∈ X → F (I \ C i) (X.erase i) j
  column : ∀ {I X j i x}, F I X j → i ∈ X → x ∈ I \ C i →
    F ((I \ C i).erase x) ((X.filter fun t => x ∉ C t).erase i) j

def MaxMiss (I : Finset V) (X : Finset ι) (C : ι → Finset V) (s : ℕ) : Prop :=
  (∃ i ∈ X, (I \ C i).card + s = I.card) ∧
  ∀ i ∈ X, I.card ≤ (I \ C i).card + s

end Stars.Extras.Sharp
