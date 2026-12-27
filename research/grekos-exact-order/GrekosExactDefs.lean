import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Conjectures.GrekosGrowthDefs
import Mathlib.Data.Set.Card

/-!
# Stage conditions for exact-order constructions

Every stage is specified by a finite prefix and a periodic tail. The
two extension hypotheses concern one new mark or one new omission.
Neither requires any compatibility beyond the previous cutoff.
-/

open scoped Pointwise

namespace GrekosExact

/-- A sum of h−1 terms containing c has no representation of that length avoiding c. -/
def Protected (h : ℕ) (A : Set ℕ) (c : ℕ) : Prop :=
  ∀ x ∈ (h-2) • A, c+x ∉ (h-1) • (A \ {c})

/-- Above R, membership in A is periodic and the tail residues give
all residues as sums of h terms. -/
def OrdinaryTail (h : ℕ) (A : Set ℕ) (R : ℕ) : Prop :=
  ∃ (d : ℕ) (P : Set ℕ), GrekosOrderGrowth.Ordinary P (h+1) d ∧
    ∀ x > R, x ∈ A ↔ x ∈ P

/-- A finite set of marks in the fixed prefix through R. Zero and one
remain unmarked, and every natural number has a representation by h terms. -/
structure Stage (h : ℕ) where
  A : Set ℕ
  R : ℕ
  C : Finset ℕ
  low : 1 ≤ R
  zero : 0 ∈ A
  one : 1 ∈ A
  marks : ∀ c ∈ C, c ∈ A ∧ 1 < c ∧ c ≤ R
  protect : ∀ c ∈ C, Protected h A c
  full : h • A = Set.univ
  tail : OrdinaryTail h A R

/-- Agreement through the earlier cutoff. -/
def Stage.Agrees {h : ℕ} (s t : Stage h) : Prop :=
  ∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A

/-- Add one fresh mark beyond the cutoff. -/
def MarkExtension (h : ℕ) : Prop :=
  ∀ s : Stage h, ∃ t : Stage h, s.Agrees t ∧ ∃ b > s.R, t.C = insert b s.C

/-- At one prescribed mark freeze a new omission at order 2h−2 within the new prefix. -/
def GapExtension (h : ℕ) : Prop :=
  ∀ s : Stage h, ∀ b ∈ s.C, ∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (2*h-2) • (t.A \ {b})

/-- A natural-number witness for the lower bound of 2h−1 at order h. -/
def Witness (h : ℕ) : Prop :=
  ∃ A : Set ℕ, h • A = Set.univ ∧
    {b : ℕ | b ∈ A ∧ ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite

/-- Relate the indexed representations in the digit construction to pointwise sums. -/
theorem rep_iff_mem {A : Set ℕ} {k n : ℕ} :
    GrekosOrderGrowth.Rep A k n ↔ n ∈ k • A := by
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Set.mem_zero]
    simp [GrekosOrderGrowth.Rep, eq_comm]
  | succ k ih =>
    rw [succ_nsmul, Set.mem_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ i : Fin k, x i.succ, ih.mp ⟨fun i => x i.succ, fun i => hx _, rfl⟩,
        x 0, hx 0, ?_⟩
      rw [Fin.sum_univ_succ, add_comm]
    rintro ⟨s, hs, a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ih.mpr hs
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hx i
    simp [Fin.sum_univ_succ, add_comm]

end GrekosExact
