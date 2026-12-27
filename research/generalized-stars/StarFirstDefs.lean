import StarGreedySuffix

/-!
# Greedy assignments after a prescribed first coordinate

An assignment C at x allows extension from any known set containing x
until all of C has been read. The marked terms come from one shared
index on k coordinates.
-/

namespace Stars
open Finset

variable {r n : ℕ}

/-- One additional coordinate of C is available at cost at most b. -/
def firstStep (R : Finset (Fin r → Fin n)) (S C : Finset (Fin r)) (b : ℕ) : Prop :=
  ∃ z ∈ C \ S, peak R S z ≤ b

/-- Starting at x makes all of C accessible at cost b per step. -/
def FirstAccess (R : Finset (Fin r → Fin n)) (x : Fin r) (C : Finset (Fin r)) (b : ℕ) : Prop :=
  ∀ S, x ∈ S → ¬ C ⊆ S → firstStep R S C b

/-- Assignments obtained by starting the greedy order at each coordinate. -/
def FirstAssignments (R : Finset (Fin r → Fin n)) (d : ℕ → ℕ) : Prop :=
  ∀ x : Fin r, ∃ C : Finset (Fin r), x ∈ C ∧ 2 ≤ C.card ∧ C.card < r ∧
    FirstAccess R x C (blockProduct d 1 C.card)

/-- The count for k marked coordinates. -/
def markedTerm (r n : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  n^(r-k) * blockProduct d 1 k ^ (k-1) * blockProduct d 1 (k+1)

/-- The larger of the suffix and marked terms when the branching product
fits in the alphabet. Above that threshold take the full alphabet power. -/
def firstMaximum (r n : ℕ) (d : ℕ → ℕ) : ℕ :=
  if blockProduct d 1 r ≤ n then
    max (suffixMaximum r n d) ((Ico 2 r).sup (markedTerm r n d))
  else n^r

/-- Prefix products are nondecreasing for positive integer degrees. -/
theorem first_prefix_mono {d : ℕ → ℕ} {i j : ℕ} (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (ij : i ≤ j) (hi : j ≤ r) : blockProduct d 1 i ≤ blockProduct d 1 j := by
  refine prod_le_prod_of_subset_of_one_le ?_ ?_
  · intro k hk
    obtain ⟨lo, ki⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨lo, ki.trans_le ij⟩
  intro k hk _
  obtain ⟨lo, kj⟩ := mem_Ico.mp hk
  exact pos k (mem_Ico.mpr ⟨lo, kj.trans_le hi⟩)

end Stars
