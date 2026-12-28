import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Closed fractional intersecting families with distinct sizes: definitions
-/

namespace DistinctSizeFractionalFamilies

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `F` is `r`-closed `θ`-intersecting: for every subfamily `S` of `q` distinct members,
`2 ≤ q ≤ r`, the common intersection of `S` has size `θ |A|` for some `A ∈ S`. -/
def IsClosedIntersecting (θ : ℚ) (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, 2 ≤ S.card → S.card ≤ r → ∃ A ∈ S, ((S.inf id).card : ℚ) = θ * A.card

/-- The members of `F` have pairwise distinct sizes. -/
def DistinctSizes (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card = B.card → A = B

/-- `A` is exceptional in `F`: `|A ∩ B| = θ |B|` for every other member `B` with `|B| ≥ |A|`. -/
def IsExceptional (θ : ℚ) (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ B ∈ F, B ≠ A → A.card ≤ B.card → ((A ∩ B).card : ℚ) = θ * B.card

open Classical in
/-- `maxFamily r θ n` is the largest number of members of an `r`-closed `θ`-intersecting family of
subsets of an `n`-element set whose members have pairwise distinct sizes. -/
noncomputable def maxFamily (r : ℕ) (θ : ℚ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Finset (Finset (Fin n)) =>
    IsClosedIntersecting θ r F ∧ DistinctSizes F).sup Finset.card

theorem le_maxFamily {r : ℕ} {θ : ℚ} {n : ℕ} {F : Finset (Finset (Fin n))}
    (h : IsClosedIntersecting θ r F) (h' : DistinctSizes F) : F.card ≤ maxFamily r θ n := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)

theorem maxFamily_attained (r : ℕ) (θ : ℚ) (n : ℕ) :
    ∃ F : Finset (Finset (Fin n)), IsClosedIntersecting θ r F ∧ DistinctSizes F ∧
      F.card = maxFamily r θ n := by
  classical
  have hne : (Finset.univ.filter fun F : Finset (Finset (Fin n)) =>
      IsClosedIntersecting θ r F ∧ DistinctSizes F).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro S hS h2
      rw [Finset.subset_empty.1 hS] at h2
      simp at h2
    · intro A hA
      simp at hA
  obtain ⟨F, hF, hc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hF).2
  exact ⟨F, h1, h2, hc.symm⟩

theorem IsClosedIntersecting.mono {θ : ℚ} {r r' : ℕ} {F G : Finset (Finset α)}
    (h : IsClosedIntersecting θ r F) (hr : r' ≤ r) (hG : G ⊆ F) :
    IsClosedIntersecting θ r' G :=
  fun S hS h2 h3 => h S (hS.trans hG) h2 (h3.trans hr)

omit [DecidableEq α] [Fintype α] in
theorem DistinctSizes.mono {F G : Finset (Finset α)} (h : DistinctSizes F) (hG : G ⊆ F) :
    DistinctSizes G := fun A hA B hB => h A (hG hA) B (hG hB)

/-- The pair condition, `q = 2`. -/
theorem IsClosedIntersecting.pair {θ : ℚ} {r : ℕ} {F : Finset (Finset α)}
    (h : IsClosedIntersecting θ r F) (hr : 2 ≤ r) {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : A ≠ B) :
    ((A ∩ B).card : ℚ) = θ * A.card ∨ ((A ∩ B).card : ℚ) = θ * B.card := by
  have hc : ({A, B} : Finset (Finset α)).card = 2 := Finset.card_pair hAB
  obtain ⟨C, hC, h1⟩ := h {A, B} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hA
    · rw [Finset.mem_singleton.1 hx]; exact hB) hc.ge (hc.le.trans hr)
  simp only [Finset.inf_insert, Finset.inf_singleton, id] at h1
  rcases Finset.mem_insert.1 hC with rfl | hC
  · exact Or.inl h1
  · rw [Finset.mem_singleton.1 hC] at h1; exact Or.inr h1

/-- The triple condition, `q = 3`. -/
theorem IsClosedIntersecting.triple {θ : ℚ} {r : ℕ} {F : Finset (Finset α)}
    (h : IsClosedIntersecting θ r F) (hr : 3 ≤ r) {A B C : Finset α} (hA : A ∈ F) (hB : B ∈ F)
    (hC : C ∈ F) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ((A ∩ (B ∩ C)).card : ℚ) = θ * A.card ∨ ((A ∩ (B ∩ C)).card : ℚ) = θ * B.card ∨
      ((A ∩ (B ∩ C)).card : ℚ) = θ * C.card := by
  have hc : ({A, B, C} : Finset (Finset α)).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  obtain ⟨D, hD, h1⟩ := h {A, B, C} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by omega) (hc.le.trans hr)
  simp only [Finset.inf_insert, Finset.inf_singleton, id] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

end DistinctSizeFractionalFamilies
