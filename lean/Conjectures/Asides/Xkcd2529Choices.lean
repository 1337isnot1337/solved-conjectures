import Conjectures.Asides.Xkcd2529Pieces

/-! # A replacement with the same marble set for every spacing and phase -/

namespace MarbleWalk.Grouping
open Slots

private instance adjDec : DecidableRel Adj := fun p q => by unfold Adj; infer_instance

def Fits (f : Bool) (u : Path) : Prop :=
  u ≠ shape f ∧ u.length = size f ∧ u.head? = some (4,1) ∧ u.getLast? = some (4,2) ∧
  u.IsChain Adj ∧ u.Nodup ∧ ∀ p ∈ u, p ∈ shape true

private instance (f : Bool) (u : Path) : Decidable (Fits f u) := by unfold Fits; infer_instance

def Changes (u : Path) (s : List ℕ) :=
  ∀ i ∈ List.range 16, i ∈ s ∨ u[i]? = (shape false)[i]?

private instance (u : Path) (s : List ℕ) : Decidable (Changes u s) := by
  unfold Changes
  infer_instance

private def other : Path :=
  [(4,1),(3,1),(3,0),(2,0),(1,0),(0,0),(0,1),(1,1),(2,1),(2,2),(1,2),(0,2),(0,3),(1,3),
    (2,3),(3,3),(3,2),(4,2)]

private def early : Path :=
  [(4,1),(3,1),(2,1),(2,0),(1,0),(0,0),(0,1),(1,1),(1,2),(0,2),(0,3),(1,3),(2,3),(3,3),
    (3,2),(4,2)]

private def late : Path :=
  [(4,1),(3,1),(3,0),(2,0),(1,0),(0,0),(0,1),(1,1),(1,2),(0,2),(0,3),(1,3),(2,3),(2,2),
    (3,2),(4,2)]

private def middle : Path :=
  [(4,1),(3,1),(3,0),(2,0),(1,0),(0,0),(0,1),(1,1),(2,1),(2,2),(1,2),(1,3),(2,3),(3,3),
    (3,2),(4,2)]

def long (N : ℕ) := decide (N = 1)

theorem replacement {N : ℕ} (hN : 0 < N) (a : ℕ) :
    ∃ u : Path, Fits (long N) u ∧
      (N = 1 → ∀ p, p ∈ u ↔ p ∈ shape true) ∧
      (1 < N → ∀ i < 16, N ∣ a+i → u[i]? = (shape false)[i]?) := by
  by_cases he : N = 1
  · subst N
    refine ⟨other,by decide +kernel,?_,by simp⟩
    have e : ∀ p ∈ shape true, p ∈ other := by decide +kernel
    have h : ∀ p ∈ other, p ∈ shape true := by decide +kernel
    exact fun _ p => ⟨h p,e p⟩
  have helper (u : Path) (s : List ℕ) (hu : Fits false u) (hs : Changes u s)
      (hn : ∀ i ∈ s, ¬ N ∣ a+i) :
      ∃ u : Path, Fits (long N) u ∧
        (N = 1 → ∀ p, p ∈ u ↔ p ∈ shape true) ∧
        (1 < N → ∀ i < 16, N ∣ a+i → u[i]? = (shape false)[i]?) := by
    refine ⟨u,by simpa [long,he],fun h => (he h).elim,?_⟩
    exact fun _ i hi hd => (hs i (List.mem_range.mpr hi)).resolve_left fun h => hn i h hd
  by_cases h₂ : N ∣ a+2
  · by_cases h₃ : N ∣ a+13
    · have hd : N ∣ 11 := by simpa using Nat.dvd_sub h₃ h₂
      have e : N = 11 := by
        have h : ∀ v ∈ List.range 12, v ∣ 11 → v ≠ 1 → v = 11 := by decide +kernel
        exact h N (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd))) hd he
      subst N
      apply helper middle [8,9,10] (by decide +kernel) (by decide +kernel)
      intro i hi
      simp at hi
      omega
    exact helper late [13] (by decide +kernel) (by decide +kernel) (by simpa)
  exact helper early [2] (by decide +kernel) (by decide +kernel) (by simpa)

end MarbleWalk.Grouping
