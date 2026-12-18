module

public import Conjectures.MajorityRegular.PairedInduction

/-!
# Majority coloring of regular digraphs
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V α : Type*} [Fintype V] {G : V → V → Prop} {k : ℕ}

theorem list_above (hg : Regular G k) (hk : 83 ≤ k)
    (lists : V → Finset α) (hl : ∀ x, (lists x).card = 3) :
    ∃ c : V → α, (∀ x, c x ∈ lists x) ∧
      ∀ x, 2 * ((row G x).filter fun y => c y = c x).card ≤ (row G x).card := by
  let e : ∀ x, Label ≃ (lists x) := fun x =>
    Fintype.equivOfCardEq (by simp [Label,hl])
  let f : V → Label ↪ α := fun x => (e x).toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun x y => complete_matching (f x) (f y)
  obtain ⟨c,hc⟩ := correspondence hg hk p
  refine ⟨fun x => f x (c x),fun x => (e x (c x)).2,fun x => le_trans ?_ (hc x)⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h1,hp x y _ _ h2.symm⟩

/-- The ambient type of colors need not be finite. -/
theorem list_regular (hg : Regular G k) (hk : 77 ≤ k)
    (lists : V → Finset α) (hl : ∀ x, (lists x).card = 3) :
    ∃ c : V → α, (∀ x, c x ∈ lists x) ∧
      ∀ x, 2 * ((row G x).filter fun y => c y = c x).card ≤ (row G x).card := by
  by_cases high : 83 ≤ k
  · exact list_above hg high lists hl
  by_cases upper : 81 ≤ k
  · apply ListBound.list_window .upper hg.loopless _ _ lists hl
    · intro x; rw [hg.outdeg]; simp only [ListBound.Window.s]; omega
    · intro y; rw [hg.indeg]; simp only [ListBound.Window.s]; omega
  by_cases lower : 79 ≤ k
  · apply ListBound.list_window .lower hg.loopless _ _ lists hl
    · intro x; rw [hg.outdeg]; simp only [ListBound.Window.s]; omega
    · intro y; rw [hg.indeg]; simp only [ListBound.Window.s]; omega
  apply Paired.list_window hg.loopless _ _ lists hl
  · intro x; rw [hg.outdeg]; omega
  · intro y; rw [hg.indeg]; omega

/-- Question 4 for every regular degree at least 77. -/
theorem majority_regular (hk : 77 ≤ k) : AtDegree V k := by
  intro G hg
  obtain ⟨c,_,hc⟩ := list_regular hg hk (fun _ => (univ : Finset Label)) (by simp [Label])
  refine ⟨c,fun x => le_trans ?_ (hc x)⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact hy

/-- A direct statement with the degree hypotheses and conclusion expanded. -/
theorem majority_three_coloring (G : V → V → Prop) (k : ℕ) (hk : 77 ≤ k)
    (loopless : ∀ x, ¬G x x)
    (outdeg : ∀ x, (univ.filter (G x)).card = k)
    (indeg : ∀ y, (univ.filter fun x => G x y).card = k) :
    ∃ c : V → Fin 3, ∀ x,
      2 * (univ.filter fun y => G x y ∧ c y = c x).card ≤ (univ.filter (G x)).card := by
  obtain ⟨c,hc⟩ := majority_regular hk G ⟨loopless,outdeg,indeg⟩
  refine ⟨c,fun x => ?_⟩
  simpa only [row,filter_filter] using hc x

end
end RegularMajority

/-!
# The remaining regular degrees
-/

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {k : ℕ}

/-- Unconditional uniform small cases, including degree six. -/
theorem majority_small (hk : k ≤ 4 ∨ k = 6) : AtDegree V k := by
  intro G h
  exact Incident.small_ordinary G k hk h.loopless h.outdeg h.indeg

/-- This is conditional on the 36 odd degrees from 5 through 75.
There is no bound on the order of the graph. -/
theorem odd_degree_reduction
    (odd : ∀ r : ℕ, 2 ≤ r → r ≤ 37 → AtDegree V (2*r+1)) :
    ∀ k, AtDegree V k := by
  intro n
  by_cases small : n ≤ 4 ∨ n = 6
  · exact majority_small small
  by_cases big : 77 ≤ n
  · exact majority_regular big
  by_cases even : n % 2 = 0
  · let r := (n-2)/2
    have he : n = 2*r+2 := by dsimp [r]; omega
    rw [he]
    exact odd_to_even (odd r (by dsimp [r]; omega) (by dsimp [r]; omega))
  · let r := n/2
    have he : n = 2*r+1 := by dsimp [r]; omega
    rw [he]
    exact odd r (by dsimp [r]; omega) (by dsimp [r]; omega)

end
end RegularMajority
