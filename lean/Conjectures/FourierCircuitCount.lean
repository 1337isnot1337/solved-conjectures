import Conjectures.FourierCircuitCover

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] {L T : Finset G} {b x : G}

/-- Removing a chosen label leaves a minimal representation of the difference. -/
theorem MinimalSum.erase (h : MinimalSum L b T) (m : x ∈ T) :
    MinimalSum L (b-x) (T.erase x) := by
  refine ⟨(erase_subset _ _).trans h.1,?_,?_⟩
  · rw [sum_erase_eq_sub m,h.2.1]
  intro U sub eq
  have miss : x ∉ U := fun k => notMem_erase _ _ (sub k)
  have full : insert x U = T := by
    apply h.2.2 _ (insert_subset m (sub.trans (erase_subset _ _)))
    rw [sum_insert miss,eq,add_comm,sub_add_cancel]
  rw [← full,erase_insert miss]

omit [DecidableEq G]
theorem reps_zero (L : Finset G) (k : ℕ) : (reps L 0 k).card ≤ 1 := by
  have eq (S : Finset G) (hs : S ∈ reps L 0 k) : S = ∅ :=
    ((mem_reps.mp hs).2.2.2 ∅ (empty_subset _) (sum_empty)).symm
  exact card_le_one.mpr fun S s U u => (eq S s).trans (eq U u).symm

theorem singleton_sum (ht : T.card ≤ 1) (eq : ∑ y ∈ T, y = b) (hb : b ≠ 0) :
    T = {b} := by
  have p : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hb (by simpa using eq.symm)
  obtain ⟨y,rfl⟩ := card_eq_one.mp (ht.antisymm (card_pos.mpr p))
  rw [sum_singleton] at eq
  rw [eq]

theorem reps_one (L : Finset G) (b : G) : (reps L b 1).card ≤ 1 := by
  by_cases hb : b = 0
  · subst b
    exact reps_zero L _
  have eq (S : Finset G) (hs : S ∈ reps L b 1) : S = {b} :=
    singleton_sum (mem_reps.mp hs).1 (mem_reps.mp hs).2.2.1 hb
  exact card_le_one.mpr fun S s U u => (eq S s).trans (eq U u).symm

/-- Count a union of finite families using a common real-valued upper bound. -/
theorem family_bound {I J : Type} [DecidableEq J] (X : Finset I) (F : I → Finset J)
    {Y : Finset J} {C : ℝ} (sub : Y ⊆ X.biUnion F)
    (h : ∀ i ∈ X, ((F i).card:ℝ) ≤ C) : (Y.card:ℝ) ≤ X.card*C := by
  have bound := (card_le_card sub).trans (card_biUnion_le)
  calc
    _ ≤ ∑ i ∈ X, ((F i).card:ℝ) := by exact_mod_cast bound
    _ ≤ ∑ _ ∈ X, C := sum_le_sum h
    _ = _ := by simp

end FourierDim.Circuits
