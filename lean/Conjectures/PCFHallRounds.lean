import Conjectures.PCFHallMatch

/-! Repeating Hall's theorem with previously used edges removed. -/

namespace PCF

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {Δ L h : ℕ}

structure Designated (N : V → Finset V) (X Y : Finset V) (h : ℕ)
    (W : ↥Y → Finset V) : Prop where
  sub : ∀ i, W i ⊆ N i.val \ X
  size : ∀ i, (W i).card = h
  load : ∀ x, (univ.filter fun i => x ∈ W i).card ≤ 2*h

theorem designate (sn : Simple N) (pos : 0 < Δ) (room : 8*(L+h) ≤ Δ) :
    ∃ W, Designated N (high N Δ) (exceptions N (high N Δ) L) h W := by
  induction h with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => empty_subset _,fun _ => card_empty,fun x => ?_⟩
    simp
  | succ t ih =>
    obtain ⟨W,hw⟩ := ih (by omega)
    let D := fun i : ↥(exceptions N (high N Δ) L) => (N i.val \ high N Δ) \ W i
    obtain ⟨f,hf,cap⟩ := hall_two D (expansion sn pos D
      (fun _ => sdiff_subset) (fun i => residual room i _ (by rw [hw.size]; omega)))
    refine ⟨fun i => insert (f i) (W i),fun i =>
      insert_subset (mem_sdiff.mp (hf i)).1 (hw.sub i),fun i => ?_,fun x => ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp (hf i)).2,hw.size]
    have sub : (univ.filter fun i => x ∈ insert (f i) (W i)) ⊆
        (univ.filter fun i => f i = x) ∪ (univ.filter fun i => x ∈ W i) := by
      intro i hi
      rcases mem_insert.mp (mem_filter.mp hi).2 with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (cap x) (hw.load x)).trans (by omega)))

end PCF
