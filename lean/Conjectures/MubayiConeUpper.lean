import Conjectures.MubayiMass

/-! The objective gives exactly the attainable values of a finite 3-graph. -/

namespace LiuMubayiNonjump.Canopy

variable {I : Type} [Fintype I] (B : I → Block)

theorem cone_exact (v : ℝ) :
    (∃ a ∈ Simp (cone B).V, Pol (cone B).edges a = v) ↔
    ∃ z x w, Valid B z x w ∧ Objective B z x w = v := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨w,h,eq⟩ := disintegrate B a ha
    exact ⟨_,_,w,h,h.spread_pol.symm.trans (congrArg (Pol (cone B).edges) eq)⟩
  · rintro ⟨z,x,w,h,rfl⟩
    exact ⟨_,h.spread_mem,h.spread_pol⟩

theorem cone_max : ∃ z x w, Valid B z x w ∧ ∀ z' x' w', Valid B z' x' w' →
    Objective B z' x' w' ≤ Objective B z x w := by
  obtain ⟨a,ha,best⟩ := exists_max _ (cone B).top _ (Pol_continuous (cone B).edges)
  obtain ⟨z,x,w,h,eq⟩ := (cone_exact B _).mp ⟨a,ha,rfl⟩
  refine ⟨z,x,w,h,fun z' x' w' h' => ?_⟩
  rw [eq, ← h'.spread_pol]
  exact best _ h'.spread_mem

end LiuMubayiNonjump.Canopy
