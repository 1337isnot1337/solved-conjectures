import Conjectures.PCFRoundPick

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

theorem stage_eq (h : x ∉ past f σ i univ) : stage N A f σ ω i x = f x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : x ∉ slot f σ i univ := by
      intro e
      obtain ⟨u,z,v⟩ := mem_filter.mp e
      exact h (mem_filter.mpr ⟨u,z,by omega⟩)
    rw [stage,updateRound,ite_eq_right a]
    exact ih fun e => h (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1,
      Nat.lt_succ_of_lt (mem_filter.mp e).2.2⟩)

theorem stage_hole (h : x ∈ slot f σ i univ) : stage N A f σ ω i x = none := by
  obtain ⟨_,e,t⟩ := mem_filter.mp h
  rw [stage_eq, e]
  simp [past,t]

theorem stage_keeps (h : stage N A f σ ω i x ≠ none) (le : i ≤ j) :
    stage N A f σ ω j x = stage N A f σ ω i x := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have a : x ∉ slot f σ j univ := fun hx => h (ih.symm.trans (stage_hole hx))
    rw [stage,updateRound,ite_eq_right a,ih]

theorem stage_read (u v : Tape V C) (e : ∀ x ∈ past f σ i univ, u x = v x) :
    stage N A f σ u i = stage N A f σ v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have old : stage N A f σ u i = stage N A f σ v i :=
      ih fun x h => e x (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1,
        Nat.lt_succ_of_lt (mem_filter.mp h).2.2⟩)
    have b (g : V → Option C) : bids N A g (slot f σ i univ) u = bids N A g (slot f σ i univ) v := by
      funext x
      unfold bids
      split
      · next h =>
        obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
        rw [e x (mem_filter.mpr ⟨h₁,h₂,by omega⟩)]
      · rfl
    funext x
    rw [stage,stage,old,updateRound,updateRound,b]

end
end PCF
