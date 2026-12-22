import Conjectures.PCFSurviveLaw

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

omit [Fintype V] in
theorem filter_flip {W : Type} (U : Finset V) (i : V)
    (p : V → W → Prop) [∀ x, DecidablePred (p x)] (u v : V → W)
    (eq : ∀ y, y ≠ i → u y = v y) :
    ((U.filter fun x => p x (u x)).card:ℝ) - (U.filter fun x => p x (v x)).card ≤
      if i ∈ U then 2 else 0 := by
  have h : U.filter (fun x => p x (u x)) ⊆ U.filter (fun x => p x (v x)) ∪ (U ∩ {i}) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases e : x = i
    · exact mem_union_right _ (mem_inter.mpr ⟨a,mem_singleton.mpr e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨a,by rwa [← eq x e]⟩)
  have m := (card_le_card h).trans (card_union_le _ _)
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  refine le_trans (Nat.cast_le.mpr m) ?_
  rw [Nat.cast_add]
  apply add_le_add_right
  by_cases e : i ∈ U <;> simp [e]

theorem strikes_changes (N : V → Finset V) (A : V → Finset C)
    (g : V → Option C) (S U : Finset V) :
    Changes (fun x => if x ∈ U then 2 else 0)
      (fun ω => ((strikes N A g S U ω).card:ℝ)) := by
  let p (x : V) (w : Equiv.Perm (C ⊕ V)) := select (spare N A g x) w ∈ claims g S
  intro x u v eq
  apply abs_sub_le_iff.mpr
  exact ⟨filter_flip U x p u v eq,filter_flip U x p v u fun y h => (eq y h).symm⟩

theorem strikes_tail (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    prob (fun ω => (singles g S).card * cost N A g (S ∩ U) + δ*S.card <
      ((strikes N A g S (S ∩ U) ω).card:ℝ)) ≤ exp (-(δ^2/16)*S.card) := by
  refine (prob_mono ?_).trans (prob_upper _ _ (strikes_changes N A g S (S ∩ U)) hd hd'
    S.card (card_le_card inter_subset_left))
  exact fun ω h => lt_of_le_of_lt (add_le_add_left (strikes_avg _ _ _ _ _) _) h

end
end PCF
