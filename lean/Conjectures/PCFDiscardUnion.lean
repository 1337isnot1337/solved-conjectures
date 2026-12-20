import Conjectures.PCFDiscardSlot

/-! Budgeting the losses simultaneously at every prefix of the rounds. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}

theorem next_sub (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (S : Finset V) (i J : ℕ) :
    trouble A J ω (stage N A f σ ω (i+1)) (past f σ (i+1) S) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i S) ∪
      trouble A J ω (stage N A f σ ω (i+1)) (slot f σ i S) := by
  intro x hx
  obtain ⟨old,bad⟩ := mem_filter.mp hx
  obtain ⟨xs,hole,le⟩ := mem_filter.mp old
  by_cases eq : (σ x).val = i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨xs,hole,eq⟩,bad⟩)
  have prior : x ∈ past f σ i S := mem_filter.mpr ⟨xs,hole,by omega⟩
  have skip : x ∉ slot f σ i univ := fun h => eq (mem_filter.mp h).2.2
  have same : stage N A f σ ω (i+1) x = stage N A f σ ω i x := by
    rw [stage,updateRound,ite_eq_right skip]
  rw [same] at bad
  exact mem_union_left _ (mem_filter.mpr ⟨prior,bad⟩)

theorem total {ω : Tape V C} (rates : Rates ε Q R J) (hr : r ≤ R)
    (good : ∀ j < r, ((trouble A J ω (stage N A f σ ω (j+1)) (slot f σ j S)).card:ℝ)
      ≤ ε*n/R) (hi : i ≤ r) :
    ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ) ≤ ε*n := by
  have bound (t : ℕ) (ht : t ≤ r) :
      ((trouble A J ω (stage N A f σ ω t) (past f σ t S)).card:ℝ) ≤ t*(ε*n/R) := by
    induction t with
    | zero => simp [trouble,past]
    | succ j ih =>
      have cap := (card_le_card (next_sub N A f σ ω S j J)).trans (card_union_le _ _)
      refine (Nat.cast_le.mpr cap).trans ?_
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (ih (by omega)) (good j (by omega))
  have := rates.pos
  have rp : (0:ℝ) < R := by exact_mod_cast rates.rounds_pos
  apply (bound i hi).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hr))
    (by positivity : 0 ≤ ε*n/R)).trans_eq
  rw [mul_div_cancel₀ _ rp.ne']

end Discard

end
end PCF
