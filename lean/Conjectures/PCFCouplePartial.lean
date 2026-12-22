import Conjectures.PCFCoupleIdeal

/-! A nonempty assignment at a vertex whose slot has passed
agrees with its proposal in that slot. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem stage_after_slot (lt : (σ x).val < i) :
    stage N A f σ ω i x = stage N A f σ ω ((σ x).val + 1) x := by
  induction i, lt using Nat.le_induction with
  | base => rfl
  | succ i le ih =>
    have out : x ∉ slot f σ i univ := by
      intro m
      have := (mem_filter.mp m).2.2
      omega
    rw [stage,updateRound,ite_eq_right out,ih]

theorem stage_matches_bid (fresh : f x = none) (lt : (σ x).val < i)
    (kept : stage N A f σ ω i x ≠ none) :
    stage N A f σ ω i x = select (spare N A (stage N A f σ ω (σ x).val) x) (ω x) := by
  have m : x ∈ slot f σ (σ x).val univ := mem_filter.mpr ⟨mem_univ _,fresh,rfl⟩
  rw [stage_after_slot lt,stage,updateRound,ite_eq_left m] at kept ⊢
  unfold keep at kept ⊢
  split at kept
  · rename_i h
    rw [ite_eq_left h,bids,ite_eq_left m]
  exact False.elim (kept rfl)

theorem Chronology.agreement (L : Chronology σ) {S : Finset V} (hx : x ∈ S)
    (ok : x ∉ (L.conflict M N A f).hits S ω)
    (fresh : f x = none) (lt : (σ x).val < i) (kept : stage N A f σ ω i x ≠ none) :
    M.ideal L.order ω x = (stage N A f σ ω i x).map Sum.inl := by
  rw [L.matches hx ok,stage_matches_bid fresh lt kept]

end
end PCF
