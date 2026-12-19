import Conjectures.CostelloParseval
import Conjectures.CostelloGrowth

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q] {ε : ℝ}

def large (f : ZMod q → ℝ) (ε : ℝ) := univ.filter fun t => ε < ‖hat f t‖

def cap (ε : ℝ) : ℕ := ⌈1/(ε^2)⌉₊

theorem large_le {f : ZMod q → ℝ} (hf : UnitRange f) (he : 0 < ε) :
    (large f ε).card ≤ cap ε := by
  have h : ∑ _ ∈ large f ε, ε^2 ≤ (1:ℝ) := by
    apply le_trans _ (energy_le hf)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (large f ε))
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun _ hu => pow_le_pow_left₀ he.le (mem_filter.mp hu).2.le _
  rw [sum_const,nsmul_eq_mul] at h
  have h' := ((le_div_iff₀ (pow_pos he 2)).mpr h).trans (Nat.le_ceil _)
  exact_mod_cast h'

def width (ε : ℝ) := cap ε + cap ε + cap ε + 1

omit [NeZero q] in
theorem enumerate {h : ℕ} (s : Finset (ZMod q)) (hs : s.card ≤ h) :
    ∃ α : Fin h → ZMod q, ∀ x ∈ s, ∃ i, α i = x := by
  let e := Fintype.equivFin s
  let α : Fin h → ZMod q := fun i =>
    if hi : i.val < Fintype.card s then (e.symm ⟨i.val,hi⟩).val else 0
  refine ⟨α,fun x hx => ?_⟩
  let i := e ⟨x,hx⟩
  have hi : i.val < h := i.isLt.trans_le ((Fintype.card_coe s).le.trans hs)
  refine ⟨⟨i.val,hi⟩,?_⟩
  change (if hu : i.val < Fintype.card s then (e.symm ⟨i.val,hu⟩).val else 0) = x
  simp only [i.isLt, dite_true]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

theorem cover (he : 0 < ε) {f g l : ZMod q → ℝ}
    (hf : UnitRange f) (hg : UnitRange g) (hl : UnitRange l) :
    ∃ α : Fin (width ε) → ZMod q, (∃ j, α j = 1) ∧ ∀ t,
      ε < ‖hat f t‖ ∨ ε < ‖hat g t‖ ∨ ε < ‖hat l t‖ → ∃ j, α j = t := by
  let s := large f ε ∪ large g ε ∪ large l ε
  have hs : s.card ≤ cap ε + cap ε + cap ε :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (large_le hf he) (large_le hg he)))
      (large_le hl he))
  have hi : (insert 1 s).card ≤ width ε :=
    (card_insert_le _ _).trans (Nat.add_le_add_right hs _)
  obtain ⟨α,hα⟩ := enumerate _ hi
  refine ⟨α,hα _ (mem_insert_self _ _),fun t ht => hα _ (mem_insert_of_mem ?_)⟩
  simpa [s,large,or_assoc] using ht

end
end Costello
