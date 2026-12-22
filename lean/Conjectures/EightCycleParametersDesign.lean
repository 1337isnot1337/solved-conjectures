import Conjectures.EightCycleBudget

/-! The finite copy design at scale y, expressed with its exact
block size, multiplicity and number of translates. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Copies

def Built (N A Q b : ℕ) := ∃ (I O : Type) (_ : Fintype I) (_ : Fintype O)
    (_ : Nonempty O) (rel : I → O → Prop), Design I O N A Q b rel

private theorem build {N A Q b : ℕ} {I O : Type} {fi : Fintype I} {fo : Fintype O}
    {rel : I → O → Prop} (spec : @Design I O fi fo N A Q b rel) (pos : 0 < A*Q) :
    Built N A Q b := by
  have ne : Nonempty O := Fintype.card_pos_iff.mp (spec.size.symm ▸ pos)
  exact ⟨I,O,fi,fo,ne,rel,spec⟩

theorem design_at {k U y p : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hu : 0 < U) (hy : 1 < y) (ky : k < y) (wy : width k ≤ y)
    (lower : y^P k U < p)
    (h₁ : 2*factor (Width k × Fin (width k)) (y^10) ≤ y^P k U)
    (h₂ : budget k (Fin (width k)) (y^10) ≤ y^P k U) :
    Built (p^J k) (y^area k U) (p^E k) (y^10) := by
  have : Nonempty (Fin (width k)) := ⟨⟨0,width_pos hk⟩⟩
  have le : y ≤ y^U := Nat.le_self_pow hu.ne' _
  have pp : y^U < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hy.le (Nat.le_mul_of_pos_left _ (by omega))) lower
  have gap : Fintype.card (Fin (width k)) * (y^U)^(k+1) < p := by
    rw [Fintype.card_fin]
    have h := Nat.mul_le_mul_right ((y^U)^(k+1)) (wy.trans le)
    refine h.trans_lt ?_
    rw [← pow_succ',← pow_mul,mul_comm U]
    exact lower
  have spec := design (u := y^U) (k := k) (J := Fin (width k)) (b := y^10)
    (p := p) (by positivity) (ky.trans_le le) (by positivity) pp.le gap
    (h₁.trans lower.le) (h₂.trans_lt lower)
  rw [Fintype.card_fin,← pow_mul] at spec
  have pos : 0 < p := by omega
  exact build spec (by positivity)

end
end EightCycle.Power
