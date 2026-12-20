import Conjectures.FourierShiftBasic

/-! Compare the initial potential with the uniform distribution on the
support of the law. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

variable {G : Type} [Fintype G] {p : G → ℝ}

theorem law_support_pos (hp : Law p) :
    0 < (univ.filter fun x => 0 < p x).card := by
  have some : ∃ x, 0 < p x := by
    by_contra! bad
    have b := sum_nonpos (s:=univ) fun x _ => bad x
    rw [hp.mass] at b
    exact one_pos.not_ge b
  obtain ⟨x,h⟩ := some
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩

namespace Shift
variable [AddCommGroup G] [Module (ZMod 2) G]

theorem initial (hp : Law p) :
    -log ((univ.filter fun x => 0 < p x).card:ℝ) ≤ potential p ⊥ := by
  let N : ℝ := (univ.filter fun x => 0 < p x).card
  have pn : 0 < N := Nat.cast_pos.mpr (law_support_pos hp)
  let q (x : G) : ℝ := if 0 < p x then N⁻¹ else 0
  have hq : Law q := by
    refine ⟨fun x => ?_,?_⟩
    · unfold q
      split <;> positivity
    unfold q
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ pn.ne'
  have ac : AC p q := fun x hx => by simpa only [q,ite_eq_left hx] using inv_pos.mpr pn
  have h (x : G) : p x * log (p x/q x) = p x * log (p x) + p x * log N := by
    rcases (hp.nn x).eq_or_lt with e|px
    · simp [← e]
    rw [show q x = N⁻¹ from ite_eq_left px,div_inv_eq_mul,log_mul px.ne' pn.ne',mul_add]
  have b := nonneg hp hq ac
  simp only [KL,h,sum_add_distrib,← sum_mul,hp.mass,one_mul] at b
  simp only [potential,mass_bot]
  change -log N ≤ _
  linarith only [b]

end Shift
end
end FourierDim.Info
