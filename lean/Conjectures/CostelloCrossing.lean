import Conjectures.CostelloBoundary
import Conjectures.CostelloSeparation

namespace Costello
open Finset
noncomputable section

variable {q p : ℕ} [NeZero q] [NeZero p] {δ c : ℝ}

omit [NeZero q] [NeZero p] in
theorem mask_diff_le (D : ℕ) (x : ZMod q) (y : ZMod p) :
    |mask D x-mask D y| ≤ 1 := by
  obtain ⟨hx,hx'⟩ := mask_unit D x
  obtain ⟨hy,hy'⟩ := mask_unit D y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem crossing (D : ℕ) (hd : 0 < δ) (hc : 0 < c) (ha : Apart δ c)
    (x : ZMod q) (y : ZMod p) :
    |mask D x-mask D y| ≤ band D δ x + c⁻¹ * ‖chi 1 x - chi 1 y‖^2 := by
  have hb : 0 ≤ band D δ x := add_nonneg (add_nonneg (near_nonneg _ _ _) (near_nonneg _ _ _))
    (near_nonneg _ _ _)
  by_cases he : mask D x = mask D y
  · rw [he,sub_self,abs_zero];positivity
  apply (mask_diff_le D x y).trans
  by_cases h : 1 ≤ band D δ x
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hx : δ < |coordinate x-0| ∧ δ < |coordinate x-1| ∧ δ < |coordinate x-radius D| := by
    unfold band near at h
    split_ifs at h <;> simp_all
  obtain ⟨h1,h2⟩ := coord_mem x
  obtain ⟨h3,h4⟩ := coord_mem y
  rw [sub_zero,abs_of_nonneg h1,abs_of_nonpos (sub_nonpos.mpr h2)] at hx
  have hz : δ ≤ |coordinate x-coordinate y| := by
    by_contra! hz
    have hh := abs_lt.mp hz
    apply he
    rw [mask,mask]
    classical
    apply ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    unfold Inside
    rcases lt_abs.mp hx.2.2 with h|h
    · constructor <;> rintro ⟨_,_⟩ <;> exfalso <;> linarith
    · exact iff_of_true ⟨by linarith,by linarith⟩ ⟨by linarith [hx.1],by linarith⟩
  apply le_add_of_nonneg_of_le hb
  rw [phase_coord,phase_coord,← div_eq_inv_mul,le_div_iff₀ hc,one_mul]
  exact ha _ _ hx.1.le (by linarith [hx.2.1]) h3 h4 hz

end
end Costello
