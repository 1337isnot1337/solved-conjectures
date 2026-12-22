import Conjectures.MooreDoubleBasic
import Mathlib.Data.Rat.Lemmas

/-! A finite family of rationals closed under x ↦ x² − 2 consists
of integers. A maximal reduced denominator cannot grow upon squaring. -/

namespace MooreGap.Double
open Finset

theorem integers {I : Type} [Fintype I] (q : I → ℚ)
    (h : ∀ i, ∃ j, q j = (q i)^2 - 2) (i : I) : (q i).den = 1 := by
  obtain ⟨a,_,big⟩ := exists_max_image (univ : Finset I) (fun t => (q t).den)
    ⟨i,mem_univ i⟩
  obtain ⟨b,eq⟩ := h a
  have le := big b (mem_univ b)
  rw [eq,sq,Rat.sub_ofNat_den,Rat.mul_self_den] at le
  have small : (q a).den ≤ 1 := by
    simpa using Nat.le_of_mul_le_mul_right
      (show (q a).den * (q a).den ≤ 1 * (q a).den by simpa using le) (q a).den_pos
  exact le_antisymm ((big i (mem_univ i)).trans small) (q i).den_pos

theorem forbidden {I : Type} [Fintype I] (q : I → ℚ)
    (h : ∀ i, ∃ j, q j = (q i)^2 - 2) (i : I)
    (lo : 1 < (q i:ℝ)) (hi : (q i:ℝ) < 2) : False := by
  have a : ((q i).num:ℝ) = (q i:ℝ) := by
    exact_mod_cast Rat.coe_int_num_of_den_eq_one (integers q h i)
  rw [← a] at lo hi
  have l : 1 < (q i).num := by exact_mod_cast lo
  have u : (q i).num < 2 := by exact_mod_cast hi
  omega

end MooreGap.Double
