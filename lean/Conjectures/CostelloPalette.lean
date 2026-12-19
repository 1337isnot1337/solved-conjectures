import Conjectures.CostelloMismatch

namespace Costello
open Finset
noncomputable section

variable {q p : ℕ} [NeZero q] [NeZero p] {D : ℕ}

structure Palette (D q : ℕ) where
  red : ZMod q → ℝ
  blue : ZMod q → ℝ
  hr : ∀ x, 0 ≤ red x
  hb : ∀ x, 0 ≤ blue x
  total : ∀ x, red x + blue x = mask D x

namespace Palette
variable (P : Palette D q)

omit [NeZero q] in
theorem red_unit : UnitRange P.red :=
  fun x => ⟨P.hr x,(le_add_of_nonneg_right (P.hb x)).trans
    ((P.total x).le.trans (mask_unit D x).2)⟩

omit [NeZero q] in
theorem blue_unit : UnitRange P.blue :=
  fun x => ⟨P.hb x,(le_add_of_nonneg_left (P.hr x)).trans
    ((P.total x).le.trans (mask_unit D x).2)⟩

variable {s : Finset (ZMod q)} (F : s → ZMod p) (hs : s.Nonempty)

def move (P : Palette D q) (F : s → ZMod p) (hs : s.Nonempty) : Palette D p where
  red y := mask D y * transport F P.red y
  blue y := mask D y * (1 - transport F P.red y)
  hr y := mul_nonneg (mask_unit D y).1 (transport_unit F hs P.red_unit y).1
  hb y := mul_nonneg (mask_unit D y).1 (sub_nonneg.mpr (transport_unit F hs P.red_unit y).2)
  total y := by ring

theorem sum_preserved (y : ZMod p) :
    transport F P.red y + transport F P.blue y = transport F (mask D) y := by
  have h := transport_add F P.red P.blue
  rw [show (fun x => P.red x + P.blue x) = mask D from funext P.total] at h
  exact (congrFun h y).symm

theorem move_error (y : ZMod p) :
    |(P.move F hs).red y - transport F P.red y| ≤ leakage F D y ∧
    |(P.move F hs).blue y - transport F P.blue y| ≤ leakage F D y := by
  have h1 := (transport_unit F hs P.red_unit y).1
  have h2 := (transport_unit F hs P.blue_unit y).1
  have h := leak_bounds F D hs y
  rw [← P.sum_preserved] at h
  simp only [move]
  have hm : mask D y = 0 ∨ mask D y = 1 := by unfold mask;split <;> simp
  rcases hm with he|he
  · rw [he,sub_zero,abs_of_nonneg (add_nonneg h1 h2)] at h
    simp only [he,zero_mul,zero_sub,abs_neg,abs_of_nonneg h1,abs_of_nonneg h2]
    constructor <;> linarith
  · rw [he] at h
    simp only [he,one_mul,sub_self,abs_zero]
    refine ⟨leakage_nonneg _ _ _,?_⟩
    rw [show ∀ u v : ℝ, 1-u-v = -(u+v-1) by intros;ring,abs_neg]
    exact h
end Palette

end
end Costello
