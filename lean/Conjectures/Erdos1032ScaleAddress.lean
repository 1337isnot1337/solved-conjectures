import Conjectures.Erdos1032ScaleWord

/-! A power-of-two number of rows can address every prescribed column by reduction modulo R. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

theorem address (u h R : ℕ) (pos : 0 < R) (room : R ≤ 2^u) :
    Nonempty (Address (u+h) (2^u) R (2^h)) := by
  let col (i : Fin (2^u)) : Fin R := ⟨i.val % R,Nat.mod_lt _ pos⟩
  let read := (digits u h).trans ((number u).prodCongr (number h))
  refine ⟨⟨read,col,?_,bit u h,?_⟩⟩
  · intro j
    exact ⟨⟨j.val,j.isLt.trans_le room⟩,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  intro x y
  simp only [read,Equiv.trans_apply,split]
  rfl

end
end Erdos1032.Scale
