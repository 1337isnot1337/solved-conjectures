import Conjectures.MooreBiBasic

namespace MooreGap.Bi
open Finset Matrix Spectrum
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem other (h : A.IsHermitian) {w y : V → ℝ} {a b : ℝ}
    (ew : A *ᵥ w = a • w) (ey : A *ᵥ y = b • y) (diff : a ≠ b)
    {i j l : V} (hi : w ⬝ᵥ column h i ≠ 0) (hj : y ⬝ᵥ column h j ≠ 0)
    (li : l ≠ i) (lj : l ≠ j) :
    ∃ x : V → ℝ, A *ᵥ x = h.eigenvalues l • x ∧ w ⬝ᵥ x = 0 ∧ y ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  by_cases eq : h.eigenvalues l = a
  · obtain ⟨x,ex,wx,ne⟩ := adjust h ew hi li
    exact ⟨x,ex,wx,Classical.byContradiction fun nz => diff (eq.symm.trans (equal h ey ex nz)),ne⟩
  obtain ⟨x,ex,yx,ne⟩ := adjust h ey hj lj
  exact ⟨x,ex,Classical.byContradiction fun nz => eq (equal h ew ex nz),yx,ne⟩

end
end MooreGap.Bi
