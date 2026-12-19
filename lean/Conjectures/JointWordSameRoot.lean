import Conjectures.JointWordPowerCDF

/-! The root convention identifies cyclic conjugates in either
orientation. Keep the group statement separate from evaluation. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {G D : Type} [Group G] [Group D] {x y z : G}

def SameRoot (x y : G) := IsConj x y ∨ IsConj x y⁻¹

theorem conjugate_inverse (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨a,by simp [mul_assoc]⟩

theorem conjugate_image (h : IsConj x y) (f : G →* D) : IsConj (f x) (f y) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f a,by simp⟩

theorem SameRoot.refl (x : G) : SameRoot x x := Or.inl (IsConj.refl _)

theorem SameRoot.symm (h : SameRoot x y) : SameRoot y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  exact Or.inr (by simpa only [inv_inv] using conjugate_inverse h.symm)

theorem SameRoot.trans (h : SameRoot x y) (k : SameRoot y z) : SameRoot x z := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inr (h.trans (conjugate_inverse k))
  exact Or.inl (by simpa only [inv_inv] using h.trans (conjugate_inverse k))

theorem SameRoot.reverse (h : SameRoot x y) : SameRoot x y⁻¹ := by
  simpa only [SameRoot,inv_inv,or_comm] using h

theorem SameRoot.power (h : SameRoot x y) (n : ℕ) : SameRoot (x^n) (y^n) := by
  rcases h with h | h
  · exact Or.inl (h.pow _)
  exact Or.inr (by simpa only [inv_pow] using h.pow n)

theorem SameRoot.image (h : SameRoot x y) (f : G →* D) : SameRoot (f x) (f y) := by
  rcases h with h | h
  · exact Or.inl (conjugate_image h f)
  exact Or.inr (by simpa using conjugate_image h f)

theorem SameRoot.rotate (x y : G) : SameRoot (x*y) (y*x) :=
  Or.inl (isConj_iff.mpr ⟨y,by simp [mul_assoc]⟩)

end
end FerayNonpower.Joint
