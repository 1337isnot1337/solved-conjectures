import Conjectures.QuadraticTriplicateRadicalTest.Lin
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Functionals and lifts on binary spaces

Linear algebra over the binary field used by the radical test of
`results/quadratic-triplicate-functions/RADICALS.md`: extension of functionals, lifting through
an additive map, and the character count of the functionals annihilating an image.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

section ext

variable {D W Y : Type*} [AddCommGroup D] [Module (ZMod 2) D] [AddCommGroup W] [Module (ZMod 2) W]
  [AddCommGroup Y] [Module (ZMod 2) Y]

/-- A functional vanishing on the kernel of `f` factors through `f`. -/
lemma exists_comp_eq (f : D →+ W) (φ : D →+ ZMod 2) (h : ∀ d, f d = 0 → φ d = 0) :
    ∃ a : W →+ ZMod 2, ∀ d, a (f d) = φ d := by
  let fl := f.toZModLinearMap 2
  let φl := φ.toZModLinearMap 2
  have hker : LinearMap.ker fl ≤ LinearMap.ker φl := fun d hd => h d hd
  let g := (LinearMap.ker fl).liftQ fl le_rfl
  have hg : LinearMap.ker g = ⊥ := Submodule.ker_liftQ_eq_bot _ _ le_rfl le_rfl
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective g hg
  let φ' := (LinearMap.ker fl).liftQ φl hker
  refine ⟨(φ' ∘ₗ g').toAddMonoidHom, fun d => ?_⟩
  have e1 : f d = g (Submodule.Quotient.mk d) := rfl
  have e2 : g' (g (Submodule.Quotient.mk d)) = Submodule.Quotient.mk d := by
    rw [← LinearMap.comp_apply, hg', LinearMap.id_apply]
  change φ' (g' (f d)) = φ d
  rw [e1, e2]
  rfl

/-- A map whose image lies in the image of `f` lifts through `f`. -/
lemma exists_lift (f : D →+ W) (g : Y →+ W) (h : ∀ y, ∃ d, f d = g y) :
    ∃ L : Y →+ D, ∀ y, f (L y) = g y := by
  let fl := f.toZModLinearMap 2
  let gl := g.toZModLinearMap 2
  have hmem : ∀ y, gl y ∈ LinearMap.range fl := fun y => by
    obtain ⟨d, hd⟩ := h y; exact ⟨d, hd⟩
  obtain ⟨L, hL⟩ := Module.projective_lifting_property fl.rangeRestrict
    (LinearMap.codRestrict _ gl hmem) (LinearMap.surjective_rangeRestrict fl)
  refine ⟨L.toAddMonoidHom, fun y => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hL y)
  exact this

end ext

section count

variable {D W : Type*} [AddCommGroup D] [Module (ZMod 2) D] [Fintype D] [DecidableEq D]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- Two vectors, the second outside the span of the first, are separated by a functional. -/
lemma exists_sep {w₁ w₂ : W} (h0 : w₂ ≠ 0) (h1 : w₂ ≠ w₁) :
    ∃ c : W →+ ZMod 2, c w₁ = 0 ∧ c w₂ = 1 := by
  obtain ⟨φ₂, hφ₂⟩ := exists_fn h0
  have h12 : w₁ + w₂ ≠ 0 := fun e => h1 (eq_iff_add_eq_zero.2 e).symm
  obtain ⟨φ₁, hφ₁⟩ := exists_fn h12
  rcases zmod2_cases (φ₂ w₁) with e | e
  · exact ⟨φ₂, e, hφ₂⟩
  · rw [map_add] at hφ₁
    rcases zmod2_cases (φ₁ w₁) with e' | e'
    · refine ⟨φ₁, e', ?_⟩; rw [e', zero_add] at hφ₁; exact hφ₁
    · refine ⟨φ₁ + φ₂, ?_, ?_⟩
      · rw [AddMonoidHom.add_apply, e, e']; decide
      · rw [e'] at hφ₁
        have : φ₁ w₂ = 0 := by
          generalize φ₁ w₂ = t at hφ₁; revert t; decide
        rw [AddMonoidHom.add_apply, this, hφ₂, zero_add]

/-- The functionals killing the image of `g`, counted by characters. -/
lemma card_ann (g : D →+ W) :
    (univ.filter fun a : W →+ ZMod 2 => ∀ d, a (g d) = 0).card * Fintype.card D
      = Fintype.card W * (univ.filter fun d => g d = 0).card := by
  have h1 : ∑ a : W →+ ZMod 2, ∑ d, sg (a (g d))
      = ((univ.filter fun a : W →+ ZMod 2 => ∀ d, a (g d) = 0).card : ℤ) * Fintype.card D := by
    have : ∀ a : W →+ ZMod 2, ∑ d, sg (a (g d))
        = if (∀ d, a (g d) = 0) then (Fintype.card D : ℤ) else 0 := by
      intro a
      have := sum_sg_hom (a.comp g)
      simp only [AddMonoidHom.comp_apply] at this
      rw [this]
      congr 1
      apply propext
      constructor
      · intro h d; simpa using DFunLike.congr_fun h d
      · intro h; exact AddMonoidHom.ext fun d => by simpa using h d
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ d, ∑ a : W →+ ZMod 2, sg (a (g d))
      = (Fintype.card W : ℤ) * (univ.filter fun d => g d = 0).card := by
    simp_rw [sum_sg_fn, card_fn]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_comm] at h2
  exact_mod_cast h1.symm.trans h2

/-- The number of functionals with prescribed values `0, 1` at two independent vectors. -/
lemma card_sep {w₁ w₂ : W} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) (h12 : w₁ ≠ w₂) :
    4 * (univ.filter fun c : W →+ ZMod 2 => c w₁ = 0 ∧ c w₂ = 1).card = Fintype.card W := by
  have hsplit : ∀ c : W →+ ZMod 2,
      (if c w₁ = 0 ∧ c w₂ = 1 then (4 : ℤ) else 0)
        = 1 + sg (c w₁) - sg (c w₂) - sg (c (w₁ + w₂)) := by
    intro c
    rw [map_add]
    rcases zmod2_cases (c w₁) with e | e <;> rcases zmod2_cases (c w₂) with f | f <;>
      rw [e, f] <;> decide
  have h12' : w₁ + w₂ ≠ 0 := fun e => h12 (eq_iff_add_eq_zero.2 e)
  have hs := Finset.sum_congr rfl fun c (_ : c ∈ (univ : Finset (W →+ ZMod 2))) => hsplit c
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_sg_fn,
    sum_sg_fn, sum_sg_fn, ite_eq_right_iff.2 (fun e => absurd e h1),
    ite_eq_right_iff.2 (fun e => absurd e h2), ite_eq_right_iff.2 (fun e => absurd e h12'),
    ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, card_univ, card_fn, nsmul_eq_mul] at hs
  have : ((univ.filter fun c : W →+ ZMod 2 => c w₁ = 0 ∧ c w₂ = 1).card : ℤ) * 4
      = Fintype.card W := by linarith
  have := congrArg (fun z : ℤ => z) this
  omega

end count

end QuadraticTriplicateRadicalTest
