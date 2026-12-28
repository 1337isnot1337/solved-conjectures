import Conjectures.ErdosPurdyIsoscelesTriangles.Stability
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Circles in planes and regular polygons

A circle in a plane is parametrized by the complex unit circle.  `gon n` is the regular `n`-gon.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_plane_iso {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) :
    ∃ φ : ℂ →ₗᵢ[ℝ] E, (∀ z, φ z ∈ P) ∧ ∀ x ∈ P, ∃ z, φ z = x := by
  let e : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.equiv (stdOrthonormalBasis ℝ P)
    (finCongr hP.symm)
  refine ⟨P.subtypeₗᵢ.comp e.toLinearIsometry, fun z => (e z).2, fun x hx => ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
  simp

/-- The point of the circle of radius `ρ` about `o` with parameter `z`. -/
noncomputable def cpt (φ : ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : ℝ) (z : Circle) : E := o + ρ • φ (z : ℂ)

lemma cpt_sub (φ : ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : ℝ) (z : Circle) : cpt φ o ρ z - o = ρ • φ (z : ℂ) := by
  simp [cpt]

lemma cpt_injective (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (cpt φ o ρ) := by
  intro z z' h
  have := smul_right_injective E hρ.ne' (add_left_cancel h)
  exact Circle.coe_injective (φ.injective this)

lemma cpt_onCirc {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ z, φ z ∈ P) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) (z : Circle) : OnCirc o P ρ (cpt φ o ρ z) := by
  refine ⟨by rw [cpt_sub]; exact P.smul_mem _ (hφ _), ?_⟩
  rw [cpt_sub, norm_smul, φ.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le]

lemma exists_cpt {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ x ∈ P, ∃ z, φ z = x) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) {x : E} (hx : OnCirc o P ρ x) : ∃ z, cpt φ o ρ z = x := by
  obtain ⟨z, hz⟩ := hφ _ (P.smul_mem ρ⁻¹ hx.1)
  have hn : ‖z‖ = 1 := by
    rw [← φ.norm_map, hz, norm_smul, hx.2, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_cancel₀ hρ.ne']
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
  change o + ρ • φ z = x
  rw [hz, smul_inv_smul₀ hρ.ne']; abel

lemma dist_cpt (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) (z z' : Circle) :
    dist (cpt φ o ρ z) (cpt φ o ρ z') = ρ * ‖(z : ℂ) - z'‖ := by
  rw [dist_eq_norm, cpt, cpt, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, ← map_sub,
    φ.norm_map, Real.norm_of_nonneg hρ.le]

/-! ### Regular polygons -/

/-- A primitive root of unity on the circle. -/
noncomputable def zet (n : ℕ) : Circle := Circle.exp (2 * Real.pi / n)

lemma zet_prim {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zet n) n := by
  have h := Complex.isPrimitiveRoot_exp n hn
  refine IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) ?_ Circle.coe_injective
  convert h using 1
  change ((zet n : Circle) : ℂ) = _
  rw [zet, Circle.coe_exp]
  congr 1
  push_cast; ring

/-- The vertices of the regular `n`-gon containing `1`. -/
noncomputable def gon (n : ℕ) : Finset Circle := (range n).image fun k => zet n ^ k

lemma mem_gon {n : ℕ} (hn : n ≠ 0) {z : Circle} : z ∈ gon n ↔ z ^ n = 1 := by
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := mem_image.1 h
    rw [← pow_mul, mul_comm, pow_mul, (zet_prim hn).pow_eq_one, one_pow]
  · intro h
    have h1 : IsPrimitiveRoot ((zet n : Circle) : ℂ) n :=
      (zet_prim hn).map_of_injective (f := Circle.coeHom) Circle.coe_injective
    have : NeZero n := ⟨hn⟩
    obtain ⟨k, hk, hkz⟩ := h1.eq_pow_of_pow_eq_one (ξ := (z : ℂ)) (by rw [← Circle.coe_pow, h]; rfl)
    exact mem_image.2 ⟨k, mem_range.2 hk, Circle.coe_injective (by rw [← hkz]; rfl)⟩

lemma card_gon {n : ℕ} (hn : n ≠ 0) : #(gon n) = n := by
  rw [gon, card_image_of_injOn, card_range]
  intro a ha b hb h
  exact (zet_prim hn).pow_inj (mem_range.1 ha) (mem_range.1 hb) h

lemma exists_new_circ {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) (S : Finset E) : ∃ x, x ∉ S ∧ OnCirc o P ρ x := by
  obtain ⟨φ, h1, _⟩ := exists_plane_iso hP
  have hc : #S < #((gon (#S + 1)).image (cpt φ o ρ)) := by
    rw [card_image_of_injective _ (cpt_injective φ o hρ), card_gon (by omega)]; omega
  obtain ⟨x, hx, hxS⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨z, _, rfl⟩ := mem_image.1 hx
  exact ⟨_, hxS, cpt_onCirc h1 o hρ z⟩

end ErdosPurdyIsoscelesTriangles
