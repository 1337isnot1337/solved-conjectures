import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.ErdosPurdyTriangleShapes.Blocks
import Conjectures.ErdosPurdyTriangleShapes.Shapes

/-!
# Similar point sets

Turning or reflecting the angles of every circle separately, changing the common center, the
planes and the scale are all induced by a similarity of the space.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real ComplexConjugate

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : ℕ}

/-- The two axes of every plane. -/
noncomputable def axes (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (p : Fin r × Fin 2) : E :=
  φ p.1 (Complex.orthonormalBasisOneI p.2)

lemma axes_orthonormal {φ : Fin r → ℂ →ₗᵢ[ℝ] E} (h : ∀ i j, i ≠ j → ∀ z w, ⟪φ i z, φ j w⟫ = 0) :
    Orthonormal ℝ (axes φ) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  unfold axes
  by_cases hij : i = j
  · subst hij
    rw [LinearIsometry.inner_map_map, orthonormal_iff_ite.1 Complex.orthonormalBasisOneI.orthonormal]
    simp
  · rw [h i j hij]; simp [hij]

/-- A linear isometry carries one family of orthogonal planes to another. -/
lemma exists_ambient (hE : Module.finrank ℝ E = 2 * r) {φ ψ : Fin r → ℂ →ₗᵢ[ℝ] E}
    (hφ : ∀ i j, i ≠ j → ∀ z w, ⟪φ i z, φ j w⟫ = 0)
    (hψ : ∀ i j, i ≠ j → ∀ z w, ⟪ψ i z, ψ j w⟫ = 0) :
    ∃ G : E ≃ₗᵢ[ℝ] E, ∀ i z, G (φ i z) = ψ i z := by
  have hc : Fintype.card (Fin r × Fin 2) = Module.finrank ℝ E := by
    rw [hE, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have basis : ∀ {φ : Fin r → ℂ →ₗᵢ[ℝ] E}, (∀ i j, i ≠ j → ∀ z w, ⟪φ i z, φ j w⟫ = 0) →
      ∃ b : OrthonormalBasis (Fin r × Fin 2) ℝ E, ⇑b = axes φ := fun {φ} h => by
    have h1 := axes_orthonormal h
    exact ⟨OrthonormalBasis.mk h1 (h1.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge,
      OrthonormalBasis.coe_mk _ _⟩
  obtain ⟨b, hb⟩ := basis hφ
  obtain ⟨c, hc'⟩ := basis hψ
  refine ⟨b.equiv c (Equiv.refl _), fun i z => ?_⟩
  have h1 : ∀ k, b.equiv c (Equiv.refl _) (φ i (Complex.orthonormalBasisOneI k)) =
      ψ i (Complex.orthonormalBasisOneI k) := fun k => by
    have := b.equiv_apply_basis c (Equiv.refl _) (i, k)
    rw [hb, hc'] at this; exact this
  rw [← Complex.orthonormalBasisOneI.sum_repr z]
  simp only [map_sum, map_smul, h1]

/-- The set of angles `c + F` or `c - F`. -/
def Moved (c : Real.Angle) (W F : Finset Real.Angle) : Prop :=
  F = W.image (fun z => c + z) ∨ F = W.image fun z => c - z

lemma exists_turn (φ : ℂ →ₗᵢ[ℝ] E) {c : Real.Angle} {W F : Finset Real.Angle} (h : Moved c W F) :
    ∃ ψ : ℂ →ₗᵢ[ℝ] E, (∀ z, ∃ w, ψ z = φ w) ∧ ∀ o ρ, arc φ o ρ F = arc ψ o ρ W := by
  rcases h with rfl | rfl
  · refine ⟨φ.comp (rotation c.toCircle).toLinearIsometry, fun z => ⟨_, rfl⟩, fun o ρ => ?_⟩
    unfold arc
    rw [image_image]
    refine image_congr fun θ _ => ?_
    unfold ept cpt
    rw [Function.comp_apply, Real.Angle.toCircle_add, Circle.coe_mul]
    rfl
  · refine ⟨φ.comp ((rotation c.toCircle).toLinearIsometry.comp Complex.conjLIE.toLinearIsometry),
      fun z => ⟨_, rfl⟩, fun o ρ => ?_⟩
    unfold arc
    rw [image_image]
    refine image_congr fun θ _ => ?_
    unfold ept cpt
    rw [Function.comp_apply, sub_eq_add_neg, Real.Angle.toCircle_add, Real.Angle.toCircle_neg,
      Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl

/-- Two point sets are similar. -/
def SimilarSets (S T : Finset E) : Prop := ∃ g : E ≃ᵈ E, T = S.image g

lemma SimilarSets.symm {S T : Finset E} (h : SimilarSets S T) : SimilarSets T S := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g.symm, ?_⟩
  have h1 : ⇑g.symm ∘ ⇑g = id := by ext x; simp
  rw [image_image, h1, image_id]

lemma SimilarSets.trans {S T U : Finset E} (h : SimilarSets S T) (h' : SimilarSets T U) :
    SimilarSets S U := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨g', rfl⟩ := h'
  refine ⟨g.trans g', ?_⟩
  rw [image_image]; rfl

lemma SimilarSets.refl (S : Finset E) : SimilarSets S S :=
  
  ⟨DilationEquiv.refl E, by rw [show ⇑(DilationEquiv.refl E) = id from rfl, image_id]⟩

/-- Similarity of finite point sets. -/
def simSetoid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Setoid (Finset E) := ⟨SimilarSets, SimilarSets.refl, SimilarSets.symm, SimilarSets.trans⟩

/-- A similarity does not change the counts of similar triangles. -/
lemma N_image {τ : Target} (hL : τ.L = Set.Ioi 0) (g : E ≃ᵈ E) (S : Finset E) :
    τ.N (S.image g) = τ.N S := by
  have h1 : S.image g = S.map ⟨g, g.injective⟩ := by rw [map_eq_image]; rfl
  rw [h1]
  refine cnt_image _ S (fun x y z => ?_) τ.isSym τ.isSym
  obtain ⟨ρ, hρ, hd⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist (g x) (g y) = ρ * dist x y :=
    ⟨Dilation.ratio g, by exact_mod_cast Dilation.ratio_pos g, fun x y => Dilation.dist_eq g x y⟩
  change τ.Q (g x) (g y) (g z) ↔ τ.Q x y z
  unfold Target.Q Mat
  simp only [hd, hL, Set.mem_Ioi]
  constructor
  · rintro ⟨q, hq, t, ht, h1, h2, h3⟩
    refine ⟨q, hq, t / ρ, by positivity, ?_, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, eq_div_iff hρ.ne', mul_comm] <;> assumption
  · rintro ⟨q, hq, t, ht, h1, h2, h3⟩
    refine ⟨q, hq, ρ * t, by positivity, ?_, ?_, ?_⟩ <;> rw [mul_assoc] <;> congr 1

lemma Circles.ortho {P : Fin r → Submodule ℝ E} {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ρ : Fin r → ℝ}
    (h : Circles P φ ρ) (i j : Fin r) (hij : i ≠ j) (z w : ℂ) : ⟪φ i z, φ j w⟫ = 0 :=
  Submodule.isOrtho_iff_inner_eq.1 (h.frame.ortho i j hij) _ (h.mem i z) _ (h.mem j w)

/-- Configurations with the same angles up to turns and reflections are similar. -/
theorem similar_conf (hE : Module.finrank ℝ E = 2 * r) {P P' : Fin r → Submodule ℝ E}
    {φ φ' : Fin r → ℂ →ₗᵢ[ℝ] E} {ρ ρ' : Fin r → ℝ} (h : Circles P φ ρ) (h' : Circles P' φ' ρ')
    {l : ℝ} (hl : 0 < l) (hρ : ∀ i, ρ' i = l * ρ i) {o o' : E} {c : Fin r → Real.Angle}
    {W F : Fin r → Finset Real.Angle} (hF : ∀ i, Moved (c i) (W i) (F i)) :
    SimilarSets (conf φ o ρ W) (conf φ' o' ρ' F) := by
  choose ψ hψ hψ' using fun i => exists_turn (φ' i) (hF i)
  obtain ⟨G, hG⟩ := exists_ambient hE h.ortho (ψ := ψ) fun i j hij z w => by
    obtain ⟨z', hz⟩ := hψ i z
    obtain ⟨w', hw⟩ := hψ j w
    rw [hz, hw]; exact h'.ortho i j hij _ _
  let g : E ≃ᵈ E := (((IsometryEquiv.subRight o).trans G.toIsometryEquiv).toDilationEquiv).trans
    (DilationEquiv.smulTorsor o' hl.ne')
  have hg : ∀ x, g x = o' + l • G (x - o) := fun x => by
    change l • G (x - o) +ᵥ o' = _
    rw [vadd_eq_add, add_comm]
  refine ⟨g, ?_⟩
  unfold conf
  rw [biUnion_image]
  refine biUnion_congr rfl fun i _ => ?_
  rw [hψ' i, hρ i]
  unfold arc
  rw [image_image]
  refine image_congr fun θ _ => ?_
  rw [Function.comp_apply, hg]
  unfold ept cpt
  rw [add_sub_cancel_left, map_smul, hG, smul_smul]

end ErdosPurdyTriangleShapes
