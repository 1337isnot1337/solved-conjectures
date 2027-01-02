import Conjectures.ErdosPurdyTriangleShapes.SixDim
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Counting in angle coordinates

Points of a circle are parametrized by `Real.Angle`.  The counts of triangles with two or three
vertices on one circle become numbers of translates inside finite sets of angles.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

/-! ### Translates -/

section Group

variable {G : Type*} [AddCommGroup G]

/-- The number of points of `F` whose translate by `θ` lies in `F`. -/
noncomputable def sh (θ : G) (F : Finset G) : ℕ := #{x ∈ F | x + θ ∈ F}

/-- The number of points of `F` with both translates by `± θ` in `F`. -/
noncomputable def ctr (θ : G) (F : Finset G) : ℕ := #{x ∈ F | x + θ ∈ F ∧ x - θ ∈ F}

/-- Ordered pairs with difference `± θ`. -/
noncomputable def pr (θ : G) (F : Finset G) : ℕ := #{p ∈ F ×ˢ F | p.1 - p.2 = θ ∨ p.1 - p.2 = -θ}

lemma card_diff (θ : G) (F : Finset G) : #{p ∈ F ×ˢ F | p.1 - p.2 = θ} = sh θ F := by
  unfold sh
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    refine ⟨h.1.2, ?_⟩
    rw [← h.2, add_sub_cancel]; exact h.1.1
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    simp only [mem_filter, mem_product] at h h' he ⊢
    rw [he] at h
    rw [Prod.mk.injEq]
    exact ⟨sub_left_injective (h.2.trans h'.2.symm), he⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact ⟨(y + θ, y), by simp [h1, h2], rfl⟩

lemma card_diff_neg (θ : G) (F : Finset G) : #{p ∈ F ×ˢ F | p.1 - p.2 = -θ} = sh θ F := by
  rw [← card_diff]
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, by rw [← neg_sub, h.2, neg_neg]⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢; tauto
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product] at h
    exact ⟨(y, x), by
      simp only [mem_filter, mem_product]
      exact ⟨⟨h.1.2, h.1.1⟩, by rw [← neg_sub, h.2]⟩, rfl⟩

lemma sh_neg (θ : G) (F : Finset G) : sh (-θ) F = sh θ F := by
  rw [← card_diff, card_diff_neg]

lemma pr_eq {θ : G} (h : 2 • θ ≠ 0) (F : Finset G) : pr θ F = 2 * sh θ F := by
  unfold pr
  rw [filter_or, card_union_of_disjoint, card_diff, card_diff_neg, two_mul]
  rw [Finset.disjoint_left]
  intro p h1 h2
  refine h ?_
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero, ← (mem_filter.1 h1).2]
  exact ((mem_filter.1 h1).2.symm ▸ (mem_filter.1 h2).2.symm)

lemma pr_le (θ : G) (F : Finset G) : pr θ F ≤ 2 * sh θ F := by
  unfold pr
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  rw [card_diff, card_diff_neg, two_mul]

lemma sh_le (θ : G) (F : Finset G) : sh θ F ≤ #F := card_filter_le _ _

lemma ctr_le (θ : G) (F : Finset G) : ctr θ F ≤ #F := card_filter_le _ _

end Group

/-! ### Points of a circle -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The point of the circle with angle `θ`. -/
noncomputable def ept (φ : ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : ℝ) (θ : Real.Angle) : E :=
  cpt φ o ρ θ.toCircle

lemma toCircle_injective : Function.Injective Real.Angle.toCircle := by
  intro a b h
  rw [← Real.Angle.arg_toCircle a, h, Real.Angle.arg_toCircle]

lemma exists_toCircle (z : Circle) : ∃ θ : Real.Angle, θ.toCircle = z :=
  ⟨(Complex.arg z : ℝ), by rw [Real.Angle.toCircle_coe, Circle.exp_arg]⟩

lemma ept_injective (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (ept φ o ρ) := (cpt_injective φ o hρ).comp toCircle_injective

lemma ept_onCirc {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ z, φ z ∈ P) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) (θ : Real.Angle) : ept φ o ρ θ - o ∈ P ∧ ‖ept φ o ρ θ - o‖ = ρ :=
  cpt_onCirc hφ o hρ _

lemma dist_ept (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) (θ ψ : Real.Angle) :
    dist (ept φ o ρ θ) (ept φ o ρ ψ) ^ 2 = 2 * ρ ^ 2 * (1 - (θ - ψ).cos) := by
  unfold ept
  rw [dist_cpt φ o hρ, mul_pow, Real.Angle.coe_toCircle, Real.Angle.coe_toCircle,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_eq_add_neg θ, Real.Angle.cos_add,
    Real.Angle.cos_neg, Real.Angle.sin_neg]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add]
  have h1 := θ.cos_sq_add_sin_sq
  have h2 := ψ.cos_sq_add_sin_sq
  linear_combination ρ ^ 2 * (h1 + h2)

/-- The points with angles in `F`. -/
noncomputable def arc (φ : ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : ℝ) (F : Finset Real.Angle) : Finset E :=
  F.image (ept φ o ρ)

lemma card_arc (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) (F : Finset Real.Angle) :
    #(arc φ o ρ F) = #F := card_image_of_injective _ (ept_injective φ o hρ)

lemma exists_arc {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ x ∈ P, ∃ z, φ z = x) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) (X : Finset E) (hX : ∀ x ∈ X, x - o ∈ P ∧ ‖x - o‖ = ρ) :
    ∃ F : Finset Real.Angle, arc φ o ρ F = X := by
  refine ⟨X.preimage (ept φ o ρ) (ept_injective φ o hρ).injOn, ?_⟩
  ext x
  unfold arc
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨θ, h, rfl⟩; exact h
  · intro hx
    obtain ⟨z, hz⟩ := exists_cpt hφ hρ (x := x) (hX x hx)
    obtain ⟨θ, rfl⟩ := exists_toCircle z
    exact ⟨θ, by rw [show ept φ o ρ θ = x from hz]; exact hx, hz⟩

/-- Counting over images. -/
lemma tri_image {A : Type*} {f g k : A → E} (hf : Function.Injective f) (hg : Function.Injective g)
    (hk : Function.Injective k) (Q : E → E → E → Prop) (F G K : Finset A) :
    tri Q (F.image f) (G.image g) (K.image k) =
      #{t ∈ F ×ˢ G ×ˢ K | Q (f t.1) (g t.2.1) (k t.2.2)} := by
  symm
  unfold tri
  refine card_bij (fun t _ => (f t.1, g t.2.1, k t.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨mem_image_of_mem _ h.1.1, mem_image_of_mem _ h.1.2.1, mem_image_of_mem _ h.1.2.2⟩, h.2⟩
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨hf he.1, hg he.2.1, hk he.2.2⟩
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product, mem_image] at h
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, hq⟩ := h
    exact ⟨(a, b, c), by simp only [mem_filter, mem_product]; exact ⟨⟨ha, hb, hc⟩, hq⟩, rfl⟩

/-- Triangles with two vertices on one circle and one on another. -/
lemma tri_mixed {φ φ' : ℂ →ₗᵢ[ℝ] E} {o : E} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (Q : E → E → E → Prop) (F F' : Finset Real.Angle) (θ : Real.Angle)
    (hQ : ∀ a b c, Q (ept φ o ρ a) (ept φ o ρ b) (ept φ' o ρ' c) ↔ (a - b).cos = θ.cos) :
    tri Q (arc φ o ρ F) (arc φ o ρ F) (arc φ' o ρ' F') = pr θ F * #F' := by
  unfold arc
  rw [tri_image (ept_injective φ o hρ) (ept_injective φ o hρ) (ept_injective φ' o hρ')]
  unfold pr
  rw [← card_product]
  refine card_bij (fun t _ => ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product, hQ, Real.Angle.cos_eq_iff_eq_or_eq_neg] at h ⊢
    tauto
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢; tauto
  · rintro ⟨⟨x, y⟩, z⟩ h
    exact ⟨(x, y, z), by
      simp only [mem_filter, mem_product, hQ, Real.Angle.cos_eq_iff_eq_or_eq_neg] at h ⊢
      tauto, rfl⟩

/-- Triangles with two vertices on one circle when no angle fits. -/
lemma tri_mixed_zero {φ φ' : ℂ →ₗᵢ[ℝ] E} {o : E} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (Q : E → E → E → Prop) (F F' : Finset Real.Angle)
    (hQ : ∀ a b c, ¬ Q (ept φ o ρ a) (ept φ o ρ b) (ept φ' o ρ' c)) :
    tri Q (arc φ o ρ F) (arc φ o ρ F) (arc φ' o ρ' F') = 0 := by
  unfold arc
  rw [tri_image (ept_injective φ o hρ) (ept_injective φ o hρ) (ept_injective φ' o hρ')]
  exact card_eq_zero.2 (filter_eq_empty_iff.2 fun t _ => hQ _ _ _)

/-! ### Isosceles targets -/

/-- `Q` is the class of isosceles triangles with squared base `κ` times the squared legs. -/
def IsoClass (Q : E → E → E → Prop) (κ : ℝ) : Prop :=
  ∀ x y z, Q x y z ↔ x ≠ y ∧
    ((dist y z ^ 2 = dist z x ^ 2 ∧ dist x y ^ 2 = κ * dist y z ^ 2) ∨
      (dist z x ^ 2 = dist x y ^ 2 ∧ dist y z ^ 2 = κ * dist z x ^ 2) ∨
      (dist x y ^ 2 = dist y z ^ 2 ∧ dist z x ^ 2 = κ * dist x y ^ 2))

lemma Target.isoClass (τ : Target) (hL : τ.L = Set.Ioi 0) {g f : ℝ}
    (hs : (τ.a = g ∧ τ.b = g ∧ τ.c = f) ∨ (τ.a = f ∧ τ.b = g ∧ τ.c = g)) :
    IsoClass (τ.Q (E := E)) (f ^ 2 / g ^ 2) := by
  have ha := τ.pos
  have hb := ha.trans_le τ.hab
  have hc := hb.trans_le τ.hbc
  have hg : 0 < g := by rcases hs with h | h <;> [rw [← h.1]; rw [← h.2.1]] <;> assumption
  have hf : 0 < f := by rcases hs with h | h <;> [rw [← h.2.2]; rw [← h.1]] <;> assumption
  have hmem : ∀ q : ℝ × ℝ × ℝ, q ∈ τ.sides ↔ q = (f, g, g) ∨ q = (g, f, g) ∨ q = (g, g, f) := by
    intro q
    rw [τ.mem_sides]
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> tauto
  have hgf : g ^ 2 ≠ 0 := by positivity
  intro x y z
  have key : ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 < B → B ^ 2 = C ^ 2 →
      A ^ 2 = f ^ 2 / g ^ 2 * B ^ 2 → 0 < B / g ∧ A = B / g * f ∧ B = B / g * g ∧ C = B / g * g := by
    intro A B C hA hB hC hB0 h1 h2
    have e1 : B = C := (pow_left_inj₀ hB hC two_ne_zero).1 h1
    have e2 : B / g * g = B := div_mul_cancel₀ _ hg.ne'
    refine ⟨by positivity, ?_, e2.symm, by rw [e2, e1]⟩
    rw [← pow_left_inj₀ hA (by positivity) two_ne_zero, h2]
    field_simp
  constructor
  · intro hq
    refine ⟨τ.isSym.ne hq, ?_⟩
    obtain ⟨q, hq, t, ht, e1, e2, e3⟩ := hq
    rcases (hmem q).1 hq with rfl | rfl | rfl <;> dsimp only at e1 e2 e3 <;> rw [e1, e2, e3]
    · left; exact ⟨rfl, by field_simp⟩
    · right; left; exact ⟨rfl, by field_simp⟩
    · right; right; exact ⟨rfl, by field_simp⟩
  · rintro ⟨hxy, h⟩
    have h0 := dist_pos.2 hxy
    have hm : ∀ {t}, 0 < t → t ∈ τ.L := fun ht => by rw [hL]; exact ht
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hB : 0 < dist y z := by
        refine lt_of_le_of_ne dist_nonneg fun he => ?_
        rw [← he] at h2
        have : 0 < dist x y ^ 2 := by positivity
        rw [h2] at this; simp at this
      obtain ⟨k0, k1, k2, k3⟩ := key dist_nonneg dist_nonneg dist_nonneg hB h1 h2
      exact ⟨(f, g, g), (hmem _).2 (Or.inl rfl), _, hm k0, k1, k2, k3⟩
    · have hB : 0 < dist z x := by
        refine lt_of_le_of_ne dist_nonneg fun he => ?_
        have : 0 < dist x y ^ 2 := by positivity
        rw [← h1, ← he] at this; simp at this
      obtain ⟨k0, k1, k2, k3⟩ := key dist_nonneg dist_nonneg dist_nonneg hB h1 h2
      exact ⟨(g, f, g), (hmem _).2 (Or.inr (Or.inl rfl)), _, hm k0, k3, k1, k2⟩
    · obtain ⟨k0, k1, k2, k3⟩ := key dist_nonneg dist_nonneg dist_nonneg h0 h1 h2
      exact ⟨(g, g, f), (hmem _).2 (Or.inr (Or.inr rfl)), _, hm k0, k2, k3, k1⟩

/-- The angle condition for two points of a circle and one of an orthogonal circle. -/
lemma IsoClass.mixed {Q : E → E → E → Prop} {κ : ℝ} (hQ : IsoClass Q κ) (hκ : 0 < κ)
    {P P' : Submodule ℝ E} (hPP : P ⟂ P') {φ φ' : ℂ →ₗᵢ[ℝ] E} (hφ : ∀ z, φ z ∈ P)
    (hφ' : ∀ z, φ' z ∈ P') {o : E} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (a b c : Real.Angle) :
    Q (ept φ o ρ a) (ept φ o ρ b) (ept φ' o ρ' c) ↔
      (a - b).cos = 1 - κ * (ρ ^ 2 + ρ' ^ 2) / (2 * ρ ^ 2) := by
  have ho : ∀ a c, ⟪ept φ o ρ a - o, ept φ' o ρ' c - o⟫ = 0 := fun a c =>
    Submodule.isOrtho_iff_inner_eq.1 hPP _ (ept_onCirc hφ o hρ a).1 _ (ept_onCirc hφ' o hρ' c).1
  have h1 : ∀ a, dist (ept φ o ρ a) (ept φ' o ρ' c) ^ 2 = ρ ^ 2 + ρ' ^ 2 := fun a => by
    rw [dist_sq_ortho (ho a c), (ept_onCirc hφ o hρ a).2, (ept_onCirc hφ' o hρ' c).2]
  have hD : 0 < ρ ^ 2 + ρ' ^ 2 := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  rw [hQ, h1 b, dist_comm (ept φ' o ρ' c), h1 a, dist_ept φ o hρ]
  have e : (a - b).cos = 1 - κ * (ρ ^ 2 + ρ' ^ 2) / (2 * ρ ^ 2) ↔
      2 * ρ ^ 2 * (1 - (a - b).cos) = κ * (ρ ^ 2 + ρ' ^ 2) := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by positivity), eq_comm, mul_comm (1 - _)]
  rw [e]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact h
    · rw [← h, ← h']
    · rw [h, ← h, ← h', h]
  · intro h
    refine ⟨fun he => ?_, Or.inl ⟨rfl, h⟩⟩
    have hab := ept_injective φ o hρ he
    rw [hab, sub_self, Real.Angle.cos_zero, sub_self, mul_zero] at h
    exact (mul_pos hκ hD).ne h

end ErdosPurdyTriangleShapes
