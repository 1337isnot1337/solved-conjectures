import Conjectures.InnerAutomorphismsNotClosed.ConvBasis
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Parts of convergent bases

* `exists_convBasis_extending`: the second statement of (F3).
* `IsConvBasis.exists_equiv`: a bijection between convergent bases extends to an isomorphism.
* `exists_dual_pair`: when two elements are linearly independent modulo the Frattini subgroup of the
  closed subgroup that they generate.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

/-- Finitely many linear functionals with dual vectors are part of a system of coordinates. -/
theorem exists_coordinates {k V σ : Type} [Field k] [AddCommGroup V] [Module k V] [Finite σ]
    [DecidableEq σ] (φ : σ → V →ₗ[k] k) (v : σ → V) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    [Countable V] :
    ∃ (κ : Type) (_ : Countable κ) (e : V ≃ₗ[k] (σ ⊕ κ →₀ k)), ∀ i w, e w (Sum.inl i) = φ i w := by
  classical
  have := Fintype.ofFinite σ
  let W : Submodule k V := ⨅ i, LinearMap.ker (φ i)
  have hW : ∀ w, w ∈ W ↔ ∀ i, φ i w = 0 := fun w => by simp [W]
  have hsum : ∀ (a : σ → k) i, φ i (∑ j, a j • v j) = a i := fun a i => by
    simp [map_sum, h]
  let pr : V →ₗ[k] W := (LinearMap.id - ∑ j, (φ j).smulRight (v j)).codRestrict W fun w => by
    rw [hW]
    intro i
    have h1 : (∑ j, (φ j).smulRight (v j)) w = ∑ j, φ j w • v j := by simp
    rw [LinearMap.sub_apply, h1, map_sub, hsum]; simp
  have hpr : ∀ w, (pr w : V) = w - ∑ j, φ j w • v j := fun w => by simp [pr]
  let B := Module.Basis.ofVectorSpace k W
  let f : V →ₗ[k] (σ →₀ k) :=
    (Finsupp.linearEquivFunOnFinite k k σ).symm.toLinearMap ∘ₗ LinearMap.pi φ
  have hf : ∀ w i, f w i = φ i w := fun _ _ => rfl
  let E : V →ₗ[k] (σ ⊕ Module.Basis.ofVectorSpaceIndex k W →₀ k) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.toLinearMap ∘ₗ
      (f.prod (B.repr.toLinearMap ∘ₗ pr))
  have hE1 : ∀ w i, E w (Sum.inl i) = φ i w := fun _ _ => rfl
  have hE2 : ∀ w i, E w (Sum.inr i) = B.repr (pr w) i := fun _ _ => rfl
  refine ⟨_, Subtype.countable, LinearEquiv.ofBijective E ⟨?_, fun y => ?_⟩, fun i w => hE1 w i⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : ∀ i, φ i w = 0 := fun i => by rw [← hE1, hw]; rfl
    have h2 : pr w = 0 := B.repr.injective (Finsupp.ext fun i => by rw [← hE2, hw, map_zero]; rfl)
    have h3 := hpr w
    rw [h2] at h3
    simpa [h1] using h3.symm
  · let w0 : W := B.repr.symm (Finsupp.sumFinsuppLEquivProdFinsupp k y).2
    have h0 : ∀ i, φ i (w0 : V) = 0 := (hW _).1 w0.2
    let w : V := ∑ j, y (Sum.inl j) • v j + w0
    have h1 : ∀ i, φ i w = y (Sum.inl i) := fun i => by rw [map_add, hsum, h0, add_zero]
    have h2 : pr w = w0 := Subtype.ext (by rw [hpr]; simp only [h1]; exact add_sub_cancel_left _ _)
    refine ⟨w, Finsupp.ext fun i => ?_⟩
    rcases i with i | i
    · rw [hE1, h1]
    · rw [hE2, h2, LinearEquiv.apply_symm_apply]; rfl

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

/-- The evaluation of homomorphisms at an element. -/
def evalAt (u : F) : CHom F (ZMod p) →ₗ[ZMod p] ZMod p where
  toFun χ := χ.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalAt_apply (u : F) (χ : CHom F (ZMod p)) : evalAt u χ = χ.1 u := rfl

/-- **(F3)**, second statement: a finite family that is linearly independent modulo the Frattini
subgroup is part of a convergent basis.  Linear independence is expressed by dual homomorphisms. -/
theorem exists_convBasis_extending (hF : ProP p F) (hL : LiftP p F) [FirstCountableTopology F]
    {σ : Type} [Finite σ] [DecidableEq σ] (c : σ → F) (χ : σ → CHom F (ZMod p))
    (h : ∀ i j, (χ i).1 (c j) = if i = j then 1 else 0) :
    ∃ (κ : Type) (_ : Countable κ) (b : σ ⊕ κ → F), IsConvBasis p b ∧ ∀ i, b (Sum.inl i) = c i := by
  have := hF.toProfin
  have := countable_cHom (p := p) (F := F)
  obtain ⟨κ, hκ, e, he⟩ := exists_coordinates (fun i => evalAt (p := p) (c i)) χ fun i j => by
    rw [evalAt_apply, h]; simp only [eq_comm]
  have : Countable σ := Finite.to_countable
  obtain ⟨b, hb, -, hb'⟩ := exists_convBasis_of_equiv hF hL e (Set.finite_range (Sum.inl : σ → σ ⊕ κ))
    (Sum.elim c fun _ => 1) (by rintro _ ⟨i, rfl⟩ χ'; exact (he i χ').symm)
  exact ⟨κ, hκ, b, hb, fun i => hb' _ ⟨i, rfl⟩⟩

/-! ### Convergent bases -/

section ConvBasis

variable {ι : Type} {x : ι → F}

theorem IsConvBasis.generates (hx : IsConvBasis p x) : Generates x := by
  refine generates_of_dual hx.proP fun χ hχ => ?_
  have h1 : CHom.toHom χ = CHom.toHom 0 := (hx.lift (Multiplicative (ZMod p)) proP_zmod (fun _ => 1)
    tendsto_const_nhds).unique (fun i => congrArg Multiplicative.ofAdd (hχ i)) fun _ => rfl
  exact CHom.ext fun u => congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 u)

theorem IsConvBasis.hom_ext (hx : IsConvBasis p x) {H : Type} [Group H] [TopologicalSpace H]
    [T2Space H] {φ ψ : F →ₜ* H} (h : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := hx.generates.hom_ext h

omit hp in
/-- A continuous homomorphism with prescribed values. -/
theorem IsConvBasis.exists_hom (hx : IsConvBasis p x) {H : Type} [Group H] [TopologicalSpace H]
    (hH : ProP p H) (f : ι → H) (hf : Tendsto f cofinite (𝓝 1)) :
    ∃ φ : F →ₜ* H, ∀ i, φ (x i) = f i := (hx.lift H hH f hf).exists

omit hp in
theorem IsConvBasis.reindex (hx : IsConvBasis p x) {κ : Type} (e : κ ≃ ι) :
    IsConvBasis p (x ∘ e) := by
  refine ⟨hx.proP, hx.tendsto.comp e.injective.tendsto_cofinite, fun H _ _ hH f hf => ?_⟩
  obtain ⟨φ, h1, h2⟩ := hx.lift H hH (f ∘ e.symm) (hf.comp e.symm.injective.tendsto_cofinite)
  refine ⟨φ, fun i => ?_, fun ψ hψ => h2 ψ fun i => ?_⟩
  · have := h1 (e i); simpa using this
  · have := hψ (e.symm i); simpa using this

/-- A bijection between two convergent bases extends to an automorphism. -/
theorem IsConvBasis.exists_equiv (hx : IsConvBasis p x) {y : ι → F} (hy : IsConvBasis p y) :
    ∃ e : F ≃ₜ* F, ∀ i, e (x i) = y i := by
  have := hx.proP.toProfin
  obtain ⟨φ, hφ⟩ := hx.exists_hom hx.proP y hy.tendsto
  obtain ⟨ψ, hψ⟩ := hy.exists_hom hx.proP x hx.tendsto
  have h1 : ψ.comp φ = ContinuousMonoidHom.id F := hx.hom_ext fun i => by
    change ψ (φ (x i)) = x i; rw [hφ, hψ]
  have h2 : φ.comp ψ = ContinuousMonoidHom.id F := hy.hom_ext fun i => by
    change φ (ψ (y i)) = y i; rw [hψ, hφ]
  exact ⟨{ φ.toMonoidHom with
    invFun := ψ
    left_inv := DFunLike.congr_fun h1
    right_inv := DFunLike.congr_fun h2
    continuous_toFun := φ.continuous_toFun
    continuous_invFun := ψ.continuous_toFun }, hφ⟩

end ConvBasis

omit hp in
theorem LiftP.congr {H : Type} [Group H] [TopologicalSpace H] (hF : LiftP p F) (e : F ≃ₜ* H) :
    LiftP p H := by
  intro P Q _ _ _ _ _ _ _ hP π hπ f
  obtain ⟨g, hg⟩ := hF P Q hP π hπ (f.comp (e : F →ₜ* H))
  refine ⟨g.comp (e.symm : H →ₜ* F), fun u => (hg _).trans ?_⟩
  change f (e (e.symm u)) = f u
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- Let `a` and `b` generate the pro-`p` group `F` and suppose that neither of them generates `F`.
Then they are linearly independent modulo the Frattini subgroup. -/
theorem exists_dual_pair (hF : ProP p F) {a b : F} {A B : Subgroup F} (hA : IsClosed (A : Set F))
    (hB : IsClosed (B : Set F)) (ha : a ∈ A) (hb : b ∈ B) (hbA : b ∉ A) (haB : a ∉ B)
    (hgen : Generates ![a, b]) :
    ∃ χ : Fin 2 → CHom F (ZMod p), ∀ i j, (χ i).1 (![a, b] j) = if i = j then 1 else 0 := by
  have h0 : ∀ χ : CHom F (ZMod p), χ.1 a = 0 → χ.1 b = 0 → χ = 0 := fun χ h1 h2 => by
    have h3 := hgen.hom_ext (φ := CHom.toHom χ) (ψ := CHom.toHom 0) fun i => by
      fin_cases i
      · exact congrArg Multiplicative.ofAdd h1
      · exact congrArg Multiplicative.ofAdd h2
    exact CHom.ext fun u => congrArg Multiplicative.toAdd (DFunLike.congr_fun h3 u)
  have h1 : ∃ χ : CHom F (ZMod p), χ.1 a = 0 ∧ χ.1 b ≠ 0 := by
    by_contra h
    push Not at h
    have := hF.eq_top_of_chom hA fun f hf => h0 f (hf a ha) (h f (hf a ha))
    exact hbA (this ▸ Subgroup.mem_top b)
  have h2 : ∃ χ : CHom F (ZMod p), χ.1 b = 0 ∧ χ.1 a ≠ 0 := by
    by_contra h
    push Not at h
    have := hF.eq_top_of_chom hB fun f hf => h0 f (h f (hf b hb)) (hf b hb)
    exact haB (this ▸ Subgroup.mem_top a)
  obtain ⟨χ, h3, h4⟩ := h1
  obtain ⟨ψ, h5, h6⟩ := h2
  refine ⟨![(ψ.1 a)⁻¹ • ψ, (χ.1 b)⁻¹ • χ], fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact inv_mul_cancel₀ h6
  · change (ψ.1 a)⁻¹ * ψ.1 b = 0; rw [h5, mul_zero]
  · change (χ.1 b)⁻¹ * χ.1 a = 0; rw [h3, mul_zero]
  · exact inv_mul_cancel₀ h4

end InnerAutomorphismsNotClosed
