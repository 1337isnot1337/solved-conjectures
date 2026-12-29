import Conjectures.FreeProPCommensuratorRank.Topology

/-!
# Conjugation by an isomorphism between open subgroups of two groups

An isomorphism of topological groups `φ : E₁ → F₁` between open subgroups `E₁` of `E` and `F₁` of
`F` induces the isomorphism `transport hE hF φ : Comm E ≃* Comm F`, `g ↦ φ ∘ g ∘ φ⁻¹`.
-/

open Topology

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso

variable {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
variable {E₁ : Subgroup E} {F₁ : Subgroup F}

/-- `φ`, as an open embedding of a smaller open subgroup `U` of `E₁` in `F`. -/
def transMap (φ : E₁ ≃ₜ* F₁) {U : Subgroup E} (h : U ≤ E₁) : U →ₜ* F :=
  ((incl F₁).comp (φ : E₁ →ₜ* F₁)).comp ⟨Subgroup.inclusion h, continuous_inclusion h⟩

theorem isOpenEmbedding_transMap (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F))
    (φ : E₁ ≃ₜ* F₁) {U : Subgroup E} (hU : IsOpen (U : Set E)) (h : U ≤ E₁) : IsOpenEmbedding (transMap φ h) := by
  refine ((isOpenEmbedding_incl hF).comp φ.toHomeomorph.isOpenEmbedding).comp ?_
  exact IsOpenEmbedding.of_comp _ (isOpenEmbedding_incl hE) (isOpenEmbedding_incl hU)

/-- `g`, restricted to the elements of `E₁` that `g` maps to `E₁`. -/
noncomputable def cut (hE : IsOpen (E₁ : Set E)) (g : LocalIso E) : LocalIso E :=
  comp (ofAut hE 1) (comp g (ofAut hE 1))

theorem cut_rel {hE : IsOpen (E₁ : Set E)} {g : LocalIso E} {u v : E} :
    (cut hE g).Rel u v ↔ u ∈ E₁ ∧ v ∈ E₁ ∧ g.Rel u v := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := comp_rel.1 h
    obtain ⟨w', h3, h4⟩ := comp_rel.1 h1
    obtain ⟨h5, rfl⟩ := (ofAut_one_rel _).1 h2
    obtain ⟨h6, rfl⟩ := (ofAut_one_rel _).1 h3
    exact ⟨h6, h5, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact comp_rel.2 ⟨v, comp_rel.2 ⟨u, (ofAut_one_rel _).2 ⟨h1, rfl⟩, h3⟩,
      (ofAut_one_rel _).2 ⟨h2, rfl⟩⟩

theorem cut_src_le (hE : IsOpen (E₁ : Set E)) (g : LocalIso E) : (cut hE g).src ≤ E₁ :=
  fun u hu => by
  obtain ⟨v, hv⟩ := exists_rel _ hu
  exact (cut_rel.1 hv).1

theorem cut_tgt_le (hE : IsOpen (E₁ : Set E)) (g : LocalIso E) : (cut hE g).tgt ≤ E₁ :=
  fun u hu => by
  obtain ⟨v, hv⟩ := exists_rel (cut hE g).inv hu
  exact (cut_rel.1 (inv_rel.1 hv)).2.1

/-- The composite `φ ∘ g ∘ φ⁻¹`, on the largest possible open subgroup of `F`. -/
noncomputable def transIso (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F)) (φ : E₁ ≃ₜ* F₁)
    (g : LocalIso E) : LocalIso F :=
  span (V := (cut hE g).src) (i := transMap φ (cut_src_le hE g))
    (f := (transMap φ (cut_tgt_le hE g)).comp ((cut hE g).iso : (cut hE g).src →ₜ* (cut hE g).tgt))
    (isOpenEmbedding_transMap hE hF φ (cut hE g).isOpen_src _)
    ((isOpenEmbedding_transMap hE hF φ (cut hE g).isOpen_tgt _).comp
      (cut hE g).iso.toHomeomorph.isOpenEmbedding)

variable {hE : IsOpen (E₁ : Set E)} {hF : IsOpen (F₁ : Set F)} {φ : E₁ ≃ₜ* F₁}

/-- `φ ∘ g ∘ φ⁻¹` sends `φ(u)` to `φ(v)` if `g` sends `u` to `v`, for `u` and `v` in `E₁`. -/
theorem transIso_rel {g : LocalIso E} {a b : F} : (transIso hE hF φ g).Rel a b ↔
    ∃ u v : E₁, g.Rel u v ∧ (φ u : F) = a ∧ (φ v : F) = b := by
  refine (span_rel _ _).trans ?_
  constructor
  · rintro ⟨w, rfl, rfl⟩
    have h : (cut hE g).Rel w ((cut hE g).iso w) := ⟨w.2, rfl⟩
    have h1 := cut_rel.1 h
    exact ⟨⟨w, h1.1⟩, ⟨_, h1.2.1⟩, h1.2.2, rfl, rfl⟩
  · rintro ⟨u, v, h, rfl, rfl⟩
    obtain ⟨hu, h1⟩ := cut_rel.2 ⟨u.2, v.2, h⟩
    exact ⟨⟨u, hu⟩, rfl, congrArg (fun w : E₁ => (φ w : F)) (Subtype.ext h1)⟩

theorem transIso_congr {g g' : LocalIso E} (h : LocalIso.Equiv g g') :
    LocalIso.Equiv (transIso hE hF φ g) (transIso hE hF φ g') := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨(transIso hE hF φ (comp g (ofAut hW 1))).src, (transIso _ _ _ _).isOpen_src, ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := exists_rel _ ha
  obtain ⟨u, v, h1, rfl, rfl⟩ := transIso_rel.1 hb
  obtain ⟨w, h2, h3⟩ := comp_rel.1 h1
  obtain ⟨h4, rfl⟩ := (ofAut_one_rel _).1 h2
  obtain ⟨v', h5, h6⟩ := h _ h4
  obtain rfl := h3.unique h5
  exact ⟨_, transIso_rel.2 ⟨u, v, h5, rfl, rfl⟩, transIso_rel.2 ⟨u, v, h6, rfl, rfl⟩⟩

/-- The isomorphism `Comm E ≃* Comm F`, `g ↦ φ ∘ g ∘ φ⁻¹`. -/
noncomputable def transport (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F)) (φ : E₁ ≃ₜ* F₁) :
    Comm E ≃* Comm F where
  toFun := Quotient.map (transIso hE hF φ) fun _ _ h => transIso_congr h
  invFun := Quotient.map (transIso hF hE φ.symm) fun _ _ h => transIso_congr h
  left_inv := by
    rintro ⟨g⟩
    refine Quotient.sound (equiv_of_rel fun a b h => ?_)
    obtain ⟨u, v, h1, rfl, rfl⟩ := transIso_rel.1 h
    obtain ⟨u', v', h2, h3, h4⟩ := transIso_rel.1 h1
    rw [← Subtype.ext h3, ← Subtype.ext h4, φ.symm_apply_apply, φ.symm_apply_apply]
    exact h2
  right_inv := by
    rintro ⟨g⟩
    refine Quotient.sound (equiv_of_rel fun a b h => ?_)
    obtain ⟨u, v, h1, rfl, rfl⟩ := transIso_rel.1 h
    obtain ⟨u', v', h2, h3, h4⟩ := transIso_rel.1 h1
    rw [← Subtype.ext h3, ← Subtype.ext h4, φ.apply_symm_apply, φ.apply_symm_apply]
    exact h2
  map_mul' := by
    rintro ⟨g⟩ ⟨g'⟩
    refine (Quotient.sound (equiv_of_rel fun a b h => ?_)).symm
    obtain ⟨c, h1, h2⟩ := comp_rel.1 h
    obtain ⟨u, v, h3, rfl, rfl⟩ := transIso_rel.1 h1
    obtain ⟨u', v', h4, h5, rfl⟩ := transIso_rel.1 h2
    obtain rfl := φ.injective (Subtype.ext h5)
    exact transIso_rel.2 ⟨u, v', comp_rel.2 ⟨_, h3, h4⟩, rfl, rfl⟩

/-- The value of `transport` on the class of `g` is the class of `φ ∘ g ∘ φ⁻¹`. -/
theorem transport_commOf (g : LocalIso E) :
    transport hE hF φ (commOf g) = commOf (transIso hE hF φ g) := rfl

theorem transport_symm : (transport hE hF φ).symm = transport hF hE φ.symm := rfl

/-- `transport` extends `φ`. -/
theorem transport_emb [IsTopologicalGroup E] [IsTopologicalGroup F] (u : E₁) :
    transport hE hF φ (emb (u : E)) = emb (φ u : F) := by
  refine commOf_eq fun a b h => conjIso_rel.2 ?_
  obtain ⟨v, w, h1, rfl, rfl⟩ := transIso_rel.1 h
  have h2 : w = u * v * u⁻¹ := Subtype.ext (conjIso_rel.1 h1).symm
  rw [h2, map_mul, map_mul, map_inv]
  rfl

theorem continuous_transport [Profin E] [Profin F] : Continuous (transport hE hF φ) := by
  refine continuous_of_continuousAt_one (transport hE hF φ).toMonoidHom ?_
  change Filter.Tendsto _ _ (𝓝 (transport hE hF φ 1))
  rw [map_one]
  refine hasBasis_nhds_one.tendsto_iff hasBasis_nhds_one |>.2 fun U hU => ?_
  refine ⟨(U.comap (transMap φ le_rfl).toMonoidHom).map E₁.subtype, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hE.isOpenMap_subtype_val _ (hU.preimage (transMap φ le_rfl).continuous_toFun)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨φ u, hu, (transport_emb u).symm⟩

/-- For `E = F` the isomorphism `transport` is the conjugation by the class of `φ`. -/
theorem transport_eq_conj {E₁ E₂ : Subgroup E} (h₁ : IsOpen (E₁ : Set E)) (h₂ : IsOpen (E₂ : Set E))
    (φ : E₁ ≃ₜ* E₂) :
    transport h₁ h₂ φ = MulAut.conj (commOf ⟨E₁, E₂, h₁, h₂, φ⟩) := by
  refine MulEquiv.ext fun g => ?_
  obtain ⟨g, rfl⟩ := commOf_surjective g
  change _ = commOf ⟨E₁, E₂, h₁, h₂, φ⟩ * commOf g * (commOf ⟨E₁, E₂, h₁, h₂, φ⟩)⁻¹
  refine commOf_eq (ψ := comp (comp ⟨E₁, E₂, h₁, h₂, φ⟩ g) (LocalIso.inv ⟨E₁, E₂, h₁, h₂, φ⟩))
    fun a b h => ?_
  obtain ⟨u, v, h1, rfl, rfl⟩ := transIso_rel.1 h
  exact comp_rel.2 ⟨u, inv_rel.2 ⟨u.2, rfl⟩, comp_rel.2 ⟨v, h1, v.2, rfl⟩⟩

end FreeProPCommensuratorRank
