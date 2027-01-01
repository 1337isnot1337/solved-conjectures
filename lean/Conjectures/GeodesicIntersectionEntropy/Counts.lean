import Conjectures.GeodesicIntersectionEntropy.Cusps
import Conjectures.GeodesicIntersectionEntropy.UpperOne
import Conjectures.GeodesicIntersectionEntropy.Rates

/-!
# Comparing the three counting functions

A closed geodesic is never freely homotopic to its reverse. Hence `P ≤ G ≤ N`, all three counts
are finite and monotone in the length bound, and their rates are at most one.
-/

open Set Filter Topology
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

variable {Γ : Subgroup SL(2, ℝ)}

/-- An element reversing a diagonal hyperbolic element has a fixed point in the plane. -/
theorem exists_fixed_of_reverse_diag (a : ℝ) (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) (h : SL(2, ℝ))
    (e : h * diag a ha * h⁻¹ = (diag a ha)⁻¹) : ∃ z : ℍ, h • z = z := by
  have e' : h * diag a ha = (diag a ha)⁻¹ * h := by rw [← e, inv_mul_cancel_right]
  obtain ⟨p, q, r, s, hp, hq, hr, hs⟩ : ∃ p q r s, h.val 0 0 = p ∧ h.val 0 1 = q ∧ h.val 1 0 = r ∧
      h.val 1 1 = s := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hm : h.val = !![p, q; r, s] := by rw [Matrix.eta_fin_two h.val, hp, hq, hr, hs]
  have hdet := h.det_coe
  rw [Matrix.det_fin_two, hp, hq, hr, hs] at hdet
  have hmat := congrArg Subtype.val e'
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, hm] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  have h11 := congrFun (congrFun hmat 1) 1
  simp [diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] at h00 h11
  have hne : a ≠ a⁻¹ := by
    intro h
    exact h1 (by rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ ha)
  have hp0 : p = 0 := by
    by_contra hp0
    exact hne (mul_left_cancel₀ hp0 (by rw [h00, mul_comm]))
  have hs0 : s = 0 := by
    by_contra hs0
    exact hne (mul_left_cancel₀ hs0 (by rw [h11, mul_comm]))
  subst hp0 hs0
  have hq0 : q ≠ 0 := by rintro rfl; simp at hdet
  have hr' : r = -q⁻¹ := by field_simp; linarith
  refine ⟨⟨⟨0, |q|⟩, abs_pos.2 hq0⟩, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hp, hq, hr, hs, hr']
  have hI : (⟨0, |q|⟩ : ℂ) = |q| * Complex.I := by apply Complex.ext <;> simp
  have habs : ((|q| : ℝ) : ℂ) ^ 2 = (q : ℂ) ^ 2 := by exact_mod_cast sq_abs q
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hqa : ((|q| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 hq0).ne'
  simp only [hI]
  push_cast
  field_simp
  have : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination Complex.I ^ 2 * habs + (q : ℂ) ^ 2 * this

/-- A closed geodesic is not freely homotopic to its reverse. -/
theorem mk_ne_mk_inv (hΓ : IsSurfaceGroup Γ) {g : Γ} (hg : IsHyp g) :
    ConjClasses.mk g ≠ ConjClasses.mk g⁻¹ := by
  intro e
  obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  obtain ⟨k, a, ha, h1, hk⟩ := exists_conj_diag hg
  have hc' : (c : SL(2, ℝ)) * g * (c : SL(2, ℝ))⁻¹ = (g : SL(2, ℝ))⁻¹ := by
    exact_mod_cast congrArg Subtype.val hc
  have hrev : (k⁻¹ * c * k) * diag a ha * (k⁻¹ * c * k)⁻¹ = (diag a ha)⁻¹ := by
    have hd : diag a ha = k⁻¹ * g * k := by rw [hk]; group
    calc _ = k⁻¹ * (c * g * (c : SL(2, ℝ))⁻¹) * k := by rw [hd]; group
      _ = _ := by rw [hc', hd]; group
  obtain ⟨z, hz⟩ := exists_fixed_of_reverse_diag a ha h1 _ hrev
  have hfix : c • (k • z) = k • z := by
    have := congrArg (fun w => k • w) hz
    simp only [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul] at this
    rwa [← smul_smul] at this
  have hc1 := hΓ.free c _ hfix
  subst hc1
  have hd : diag a ha = (diag a ha)⁻¹ := by simpa using hrev
  have h5 := congrFun (congrFun (congrArg Subtype.val hd) 0) 0
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h5
  have h6 : a = a⁻¹ := by simpa [diag] using h5
  refine h1 ?_
  rw [sq]; nth_rewrite 2 [h6]; exact mul_inv_cancel₀ ha

/-! ## The three counts -/

theorem SameType.of_mk {g g' h : Γ} (e : ConjClasses.mk g = ConjClasses.mk g')
    (hs : SameType Γ g h) : SameType Γ g' h := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  obtain ⟨f, φ, hf, hm⟩ := hs
  refine ⟨f, φ, hf, ?_⟩
  have : ConjClasses.mk (φ (c * g * c⁻¹)) = ConjClasses.mk (φ g) := by
    rw [map_mul, map_mul, map_inv]
    exact (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨φ c, rfl⟩)).symm
  rwa [this]

theorem SameType.inv {g h : Γ} (hs : SameType Γ g h) : SameType Γ g⁻¹ h := by
  obtain ⟨f, φ, hf, hm⟩ := hs
  refine ⟨f, φ, hf, ?_⟩
  rw [map_inv]
  rcases hm with hm | hm
  · exact Or.inr (mk_inv_eq hm)
  · exact Or.inl (by have := mk_inv_eq (Set.mem_singleton_iff.1 hm); rwa [inv_inv] at this)

/-- The singleton multicurve of a counted geodesic. -/
theorem singleton_mem (hΓ : IsSurfaceGroup Γ) {L K : ℝ} {g : Γ} (hg : Admissible Γ L K g) :
    ({ConjClasses.mk g} : Finset (ConjClasses Γ)) ∈ multicurves Γ L K := by
  refine ⟨⟨fun h hh => hg.1.of_mk (Finset.mem_singleton.1 hh).symm, fun h hh hh' => ?_⟩, ?_, ?_⟩
  · have h1 := Finset.mem_singleton.1 hh
    have h2 := Finset.mem_singleton.1 hh'
    exact mk_ne_mk_inv hΓ (hg.1.of_mk h1.symm).hyp (h1.trans h2.symm)
  · simpa using hg.2.1
  · simpa using hg.2.2

theorem unoriented_image_eq (L K : ℝ) :
    unoriented Γ '' {g | Admissible Γ L K g} =
      (fun M : Finset (ConjClasses Γ) => {c | ∃ h : Γ, ConjClasses.mk h ∈ M ∧
        (c = ConjClasses.mk h ∨ c = ConjClasses.mk h⁻¹)}) ''
      ((fun g => {ConjClasses.mk g}) '' {g | Admissible Γ L K g}) := by
  rw [image_image]
  refine image_congr fun g _ => ?_
  ext c
  constructor
  · intro hc
    exact ⟨g, Finset.mem_singleton_self _, hc⟩
  · rintro ⟨h, hh, hc⟩
    have h1 := Finset.mem_singleton.1 hh
    rcases hc with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr (mk_inv_eq h1)

theorem singletons_finite (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L K : ℝ) :
    ((fun g => ({ConjClasses.mk g} : Finset (ConjClasses Γ))) ''
      {g | Admissible Γ L K g}).Finite :=
  (multicurves_finite hΓ hC L K).subset (by rintro _ ⟨g, hg, rfl⟩; exact singleton_mem hΓ hg)

theorem unoriented_finite (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L K : ℝ) :
    (unoriented Γ '' {g | Admissible Γ L K g}).Finite := by
  rw [unoriented_image_eq]
  exact (singletons_finite hΓ hC L K).image _

/-- `G ≤ N`: give each geodesic an orientation. -/
theorem countG_le_countN (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L K : ℝ) :
    countG Γ L K ≤ countN Γ L K := by
  rw [countG, unoriented_image_eq]
  refine (ncard_image_le (singletons_finite hΓ hC L K)).trans ?_
  refine ncard_le_ncard ?_ (multicurves_finite hΓ hC L K)
  rintro _ ⟨g, hg, rfl⟩
  exact singleton_mem hΓ hg

theorem types_image_eq (L K : ℝ) :
    (fun g : Γ => {h : Γ | SameType Γ g h}) '' {g | Admissible Γ L K g} =
      (fun U : Set (ConjClasses Γ) => {h : Γ | ∃ k : Γ, ConjClasses.mk k ∈ U ∧ SameType Γ k h}) ''
        (unoriented Γ '' {g | Admissible Γ L K g}) := by
  rw [image_image]
  refine image_congr fun g _ => ?_
  ext h
  constructor
  · intro hh
    exact ⟨g, Or.inl rfl, hh⟩
  · rintro ⟨k, hk | hk, hh⟩
    · exact hh.of_mk hk
    · have := (hh.of_mk (Set.mem_singleton_iff.1 hk)).inv
      rwa [inv_inv] at this

/-- `P ≤ G`: choose one geodesic of each type. -/
theorem countP_le_countG (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L K : ℝ) :
    countP Γ L K ≤ countG Γ L K := by
  rw [countP, types_image_eq]
  exact ncard_image_le (unoriented_finite hΓ hC L K)

theorem admissible_mono {L L' K : ℝ} (h : L ≤ L') :
    {g | Admissible Γ L K g} ⊆ {g | Admissible Γ L' K g} :=
  fun _ hg => ⟨hg.1, hg.2.1.trans h, hg.2.2⟩

theorem countN_mono (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (K : ℝ) :
    Monotone fun L => countN Γ L K := fun _ L' h =>
  ncard_le_ncard (fun _ hM => ⟨hM.1, hM.2.1.trans h, hM.2.2⟩) (multicurves_finite hΓ hC L' K)

theorem countG_mono (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (K : ℝ) :
    Monotone fun L => countG Γ L K := fun _ L' h =>
  ncard_le_ncard (image_mono (admissible_mono h)) (unoriented_finite hΓ hC L' K)

theorem countP_mono (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (K : ℝ) :
    Monotone fun L => countP Γ L K := by
  intro L L' h
  refine ncard_le_ncard (image_mono (admissible_mono h)) ?_
  rw [types_image_eq]
  exact (unoriented_finite hΓ hC L' K).image _

theorem countN_logRate_le (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (ε : ℝ) {w : ℝ}
    (hw : 1 < w) : ∀ᶠ L in atTop, logRate (countN Γ) ε L ≤ w := by
  obtain ⟨v, hv, hvw⟩ := exists_between hw
  obtain ⟨D, hD, h⟩ := countN_le hΓ hC hv
  exact logRate_le_of_le hD hvw (by linarith) h

theorem countN_expBounded (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) :
    ExpBounded (countN Γ) := fun ε => ⟨2, eventually_map.2 (countN_logRate_le hΓ hC ε one_lt_two)⟩

/-- The unrestricted part of the upper bound: `h_N⁺(ε) ≤ 1` for every budget `ε`. -/
theorem rateSup_countN_le_one (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (ε : ℝ) :
    rateSup (countN Γ) ε ≤ 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun w hw => ?_
  exact limsup_le_of_le (bddBelow_logRate _ ε).isCoboundedUnder_le (countN_logRate_le hΓ hC ε hw)

end GeodesicIntersectionEntropy
