import Conjectures.Erdos104UnitCircles.Tangency

/-!
# Lifting sites to a family of centers
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 k : Type*} [Field 𝕜] [Field k] [Algebra 𝕜 k]

/-- The moving center on the normal line, first coordinate. -/
noncomputable def cenZ (a α : k) : PowerSeries k := PowerSeries.C a + PowerSeries.C α * (1 + PowerSeries.X)

/-- The moving center on the normal line, second coordinate. -/
noncomputable def cenW (b β : k) : PowerSeries k :=
  PowerSeries.C b + PowerSeries.C β * (1 + PowerSeries.X)⁻¹

lemma one_add_X_mul_inv : (1 + PowerSeries.X : PowerSeries k) * (1 + PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma const_cenZ (a α : k) : PowerSeries.constantCoeff (cenZ a α) = a + α := by simp [cenZ]

lemma const_cenW (b β : k) : PowerSeries.constantCoeff (cenW b β) = b + β := by simp [cenW]

/-- A family of sites on the curve over the moving center, away from the two tangential sites. -/
structure GoodSite (f : 𝕜[X][X]) (a b α β : k) (A B : PowerSeries k) : Prop where
  dist : (cenZ a α - A) * (cenW b β - B) = 1
  mem : ev (algebraMap 𝕜 (PowerSeries k)) A B f = 0
  away : (a + α - PowerSeries.constantCoeff A) ^ 2 ≠ α ^ 2

variable [IsAlgClosed 𝕜] [CharZero 𝕜] {δ : Derivation 𝕜 k k} {a b α β : k}

/-- The constant coefficient map as an algebra homomorphism. -/
noncomputable def constHom (𝕜 k : Type*) [Field 𝕜] [Field k] [Algebra 𝕜 k] : PowerSeries k →ₐ[𝕜] k :=
  ⟨PowerSeries.constantCoeff, fun r => by
    change PowerSeries.constantCoeff (algebraMap 𝕜 (PowerSeries k) r) = _
    rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]⟩

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma sheet_const (f : 𝕜[X][X]) (a b α β : k) :
    (sheetPoly f (cenZ a α) (cenW b β)).map (PowerSeries.constantCoeff (R := k))
      = sheetPoly f (a + α) (b + β) := by
  have := sheetPoly_map (constHom 𝕜 k) f (cenZ a α) (cenW b β)
  change (sheetPoly f (cenZ a α) (cenW b β)).map (PowerSeries.constantCoeff (R := k))
    = sheetPoly f (PowerSeries.constantCoeff (cenZ a α)) (PowerSeries.constantCoeff (cenW b β)) at this
  rw [this, const_cenZ, const_cenW]

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma IsCurve.sheet_lead {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z α b β : k}
    (hw : b + β ∉ acl 𝕜 (∅ : Set k)) : IsUnit (sheetPoly f (cenZ z α) (cenW b β)).leadingCoeff := by
  obtain ⟨hdeg, hP0⟩ := hf.sheetPoly_natDegree (z := z + α) hw
  obtain ⟨h1, -⟩ := sheetPoly_degree f (cenZ z α) (cenW b β)
  have h3 : (Bivariate.swap f).natDegree + f.natDegree = 2 * e := by rw [hf.degA, hf.degB]; omega
  rw [h3] at h1
  have h4 : PowerSeries.constantCoeff ((sheetPoly f (cenZ z α) (cenW b β)).coeff (2 * e)) ≠ 0 := by
    have : PowerSeries.constantCoeff ((sheetPoly f (cenZ z α) (cenW b β)).coeff (2 * e))
        = (sheetPoly f (z + α) (b + β)).coeff (2 * e) := by rw [← sheet_const, coeff_map]
    rw [this, ← hdeg]
    exact leadingCoeff_ne_zero.mpr hP0
  have h5 := natDegree_eq_of_le_of_coeff_ne_zero h1 (fun h0 => h4 (by rw [h0, map_zero]))
  rw [leadingCoeff, h5, PowerSeries.isUnit_iff_constantCoeff]
  exact isUnit_iff_ne_zero.mpr h4

omit [Algebra 𝕜 k] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field 𝕜] in
/-- Counting roots when all but one of them are simple. -/
lemma card_simple_roots [IsAlgClosed k] [DecidableEq k] {P : k[X]} (hP : P ≠ 0) (a : k)
    (h : ∀ x, P.eval x = 0 → x ≠ a → P.rootMultiplicity x ≤ 1) :
    P.natDegree = (P.roots.toFinset.filter (· ≠ a)).card + P.rootMultiplicity a := by
  have h1 : P.roots.card = P.natDegree := (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have h2 : ∑ x ∈ P.roots.toFinset.filter (· ≠ a), P.roots.count x
      = (P.roots.toFinset.filter (· ≠ a)).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx
    rw [count_roots]
    exact le_antisymm (h x hx.1 hx.2) ((rootMultiplicity_pos hP).mpr hx.1)
  have h3 : ∑ x ∈ P.roots.toFinset.filter (fun x => ¬ x ≠ a), P.roots.count x
      = P.rootMultiplicity a := by
    rw [← count_roots]
    refine Finset.sum_eq_single a (fun x hx hxa => ?_) (fun hn => ?_)
    · rw [Finset.mem_filter] at hx; exact absurd hxa hx.2
    · refine Multiset.count_eq_zero.mpr fun h4 => hn ?_
      rw [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨h4, fun h => h rfl⟩
  rw [← h1, ← Multiset.toFinset_sum_count_eq, ← Finset.sum_filter_add_sum_filter_not _ (· ≠ a),
    h2, h3]

/-- All sites over the tangential center other than the point of tangency lift to families. -/
lemma IsCurve.exists_lifts [IsAlgClosed k] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β)
    (hout : ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) f ≠ 0) :
    ∃ G : Finset (PowerSeries k), (∀ A ∈ G, ∃ B, GoodSite f a b α β A B) ∧ 2 * e ≤ G.card + 2 ∧
      (ev (algebraMap 𝕜 k) a b f ≠ 0 → 2 * e ≤ G.card) := by
  classical
  have hα := T.ne_zero
  have hz : a + α ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.center ((hδ _).mpr h0)
  have hw : b + β ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.der_snd_ne ((hδ _).mpr h0)
  obtain ⟨hdeg, hP0⟩ := hf.sheetPoly_natDegree (z := a + α) hw
  have hβ : β = α⁻¹ := (inv_eq_of_mul_eq_one_right T.unit).symm
  have away : ∀ x, (sheetPoly f (a + α) (b + β)).eval x = 0 → x ≠ a → (a + α - x) ^ 2 ≠ α ^ 2 := by
    intro x hx hxa h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · exact hxa (by linear_combination -h3)
    · obtain ⟨-, -, h6⟩ := hf.site_of_root hz hx
      apply hout
      rw [h3] at h6
      have h7 : x = a + 2 * α := by linear_combination -h3
      have h8 : b + β - (-α)⁻¹ = b + 2 * β := by rw [inv_neg, ← hβ]; ring
      rw [h7, h8] at h6; exact h6
  set S := (sheetPoly f (a + α) (b + β)).roots.toFinset.filter (· ≠ a) with hS
  have mS : ∀ x ∈ S, (sheetPoly f (a + α) (b + β)).eval x = 0 ∧ x ≠ a := by
    intro x hx
    rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP0] at hx
    exact hx
  have hcard : 2 * e = S.card + (sheetPoly f (a + α) (b + β)).rootMultiplicity a := by
    rw [← hdeg]
    refine card_simple_roots hP0 a fun x h2 h3 => ?_
    by_contra hlt
    exact hf.simple_root hδ T h2 (away x h2 h3)
      ((one_lt_rootMultiplicity_iff_isRoot hP0).mp (by omega)).2
  have hmap := sheet_const f a b α β
  have hlead := hf.sheet_lead (z := a) (α := α) hw
  have hex : ∀ x ∈ S, ∃ A : PowerSeries k, (sheetPoly f (cenZ a α) (cenW b β)).eval A = 0 ∧
      PowerSeries.constantCoeff A = x := by
    intro x hx
    obtain ⟨h2, h3⟩ := mS x hx
    exact exists_root_lift _ hlead x (by rw [hmap]; exact h2)
      (by rw [hmap]; exact hf.simple_root hδ T h2 (away x h2 h3))
  choose! g hg1 hg2 using hex
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    rw [← hg2 x hx, ← hg2 y hy, hxy]
  have hGc : (S.image g).card = S.card := Finset.card_image_of_injOn hinj
  refine ⟨S.image g, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨h2, h3⟩ := mS x hx
    have hu : PowerSeries.constantCoeff (cenZ a α - g x) ≠ 0 := by
      rw [map_sub, const_cenZ, hg2 x hx]
      exact (hf.site_of_root hz h2).1
    have h4 : (cenZ a α - g x) * (cenW b β - (cenW b β - (cenZ a α - g x)⁻¹)) = 1 := by
      rw [sub_sub_cancel, PowerSeries.mul_inv_cancel _ hu]
    refine ⟨_, h4, ?_, by rw [hg2 x hx]; exact away x h2 h3⟩
    have h5 := hg1 x hx
    rw [eval_sheetPoly f h4] at h5
    exact (mul_eq_zero.mp h5).resolve_left
      (pow_ne_zero _ (left_ne_zero_of_mul (by rw [h4]; exact one_ne_zero)))
  · rw [hGc]; have := hf.tangent_root hδ T; omega
  · intro h
    have : (sheetPoly f (a + α) (b + β)).rootMultiplicity a = 0 := by
      apply rootMultiplicity_eq_zero
      intro h0
      have hs : (a + α - a) * (b + β - b) = 1 := by rw [add_sub_cancel_left, add_sub_cancel_left, T.unit]
      rw [IsRoot, eval_sheetPoly f hs, add_sub_cancel_left] at h0
      exact (mul_ne_zero (pow_ne_zero _ hα) h) h0
    rw [hGc]; omega

section embed

variable {N : Type*} [Field N] [Algebra 𝕜 N]

/-- In a field containing the power series, all sites over the moving center are families, except
for the point of tangency and at most one more. -/
lemma IsCurve.sites_good [IsAlgClosed k] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β)
    (hout : ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) f ≠ 0)
    (j : PowerSeries k →ₐ[𝕜] N) (hj : Function.Injective j) :
    (ev (algebraMap 𝕜 k) a b f ≠ 0 → ∀ x, (sheetPoly f (j (cenZ a α)) (j (cenW b β))).eval x = 0 →
      ∃ A B, GoodSite f a b α β A B ∧ j A = x) ∧
    (ev (algebraMap 𝕜 k) a b f = 0 → ∃ b', ∀ x,
      (sheetPoly f (j (cenZ a α)) (j (cenW b β))).eval x = 0 → x ≠ j (PowerSeries.C a) → x ≠ b' →
      ∃ A B, GoodSite f a b α β A B ∧ j A = x) ∧
    ∃ G : Finset N, (∀ x ∈ G, ∃ A B, GoodSite f a b α β A B ∧ j A = x) ∧ 2 * e ≤ G.card + 2 := by
  classical
  obtain ⟨G, hG, hc, hc'⟩ := hf.exists_lifts hδ T hout
  have hGc : (G.image j).card = G.card := Finset.card_image_of_injective _ hj
  have hGi : ∀ x ∈ G.image j, ∃ A B, GoodSite f a b α β A B ∧ j A = x := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B, hB⟩ := hG A hA
    exact ⟨A, B, hB, rfl⟩
  have hw : b + β ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.der_snd_ne ((hδ _).mpr h0)
  have hPdeg := sheetPoly_degree f (cenZ a α) (cenW b β)
  have hP : sheetPoly f (j (cenZ a α)) (j (cenW b β)) ≠ 0 ∧
      (sheetPoly f (j (cenZ a α)) (j (cenW b β))).natDegree ≤ 2 * e := by
    constructor
    · rw [← sheetPoly_map]
      refine (Polynomial.map_ne_zero_iff hj).mpr fun h0 => ?_
      have := sheet_const f a b α β
      rw [h0, Polynomial.map_zero] at this
      exact (hf.sheetPoly_natDegree hw).2 this.symm
    · have := (sheetPoly_degree f (j (cenZ a α)) (j (cenW b β))).1
      rw [hf.degA, hf.degB] at this; omega
  set R := (sheetPoly f (j (cenZ a α)) (j (cenW b β))).roots.toFinset with hR
  have mR : ∀ x, x ∈ R ↔ (sheetPoly f (j (cenZ a α)) (j (cenW b β))).eval x = 0 := by
    intro x; rw [hR, Multiset.mem_toFinset, mem_roots hP.1]; rfl
  have hRc : R.card ≤ 2 * e :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hP.2)
  have hsub : G.image j ⊆ R := by
    intro x hx
    obtain ⟨A, B, h1, rfl⟩ := hGi x hx
    rw [mR, ← sheetPoly_map, eval_map]
    have h2 : (sheetPoly f (cenZ a α) (cenW b β)).eval A = 0 := by
      rw [eval_sheetPoly f h1.dist, h1.mem, mul_zero]
    have h3 := congrArg j h2
    rw [map_zero] at h3
    rw [← h3]
    exact (Polynomial.hom_eval₂ _ (RingHom.id _) (j : PowerSeries k →+* N) A).symm
  refine ⟨?_, ?_, G.image j, hGi, by rw [hGc]; exact hc⟩
  · intro h x hx
    have : G.image j = R := Finset.eq_of_subset_of_card_le hsub (by rw [hGc]; exact hRc.trans (hc' h))
    exact hGi x (by rw [this]; exact (mR x).mpr hx)
  · intro h
    have h0 : j (PowerSeries.C a) ∈ R \ G.image j := by
      rw [Finset.mem_sdiff, mR]
      constructor
      · have h1 : (cenZ a α - PowerSeries.C a) * (cenW b β - PowerSeries.C b) = 1 := by
          have h3 : (PowerSeries.C α : PowerSeries k) * PowerSeries.C β = 1 := by
            rw [← map_mul, T.unit, map_one]
          rw [cenZ, cenW]
          linear_combination (1 + PowerSeries.X) * (1 + PowerSeries.X : PowerSeries k)⁻¹ * h3
            + one_add_X_mul_inv (k := k)
        have h2 : (j (cenZ a α) - j (PowerSeries.C a)) * (j (cenW b β) - j (PowerSeries.C b)) = 1 := by
          rw [← map_sub, ← map_sub, ← map_mul, h1, map_one]
        rw [eval_sheetPoly f h2]
        let c : k →ₐ[𝕜] PowerSeries k := ⟨PowerSeries.C, fun r => (PowerSeries.algebraMap_apply).symm⟩
        have h4 := congrArg (j.comp c) h
        rw [map_zero] at h4
        have h5 := map_ev (algebraMap 𝕜 k) ((j.comp c : k →ₐ[𝕜] N) : k →+* N) a b f
        rw [AlgHom.comp_algebraMap] at h5
        have h6 : ev (algebraMap 𝕜 N) (j (PowerSeries.C a)) (j (PowerSeries.C b)) f = 0 :=
          h5.symm.trans h4
        rw [h6, mul_zero]
      · intro h1
        obtain ⟨A, hA, hAa⟩ := Finset.mem_image.mp h1
        obtain ⟨B, hB⟩ := hG A hA
        apply hB.away
        rw [hj hAa, PowerSeries.constantCoeff_C, add_sub_cancel_left]
    have h1 : ((R \ G.image j).erase (j (PowerSeries.C a))).card ≤ 1 := by
      rw [Finset.card_erase_of_mem h0, Finset.card_sdiff_of_subset hsub, hGc]; omega
    obtain ⟨b', hb'⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
    refine ⟨b', fun x hx hxa hxb => hGi x ?_⟩
    by_contra hxG
    exact hxb (Finset.mem_singleton.mp (hb' (Finset.mem_erase.mpr ⟨hxa,
      Finset.mem_sdiff.mpr ⟨(mR x).mpr hx, hxG⟩⟩)))

end embed

end Erdos104UnitCircles
