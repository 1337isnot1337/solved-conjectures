import Conjectures.Erdos104UnitCircles.Place

/-!
# Specialization of two sites and a free site on a common unit circle
-/

open Polynomial

namespace Erdos104UnitCircles

/-- The sites `(a, b)` and `(c, d)` on two curves and the free site `(x, y)` are at unit distance from
the center `(z, w)`. -/
structure Row {𝕜 K : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K] (f g : 𝕜[X][X]) (a b c d z w x y : K) :
    Prop where
  onA : ev (algebraMap 𝕜 K) a b f = 0
  onB : ev (algebraMap 𝕜 K) c d g = 0
  fst : (z - a) * (w - b) = 1
  snd : (z - c) * (w - d) = 1
  free : (z - x) * (w - y) = 1
  ne : a ≠ c

section place

variable {𝕜 N κ : Type*} [Field 𝕜] [Field N] [Algebra 𝕜 N] [Field κ] [Algebra 𝕜 κ]
  {θ : Place 𝕜 N κ} {z w a c : N} {Z W A : κ}

lemma Place.At.sheet_coeff (hz : θ.At z Z) (hw : θ.At w W) (f : 𝕜[X][X]) (i : ℕ) :
    θ.At ((sheetPoly f z w).coeff i) ((sheetPoly f Z W).coeff i) := by
  obtain ⟨h1, rfl⟩ := hz
  obtain ⟨h2, rfl⟩ := hw
  have e1 : (sheetPoly f z w).coeff i = ((sheetPoly f (⟨z, h1⟩ : θ.ring) ⟨w, h2⟩).coeff i : N) := by
    have := sheetPoly_map θ.ring.val f ⟨z, h1⟩ ⟨w, h2⟩
    change _ = sheetPoly f z w at this
    rw [← this, coeff_map]; rfl
  have e2 : (sheetPoly f (θ.res ⟨z, h1⟩) (θ.res ⟨w, h2⟩)).coeff i
      = θ.res ((sheetPoly f (⟨z, h1⟩ : θ.ring) ⟨w, h2⟩).coeff i) := by
    rw [← sheetPoly_map θ.res, coeff_map]; rfl
  rw [e1, e2]
  exact ⟨Subtype.property _, rfl⟩

lemma Place.At.sheet_root (hz : θ.At z Z) (hw : θ.At w W) (ha : θ.At a A) {f : 𝕜[X][X]}
    (h : (sheetPoly f z w).eval a = 0) : (sheetPoly f Z W).eval A = 0 := by
  have hsum : ∀ m : ℕ, θ.At (∑ i ∈ Finset.range m, (sheetPoly f z w).coeff i * a ^ i)
      (∑ i ∈ Finset.range m, (sheetPoly f Z W).coeff i * A ^ i) := by
    intro m
    induction m with
    | zero => simpa using at_zero θ
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add ((hz.sheet_coeff hw f m).mul (ha.pow m))
  let m := max (sheetPoly f z w).natDegree (sheetPoly f Z W).natDegree + 1
  have h1 := hsum m
  rw [← eval_eq_sum_range' (by omega), ← eval_eq_sum_range' (by omega), h] at h1
  exact h1.unique (at_zero θ)

/-- Two sites that specialize to one site give a multiple root. -/
lemma Place.At.sheet_double (hz : θ.At z Z) (hw : θ.At w W) (ha : θ.At a A) (hc : θ.At c A)
    (hne : a ≠ c) {f : 𝕜[X][X]} (h : (sheetPoly f z w).eval a = 0) (h' : (sheetPoly f z w).eval c = 0) :
    (X - C A) ^ 2 ∣ sheetPoly f Z W := by
  obtain ⟨h1, rfl⟩ := hz
  obtain ⟨h2, rfl⟩ := hw
  obtain ⟨h3, rfl⟩ := ha
  obtain ⟨h4, h5⟩ := hc
  let P := sheetPoly f (⟨z, h1⟩ : θ.ring) ⟨w, h2⟩
  have hP : ∀ (u : N) (hu : u ∈ θ.ring), (sheetPoly f z w).eval u = 0 → P.eval ⟨u, hu⟩ = 0 := by
    intro u hu h0
    refine Subtype.ext ?_
    have e1 := sheetPoly_map θ.ring.val f ⟨z, h1⟩ ⟨w, h2⟩
    change _ = sheetPoly f z w at e1
    rw [← e1, eval_map] at h0
    have e2 := (hom_eval₂ P (RingHom.id _) (θ.ring.val : θ.ring →+* N) ⟨u, hu⟩).symm
    rw [RingHom.comp_id] at e2
    exact (e2.symm.trans h0 : _)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (hP a h3 h)
  have h6 := hP c h4 h'
  rw [hQ, eval_mul, mul_eq_zero] at h6
  have h7 : Polynomial.eval (⟨c, h4⟩ : θ.ring) Q = 0 := h6.resolve_left (by
    rw [eval_sub, eval_X, eval_C, sub_eq_zero]
    exact fun h => hne (congrArg Subtype.val h).symm)
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr h7
  have h8 := sheetPoly_map θ.res f ⟨z, h1⟩ ⟨w, h2⟩
  change P.map _ = _ at h8
  rw [← h8, hQ, hR, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
    map_C, map_C]
  refine ⟨R.map (θ.res : θ.ring →+* κ), ?_⟩
  have h9 : (θ.res : θ.ring →+* κ) ⟨c, h4⟩ = θ.res ⟨a, h3⟩ := h5
  rw [h9, pow_two, mul_assoc]; rfl

end place

section residue

variable {𝕜 N κ : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field N] [Algebra 𝕜 N] [Field κ]
  [IsAlgClosed κ] [Algebra 𝕜 κ] {θ : Place 𝕜 N κ} {f g : 𝕜[X][X]} {e e' : ℕ} {a b c d z w x y : N}

omit [CharZero 𝕜] in
/-- A generic point of the plane does not lie on a curve. -/
lemma IsCurve.not_on {K : Type*} [Field K] [Algebra 𝕜 K] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {x y : K}
    (hy : y ∉ acl 𝕜 {x}) : ev (algebraMap 𝕜 K) x y f ≠ 0 := fun h => hy (hf.mem_acl h)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma not_both_mem_over {K : Type*} [Field K] [Algebra 𝕜 K] {S : Set K} {x y u : K} (hx : x ∉ acl 𝕜 S)
    (hy : y ∉ acl 𝕜 (insert x S)) : ¬ (x ∈ acl 𝕜 (insert u S) ∧ y ∈ acl 𝕜 (insert u S)) := by
  rintro ⟨h1, h2⟩
  have h3 := exchange h1 hx
  exact hy (acl_le (Set.insert_subset h3 ((Set.subset_insert _ _).trans (subset_acl _))) h2)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed κ] in
/-- The finite site over a finite center. -/
lemma IsCurve.exists_site (hf : IsCurve f e) {Z W : κ} (hz : θ.At z Z) (hw : θ.At w W)
    (hZ : Z ∉ acl 𝕜 (∅ : Set κ)) (hW : W ∉ acl 𝕜 (∅ : Set κ)) (h : ev (algebraMap 𝕜 N) a b f = 0)
    (hs : (z - a) * (w - b) = 1) :
    ∃ A B, θ.At a A ∧ θ.At b B ∧ ev (algebraMap 𝕜 κ) A B f = 0 ∧ (Z - A) * (W - B) = 1 := by
  have hroot : (sheetPoly f z w).eval a = 0 := by rw [eval_sheetPoly f hs, h, mul_zero]
  obtain ⟨hdeg, hne⟩ := hf.sheetPoly_natDegree (z := Z) hW
  obtain ⟨A, hA⟩ := Place.exists_of_root (n := 2 * e)
    ((sheetPoly_degree f z w).1.trans (by rw [hf.degA, hf.degB]; omega)) (hz.sheet_coeff hw f)
    (by rw [← hdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne) hroot
  obtain ⟨h1, h2, h3⟩ := hf.site_of_root hZ (hz.sheet_root hw hA hroot)
  have hb : b = w - (z - a)⁻¹ := by rw [← eq_inv_of_mul_eq_one_right hs]; ring
  exact ⟨A, _, hA, by rw [hb]; exact hw.sub ((hz.sub hA).inv h1), h3, h2⟩

/-- The points of a curve at distance two from a generic point are algebraic over it. -/
lemma IsCurve.antipode_mem (hg : IsCurve g e') {X' Y C' D : κ} (hX : X' ∉ acl 𝕜 (∅ : Set κ))
    (hgD : ev (algebraMap 𝕜 κ) C' D g = 0) (h4 : (X' - C') * (Y - D) = 4) :
    C' ∈ acl 𝕜 {X', Y} ∧ D ∈ acl 𝕜 {X', Y} := by
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap 𝕜 κ).injective
  have two : (2 : κ) ≠ 0 := two_ne_zero
  have htwo : ∀ S : Set κ, (2 : κ) ∈ acl 𝕜 S := fun S => by
    have := algebraMap_mem_acl (𝕜 := 𝕜) S 2
    rwa [map_ofNat] at this
  have hX2 : X' / 2 ∉ acl 𝕜 (∅ : Set κ) := fun h => hX (by
    have := mul_mem h (htwo _); rwa [div_mul_cancel₀ _ two] at this)
  have h1 : C' / 2 ∈ acl 𝕜 {X' / 2, Y / 2} := by
    refine hg.double.site_mem_acl (y := D / 2) (Or.inl hX2) (by linear_combination h4 / 4) ?_
    rw [ev_double, mul_div_cancel₀ _ two, mul_div_cancel₀ _ two]; exact hgD
  have h2 : C' / 2 ∈ acl 𝕜 {X', Y} := acl_le (by
    rintro t (rfl | rfl)
    · exact div_mem (subset_acl _ (by simp)) (htwo _)
    · exact div_mem (subset_acl _ (by simp)) (htwo _)) h1
  have h3 : C' ∈ acl 𝕜 {X', Y} := by
    have := mul_mem h2 (htwo _); rwa [div_mul_cancel₀ _ two] at this
  exact ⟨h3, acl_le (Set.singleton_subset_iff.mpr h3) (hg.mem_acl hgD)⟩

/-- The specialization of a row at an antipodal position of the free site and the second site. -/
lemma Row.antipodal (hf : IsCurve f e) (hg : IsCurve g e') (r : Row f g a b c d z w x y) {X' Y C' D : κ}
    (hx : θ.At x X') (hy : θ.At y Y) (hc : θ.At c C') (hd : θ.At d D) (hX : X' ∉ acl 𝕜 (∅ : Set κ))
    (hY : Y ∉ acl 𝕜 {X'}) (hgD : ev (algebraMap 𝕜 κ) C' D g = 0) (h4 : (X' - C') * (Y - D) = 4) :
    ∃ A B, θ.At a A ∧ θ.At b B ∧ θ.At z ((X' + C') / 2) ∧ θ.At w ((Y + D) / 2) ∧
      ev (algebraMap 𝕜 κ) A B f = 0 ∧ A ∉ acl 𝕜 (∅ : Set κ) ∧ A ∈ acl 𝕜 {X', Y} ∧
      ((X' + C') / 2 - A) ^ 2 ≠ ((X' - C') / 2) ^ 2 := by
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap 𝕜 κ).injective
  have two : (2 : κ) ≠ 0 := two_ne_zero
  have four : (4 : κ) ≠ 0 := by exact_mod_cast (four_ne_zero : (4 : ℕ) ≠ 0)
  have h40 : (X' - C') * (Y - D) ≠ 0 := by rw [h4]; exact four
  have hu := left_ne_zero_of_mul h40
  have hv := right_ne_zero_of_mul h40
  obtain ⟨G, hG, hG2⟩ := Place.exists_of_quadratic (x := z - c) (hy.sub hd)
    (((hx.sub hc).mul (hy.sub hd)).sub ((Place.at_zero θ).add
      (((hx.sub hc).mul (hy.sub hd)).add ((hx.sub hc).mul (hy.sub hd))))) (hx.sub hc) hv
    (by linear_combination center_quadratic r.snd r.free)
  have hG3 : G = (X' - C') / 2 := by
    have : (2 * G - (X' - C')) ^ 2 = 0 := by
      linear_combination (X' - C') * hG2 - (G ^ 2 - (X' - C') * G) * h4
    rw [eq_div_iff two]
    linear_combination pow_eq_zero_iff two_ne_zero |>.mp this
  have hz : θ.At z ((X' + C') / 2) := by
    have := hG.add hc
    rw [hG3, sub_add_cancel] at this
    convert this using 1
    field_simp; ring
  have hw : θ.At w ((Y + D) / 2) := by
    have h1 : w = (z - c)⁻¹ + d := by rw [← eq_inv_of_mul_eq_one_right r.snd]; ring
    rw [h1]
    have h2 := (hG.inv (by rw [hG3]; exact div_ne_zero hu two)).add hd
    convert h2 using 1
    have h3 : G⁻¹ = (Y - D) / 2 := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [hG3]; linear_combination h4 / 4
    rw [h3]; field_simp; ring
  set Z := (X' + C') / 2 with hZ
  set W := (Y + D) / 2 with hW
  have hsD : (Z - C') * (W - D) = 1 := by rw [hZ, hW]; linear_combination h4 / 4
  have eX : X' = 2 * Z - C' := by rw [hZ]; field_simp; ring
  have eY : Y = 2 * W - D := by rw [hW]; field_simp; ring
  have htwo : ∀ S : Set κ, (2 : κ) ∈ acl 𝕜 S := fun S => by
    have := algebraMap_mem_acl (𝕜 := 𝕜) S 2
    rwa [map_ofNat] at this
  have key : ∀ u : κ, ¬ (Z ∈ acl 𝕜 {u} ∧ W ∈ acl 𝕜 {u}) := by
    rintro u ⟨h1, h2⟩
    have hC : ∃ v : κ, Z ∈ acl 𝕜 {v} ∧ W ∈ acl 𝕜 {v} ∧ C' ∈ acl 𝕜 {v} := by
      by_cases h0 : Z ∉ acl 𝕜 (∅ : Set κ) ∨ W ∉ acl 𝕜 (∅ : Set κ)
      · refine ⟨u, h1, h2, acl_le ?_ (hg.site_mem_acl h0 hsD hgD)⟩
        rintro t (rfl | rfl)
        · exact h1
        · exact h2
      · push Not at h0
        exact ⟨C', acl_le (Set.empty_subset _) h0.1, acl_le (Set.empty_subset _) h0.2, mem_acl_self _⟩
    obtain ⟨v, k1, k2, k3⟩ := hC
    have k4 : D ∈ acl 𝕜 {v} := acl_le (Set.singleton_subset_iff.mpr k3) (hg.mem_acl hgD)
    refine not_both_mem (x := v) hX hY ⟨?_, ?_⟩
    · rw [eX]; exact sub_mem (mul_mem (htwo _) k1) k3
    · rw [eY]; exact sub_mem (mul_mem (htwo _) k2) k4
  have hZ0 : Z ∉ acl 𝕜 (∅ : Set κ) := fun h => key W ⟨acl_le (Set.empty_subset _) h, mem_acl_self _⟩
  have hWZ : W ∉ acl 𝕜 {Z} := fun h => key Z ⟨mem_acl_self _, h⟩
  have hW0 : W ∉ acl 𝕜 (∅ : Set κ) := fun h => hWZ (acl_le (Set.empty_subset _) h)
  obtain ⟨A, B, hA, hB, hfA, hsA⟩ := hf.exists_site hz hw hZ0 hW0 r.onA r.fst
  have hCXY := hg.antipode_mem hX hgD h4
  refine ⟨A, B, hA, hB, hz, hw, hfA, (hf.sheet_generic hZ0 hWZ hfA hsA).1, ?_, fun h => ?_⟩
  · refine acl_le ?_ (hf.site_mem_acl (Or.inl hZ0) hsA hfA)
    rintro t (rfl | rfl)
    · exact div_mem (add_mem (subset_acl _ (by simp)) hCXY.1) (htwo _)
    · exact div_mem (add_mem (subset_acl _ (by simp)) hCXY.2) (htwo _)
  · have eC : (X' - C') / 2 = Z - C' := by rw [hZ]; field_simp; ring
    rw [eC] at h
    have hα : Z - C' ≠ 0 := left_ne_zero_of_mul (by rw [hsD]; exact one_ne_zero)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
    · have hAC : A = C' := by linear_combination -h1
      have hBD : B = D := by
        rw [h1] at hsA
        have := mul_left_cancel₀ hα (hsA.trans hsD.symm)
        linear_combination -this
      have hC0 := (hg.sheet_generic hZ0 hWZ hgD hsD).1
      have hass := hg.same hf hC0 hgD (by rw [← hAC, ← hBD]; exact hfA)
      have hcf : ev (algebraMap 𝕜 N) c d f = 0 := by
        obtain ⟨k, hk⟩ := hass.dvd
        rw [hk]
        exact (eval₂_mul _ _).trans (by rw [show eval₂ _ d g = 0 from r.onB, zero_mul])
      have hroot : ∀ u v, ev (algebraMap 𝕜 N) u v f = 0 → (z - u) * (w - v) = 1 →
          (sheetPoly f z w).eval u = 0 := fun u v h1 h2 => by rw [eval_sheetPoly f h2, h1, mul_zero]
      have hmul := hz.sheet_double hw hA (by rw [hAC]; exact hc) r.ne (hroot a b r.onA r.fst)
        (hroot c d hcf r.snd)
      have hgen := hf.sheet_generic hZ0 hWZ hfA hsA
      exact hf.not_tangent hgen.1 (mem_acl_self A) hgen.2 hfA (tangent_of_multiple hsA hmul)
    · have hAX : A = X' := by rw [eX]; linear_combination -h1
      have hBY : B = Y := by
        rw [h1] at hsA
        have : W - B = -(W - D) := by
          apply mul_left_cancel₀ hα
          linear_combination -hsA + hsD
        rw [eY]; linear_combination -this
      exact hf.not_on hY (by rw [← hAX, ← hBY]; exact hfA)

/-- The specialization of a row in which the free site is generic over the first site. -/
lemma Row.generic (hf : IsCurve f e) (hg : IsCurve g e') (r : Row f g a b c d z w x y) {X' Y A B : κ}
    (hx : θ.At x X') (hy : θ.At y Y) (ha : θ.At a A) (hb : θ.At b B) {S : Set κ}
    (hfA : ev (algebraMap 𝕜 κ) A B f = 0) (hA0 : A ∉ acl 𝕜 (∅ : Set κ)) (hAS : A ∈ acl 𝕜 S)
    (hX : X' ∉ acl 𝕜 S) (hY : Y ∉ acl 𝕜 (insert X' S)) :
    ∃ Z W C' D, θ.At z Z ∧ θ.At w W ∧ θ.At c C' ∧ θ.At d D ∧ Z - A ≠ 0 ∧ Z - C' ≠ 0 ∧
      (Z - C') ^ 2 ≠ (Z - X') ^ 2 ∧
      (Z - A) ^ 2 * ev (algebraMap 𝕜 κ) B A (derivative (Bivariate.swap f))
        ≠ ev (algebraMap 𝕜 κ) A B (derivative f) := by
  have hBS : B ∈ acl 𝕜 S := acl_le (Set.singleton_subset_iff.mpr hAS) (hf.mem_acl hfA)
  have hSX : acl 𝕜 S ≤ acl 𝕜 (insert X' S) := acl_le ((Set.subset_insert _ _).trans (subset_acl _))
  have hu : X' - A ≠ 0 := fun h => hX (by rw [sub_eq_zero.mp h]; exact hAS)
  have hv : Y - B ≠ 0 := fun h => hY (by rw [sub_eq_zero.mp h]; exact hSX hBS)
  obtain ⟨G, hG, hG2⟩ := Place.exists_of_quadratic (x := z - a) (hy.sub hb)
    (((hx.sub ha).mul (hy.sub hb)).sub ((Place.at_zero θ).add
      (((hx.sub ha).mul (hy.sub hb)).add ((hx.sub ha).mul (hy.sub hb))))) (hx.sub ha) hv
    (by linear_combination center_quadratic r.fst r.free)
  have hG0 : G ≠ 0 := by
    rintro rfl
    apply hu; linear_combination hG2
  have hz : θ.At z (G + A) := by have := hG.add ha; rwa [sub_add_cancel] at this
  have hw : θ.At w (G⁻¹ + B) := by
    have h1 : w = (z - a)⁻¹ + b := by rw [← eq_inv_of_mul_eq_one_right r.fst]; ring
    rw [h1]; exact (hG.inv hG0).add hb
  set Z := G + A with hZ
  set W := G⁻¹ + B with hW
  have hsA : (Z - A) * (W - B) = 1 := by
    rw [hZ, hW, add_sub_cancel_right, add_sub_cancel_right, mul_inv_cancel₀ hG0]
  have hsX : (Z - X') * (W - Y) = 1 := by
    have := (hz.sub hx).mul (hw.sub hy)
    rw [r.free] at this
    exact this.unique (Place.at_one θ)
  have hZS : Z ∉ acl 𝕜 S := by
    intro h
    have h1 : W ∈ acl 𝕜 S := by
      rw [center_snd hsA]; exact add_mem hBS (inv_mem (sub_mem h hAS))
    apply hY
    have h2 : Y = W - (Z - X')⁻¹ := by rw [← eq_inv_of_mul_eq_one_right hsX]; ring
    rw [h2]
    exact sub_mem (hSX h1) (inv_mem (sub_mem (hSX h) (subset_acl _ (Set.mem_insert _ _))))
  have hWS : W ∉ acl 𝕜 S := by
    intro h
    apply hZS
    have h2 : Z = A + (W - B)⁻¹ := center_snd (by rw [mul_comm]; exact hsA)
    rw [h2]; exact add_mem hAS (inv_mem (sub_mem h hBS))
  have h0S : acl 𝕜 (∅ : Set κ) ≤ acl 𝕜 S := acl_le (Set.empty_subset _)
  have hZ0 : Z ∉ acl 𝕜 (∅ : Set κ) := fun h => hZS (h0S h)
  have hW0 : W ∉ acl 𝕜 (∅ : Set κ) := fun h => hWS (h0S h)
  obtain ⟨C', D, hC, hD, hgD, hsD⟩ := hg.exists_site hz hw hZ0 hW0 r.onB r.snd
  have hα : Z - C' ≠ 0 := left_ne_zero_of_mul (by rw [hsD]; exact one_ne_zero)
  refine ⟨Z, W, C', D, hz, hw, hC, hD, by rw [hZ, add_sub_cancel_right]; exact hG0, hα, fun h => ?_,
    hf.not_tangent hA0 hAS hZS hfA⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h1 | h1
  · have e1 : X' = C' := by linear_combination -h1
    have e2 : Y = D := by
      rw [h1] at hsX
      have := mul_left_cancel₀ hα (hsX.trans hsD.symm)
      linear_combination -this
    refine hg.not_on (x := X') (y := Y) (fun h => hY (acl_le ?_ h)) (by rw [e1, e2]; exact hgD)
    rintro t rfl; exact subset_acl _ (Set.mem_insert _ _)
  · have hWY : W - Y = -(W - D) := by
      rw [h1] at hsX
      apply mul_left_cancel₀ hα
      linear_combination -hsX + hsD
    have htwo : (2 : κ) ∈ acl 𝕜 (insert Z S) := by
      have := algebraMap_mem_acl (𝕜 := 𝕜) (insert Z S) 2
      rwa [map_ofNat] at this
    have hSZ : acl 𝕜 S ≤ acl 𝕜 (insert Z S) := acl_le ((Set.subset_insert _ _).trans (subset_acl _))
    have k1 : Z ∈ acl 𝕜 (insert Z S) := subset_acl _ (Set.mem_insert _ _)
    have k2 : W ∈ acl 𝕜 (insert Z S) := by
      rw [center_snd hsA]; exact add_mem (hSZ hBS) (inv_mem (sub_mem k1 (hSZ hAS)))
    have k3 : C' ∈ acl 𝕜 (insert Z S) := acl_le (by
      rintro t (rfl | rfl)
      · exact k1
      · exact k2) (hg.site_mem_acl (Or.inl hZ0) hsD hgD)
    have k4 : D ∈ acl 𝕜 (insert Z S) := acl_le (Set.singleton_subset_iff.mpr k3) (hg.mem_acl hgD)
    refine not_both_mem_over hX hY (u := Z) ⟨?_, ?_⟩
    · rw [show X' = 2 * Z - C' by linear_combination -h1]
      exact sub_mem (mul_mem htwo k1) k3
    · rw [show Y = 2 * W - D by linear_combination -hWY]
      exact sub_mem (mul_mem htwo k2) k4

end residue

end Erdos104UnitCircles
