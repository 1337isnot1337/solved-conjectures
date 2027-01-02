import Conjectures.Erdos104UnitCircles.Nonreal

/-!
# Two sites at antipodal positions of a generic point
-/

open Polynomial

namespace Erdos104UnitCircles

/-- Doubling the coordinates of a plane curve. -/
noncomputable def double {𝕜 : Type*} [Field 𝕜] : 𝕜[X][X] →+* 𝕜[X][X] :=
  eval₂RingHom (C.comp (compRingHom (C 2 * X))) (C (C 2) * X)

section double

variable {𝕜 : Type*} [Field 𝕜]

lemma ev_double {L : Type*} [CommRing L] [Algebra 𝕜 L] (a b : L) (f : 𝕜[X][X]) :
    ev (algebraMap 𝕜 L) a b (double f) = ev (algebraMap 𝕜 L) (2 * a) (2 * b) f := by
  have h : (eval₂RingHom (eval₂RingHom (algebraMap 𝕜 L) a) b).comp (double (𝕜 := 𝕜))
      = eval₂RingHom (eval₂RingHom (algebraMap 𝕜 L) (2 * a)) (2 * b) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r; simp [double]
    · simp [double, map_ofNat (algebraMap 𝕜 L) 2]
    · simp [double, map_ofNat (algebraMap 𝕜 L) 2]
  exact congrArg (fun g : 𝕜[X][X] →+* L => g f) h

lemma swap_double (f : 𝕜[X][X]) : Bivariate.swap (double f) = double (Bivariate.swap f) := by
  have h : ((Bivariate.swap (R := 𝕜) : 𝕜[X][X] ≃ₐ[𝕜] 𝕜[X][X]) : 𝕜[X][X] →+* 𝕜[X][X]).comp double
      = double.comp ((Bivariate.swap (R := 𝕜) : 𝕜[X][X] ≃ₐ[𝕜] 𝕜[X][X]) : 𝕜[X][X] →+* 𝕜[X][X]) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext1 r; simp [double, Bivariate.swap_C]
    · simp [double, Bivariate.swap_C]
    · simp [double, Bivariate.swap_C, Bivariate.swap_Y]
  exact congrArg (fun g : 𝕜[X][X] →+* 𝕜[X][X] => g f) h

/-- The inverse of doubling. -/
noncomputable def halve {𝕜 : Type*} [Field 𝕜] : 𝕜[X][X] →+* 𝕜[X][X] :=
  eval₂RingHom (C.comp (compRingHom (C 2⁻¹ * X))) (C (C 2⁻¹) * X)

variable [CharZero 𝕜]

lemma halve_double (f : 𝕜[X][X]) : halve (double f) = f := by
  have h : (halve (𝕜 := 𝕜)).comp double = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r; simp [double, halve]
    · simp only [double, halve, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, coe_compRingHom_apply,
        X_comp, mul_comp, C_comp, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul]; simp
    · simp only [double, halve, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, eval₂_mul, eval₂_X,
        coe_compRingHom_apply, C_comp, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul, ← C_mul]; simp
  exact congrArg (fun g : 𝕜[X][X] →+* 𝕜[X][X] => g f) h

lemma double_halve (f : 𝕜[X][X]) : double (halve f) = f := by
  have h : (double (𝕜 := 𝕜)).comp halve = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r; simp [double, halve]
    · simp only [double, halve, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, coe_compRingHom_apply,
        X_comp, mul_comp, C_comp, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul]; simp
    · simp only [double, halve, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, eval₂_mul, eval₂_X,
        coe_compRingHom_apply, C_comp, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul, ← C_mul]; simp
  exact congrArg (fun g : 𝕜[X][X] →+* 𝕜[X][X] => g f) h

omit [CharZero 𝕜] in
lemma natDegree_double_le (f : 𝕜[X][X]) : (double f).natDegree ≤ f.natDegree := by
  rw [double, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_mul_le).trans ?_
  have h1 : (C.comp (compRingHom (C 2 * X)) (f.coeff i) : 𝕜[X][X]).natDegree = 0 := natDegree_C _
  have h2 : ((C (C (2 : 𝕜)) * X : 𝕜[X][X]) ^ i).natDegree ≤ i := by
    refine natDegree_pow_le.trans ?_
    have : (C (C (2 : 𝕜)) * X : 𝕜[X][X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    nlinarith
  rw [h1, zero_add]
  exact h2.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

omit [CharZero 𝕜] in
lemma natDegree_halve_le (f : 𝕜[X][X]) : (halve f).natDegree ≤ f.natDegree := by
  rw [halve, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_mul_le).trans ?_
  have h1 : (C.comp (compRingHom (C 2⁻¹ * X)) (f.coeff i) : 𝕜[X][X]).natDegree = 0 := natDegree_C _
  have h2 : ((C (C (2⁻¹ : 𝕜)) * X : 𝕜[X][X]) ^ i).natDegree ≤ i := by
    refine natDegree_pow_le.trans ?_
    have : (C (C (2⁻¹ : 𝕜)) * X : 𝕜[X][X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    nlinarith
  rw [h1, zero_add]
  exact h2.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma natDegree_double (f : 𝕜[X][X]) : (double f).natDegree = f.natDegree :=
  le_antisymm (natDegree_double_le f) (by
    have := natDegree_halve_le (double f)
    rwa [halve_double] at this)

lemma IsCurve.double {f : 𝕜[X][X]} {e : ℕ} (h : IsCurve f e) :
    IsCurve (Erdos104UnitCircles.double f) e := by
  let E : 𝕜[X][X] ≃+* 𝕜[X][X] :=
    { (Erdos104UnitCircles.double (𝕜 := 𝕜)) with
      invFun := halve, left_inv := halve_double, right_inv := double_halve }
  refine ⟨(MulEquiv.irreducible_iff E).mpr h.irr, by rw [natDegree_double]; exact h.degB, ?_, h.pos⟩
  rw [swap_double, natDegree_double]; exact h.degA

end double

section generic

variable {𝕜 K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field K] [Algebra 𝕜 K]

/-- The unit circle about a center that is not algebraic over the site is not tangent to the curve. -/
lemma IsCurve.not_tangent {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z a b : K} {S : Set K}
    (ha : a ∉ acl 𝕜 (∅ : Set K)) (haS : a ∈ acl 𝕜 S) (hz : z ∉ acl 𝕜 S)
    (h : ev (algebraMap 𝕜 K) a b f = 0) :
    (z - a) ^ 2 * ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f))
      ≠ ev (algebraMap 𝕜 K) a b (derivative f) := by
  intro h0
  have hbS : b ∈ acl 𝕜 S := acl_le (Set.singleton_subset_iff.mpr haS) (hf.mem_acl h)
  have hb : b ∉ acl 𝕜 (∅ : Set K) := fun hb =>
    ha (acl_le (Set.singleton_subset_iff.mpr hb) (hf.mem_acl' h))
  have hpoly : ∀ (p : 𝕜[X][X]) (u v : K), u ∈ acl 𝕜 S → v ∈ acl 𝕜 S →
      ev (algebraMap 𝕜 K) u v p ∈ acl 𝕜 S := by
    intro p u v hu hv
    rw [ev, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (poly_mem_acl hu _) (pow_mem hv _)
  have h1 := hpoly (derivative (Bivariate.swap f)) b a hbS haS
  have h2 := hpoly (derivative f) a b haS hbS
  have h3 : ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f)) ≠ 0 :=
    hf.swap.smooth hb (by rw [ev_swap]; exact h)
  refine hz ?_
  let Q : K[X] := (X - C a) ^ 2 * C (ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f)))
    - C (ev (algebraMap 𝕜 K) a b (derivative f))
  have hQ : Q ≠ 0 := by
    intro hQ
    have e1 := congrArg (eval a) hQ
    have e2 := congrArg (eval (a + 1)) hQ
    simp only [Q, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at e1 e2
    apply h3
    linear_combination e2 - e1
  refine mem_acl_of_root Q hQ ?_ (by simp only [Q, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; rw [h0, sub_self])
  have hmem : ∀ c ∈ acl 𝕜 S, (C c : K[X]) ∈ Polynomial.lifts (algebraMap (acl 𝕜 S) K) := fun c hc =>
    Polynomial.C_mem_lifts (algebraMap (acl 𝕜 S) K) ⟨c, hc⟩
  have hX : (X : K[X]) ∈ Polynomial.lifts (algebraMap (acl 𝕜 S) K) := Polynomial.X_mem_lifts _
  have hQl : Q ∈ Polynomial.lifts (algebraMap (acl 𝕜 S) K) := by
    have e : Q = (X + C (-a)) ^ 2 * C (ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f)))
        + C (-ev (algebraMap 𝕜 K) a b (derivative f)) := by
      simp only [Q, map_neg]; ring
    rw [e]
    exact add_mem (mul_mem (pow_mem (add_mem hX (hmem _ (neg_mem haS))) 2) (hmem _ h1)) (hmem _ (neg_mem h2))
  intro i
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts Q).mp hQl i
  rw [← hc]; exact c.2

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- A multiple root of the site polynomial is a tangency. -/
lemma tangent_of_multiple {f : 𝕜[X][X]} {z w a b : K} (hs : (z - a) * (w - b) = 1)
    (h : (X - C a) ^ 2 ∣ sheetPoly f z w) :
    (z - a) ^ 2 * ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f))
      = ev (algebraMap 𝕜 K) a b (derivative f) := by
  have hα : z - a ≠ 0 := left_ne_zero_of_mul (by rw [hs]; exact one_ne_zero)
  obtain ⟨i, hi, hi0⟩ := exists_local_inv hα
  have hb : w - (z - a)⁻¹ = b := by
    rw [← eq_inv_of_mul_eq_one_right hs]; ring
  obtain ⟨k, hk⟩ := order_of_root f z w a i hi h
  have h1 := congrArg (fun u => PowerSeries.constantCoeff (derX 𝕜 u)) hk
  rw [der_ev] at h1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derX_X, map_add, map_sub, derX_C, smul_eq_mul,
    map_mul, map_nsmul, map_pow, PowerSeries.constantCoeff_X, map_one, zero_add, zero_sub, map_neg] at h1
  have h2 := congrArg (fun u => PowerSeries.constantCoeff (derX 𝕜 u)) hi
  simp only [Derivation.leibniz, derX_X, map_sub, derX_C, smul_eq_mul, map_add, map_mul,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, map_one, zero_sub, map_neg, hi0, sub_zero,
    Derivation.map_one_eq_zero, map_zero] at h2
  rw [const_ev, hi0, hb] at h1
  have h3 : PowerSeries.constantCoeff (ev (algebraMap 𝕜 (PowerSeries K)) (PowerSeries.C w - i)
      (PowerSeries.C a + PowerSeries.X) (derivative (Bivariate.swap f)))
      = ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f)) := by
    have := map_ev_alg (constHom 𝕜 K) (PowerSeries.C w - i) (PowerSeries.C a + PowerSeries.X)
      (derivative (Bivariate.swap f))
    have e1 : constHom 𝕜 K (PowerSeries.C w - i) = b := by
      change PowerSeries.constantCoeff _ = b
      rw [map_sub, hi0, PowerSeries.constantCoeff_C, hb]
    have e2 : constHom 𝕜 K (PowerSeries.C a + PowerSeries.X) = a := by
      change PowerSeries.constantCoeff _ = a
      simp
    rw [e1, e2] at this
    exact this
  rw [h3] at h1
  have h4 : (z - a) ^ 2 * PowerSeries.constantCoeff (derX 𝕜 i) = 1 := by
    have : (z - a) * (z - a)⁻¹ = 1 := mul_inv_cancel₀ hα
    linear_combination (z - a) * h2 + this
  have h5 : ev (algebraMap 𝕜 K) b a (derivative (Bivariate.swap f))
      - ev (algebraMap 𝕜 K) a b (derivative f) * PowerSeries.constantCoeff (derX 𝕜 i) = 0 := by
    have h6 := h1
    simp at h6
    linear_combination h6
  linear_combination (z - a) ^ 2 * h5 + ev (algebraMap 𝕜 K) a b (derivative f) * h4

/-- Elements algebraic over the closure of a set belong to that closure. -/
lemma mem_acl_of_base {𝕜 K : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K] {S : Set K} {x : K}
    (h : x ∈ acl (acl 𝕜 S) (∅ : Set K)) : x ∈ acl 𝕜 S := by
  obtain ⟨p, hp, hpx⟩ := mem_acl.mp h
  refine mem_acl_of_root (p.map (algebraMap _ K))
    ((Polynomial.map_ne_zero_iff (algebraMap (IntermediateField.adjoin (acl 𝕜 S) (∅ : Set K)) K).injective).mpr hp)
    (fun i => ?_) (by rw [eval_map]; exact hpx)
  rw [coeff_map]
  generalize p.coeff i = q
  obtain ⟨q, hq⟩ := q
  have h1 : q ∈ (⊥ : IntermediateField (acl 𝕜 S) K) := by
    rw [← IntermediateField.adjoin_empty]; exact hq
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp h1
  change q ∈ acl 𝕜 S
  rw [← hr]; exact r.2

omit [CharZero 𝕜] in
/-- Independent points of a curve do not lie on a circle of fixed radius about each other. -/
lemma IsCurve.not_concentric {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a b a₁ b₁ : K}
    (h : ev (algebraMap 𝕜 K) a b f = 0) (h₁ : ev (algebraMap 𝕜 K) a₁ b₁ f = 0)
    (hne : a₁ ∉ acl 𝕜 {a}) {k : 𝕜} (hk : k ≠ 0) :
    (a₁ - a) * (b₁ - b) ≠ algebraMap 𝕜 K k := by
  intro h0
  let F := acl 𝕜 {a}
  let α : F := ⟨a, mem_acl_self a⟩
  let β : F := ⟨b, hf.mem_acl h⟩
  have hcomp : (algebraMap F K).comp (algebraMap 𝕜 F) = algebraMap 𝕜 K := rfl
  have hirr : Irreducible (bmap (algebraMap 𝕜 F) f) := irreducible_bmap _ hf.irr
  obtain ⟨Q, hQ⟩ := dvd_of_generic_fst (L := K) (g := circ α β (algebraMap 𝕜 F k)) hirr
    (fun hc => hne (mem_acl_of_base hc)) (by rw [ev_bmap, hcomp]; exact h₁)
    (by rw [ev_circ]; exact sub_eq_zero.mpr h0)
  have h2 := congrArg (ev (algebraMap F K) a b) hQ
  have hmul : ∀ P Q : F[X][X], ev (algebraMap F K) a b (P * Q)
      = ev (algebraMap F K) a b P * ev (algebraMap F K) a b Q := fun P Q => eval₂_mul _ _
  rw [ev_circ, hmul] at h2
  have h3 : ev (algebraMap F K) a b (bmap (algebraMap 𝕜 F) f) = 0 := by rw [ev_bmap, hcomp]; exact h
  rw [h3, zero_mul] at h2
  have h4 : algebraMap F K α = a := rfl
  have h5 : algebraMap F K (algebraMap 𝕜 F k) = algebraMap 𝕜 K k := rfl
  rw [h4, sub_self, zero_mul, zero_sub, h5, neg_eq_zero] at h2
  exact hk ((map_eq_zero _).mp h2)

/-- A generic center has two different sites on a curve. -/
lemma IsCurve.two_sites [IsAlgClosed K] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w : K}
    (hz : z ∉ acl 𝕜 (∅ : Set K)) (hw : w ∉ acl 𝕜 {z}) :
    ∃ a b a₁ b₁ : K, a ≠ a₁ ∧ ev (algebraMap 𝕜 K) a b f = 0 ∧ (z - a) * (w - b) = 1 ∧
      ev (algebraMap 𝕜 K) a₁ b₁ f = 0 ∧ (z - a₁) * (w - b₁) = 1 := by
  classical
  have hw0 : w ∉ acl 𝕜 (∅ : Set K) := fun h => hw (acl_le (Set.empty_subset _) h)
  obtain ⟨hdeg, hne⟩ := hf.sheetPoly_natDegree (z := z) hw0
  have hpos := hf.pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (sheetPoly f z w) (by
    rw [degree_eq_natDegree hne, hdeg]; exact_mod_cast (by omega : 2 * e ≠ 0))
  obtain ⟨-, h1, h2⟩ := hf.site_of_root hz ha
  by_contra hcon
  have hroots : ∀ x ∈ (sheetPoly f z w).roots, x = a := by
    intro x hx
    obtain ⟨-, k1, k2⟩ := hf.site_of_root hz (mem_roots'.mp hx).2
    by_contra hxa
    exact hcon ⟨a, _, x, _, fun h => hxa h.symm, h2, h1, k2, k1⟩
  have hcard : (sheetPoly f z w).roots.card = 2 * e := by
    rw [← hdeg]; exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hmul : (X - C a) ^ 2 ∣ sheetPoly f z w := by
    refine (pow_dvd_pow _ (?_ : 2 ≤ (sheetPoly f z w).rootMultiplicity a)).trans
      (pow_rootMultiplicity_dvd _ _)
    rw [← count_roots, Multiset.eq_replicate_card.mpr hroots, Multiset.count_replicate_self, hcard]
    omega
  have hgen := hf.sheet_generic hz hw h2 h1
  exact hf.not_tangent hgen.1 (mem_acl_self a) hgen.2 h2 (tangent_of_multiple h1 hmul)

/-- A generic point is at distance two from two points of a curve in directions whose squares
differ. -/
lemma IsCurve.exists_antipodes [IsAlgClosed K] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {x y : K}
    (hx : x ∉ acl 𝕜 (∅ : Set K)) (hy : y ∉ acl 𝕜 {x}) :
    ∃ c d c₁ d₁ : K, ev (algebraMap 𝕜 K) c d f = 0 ∧ (x - c) * (y - d) = 4 ∧
      ev (algebraMap 𝕜 K) c₁ d₁ f = 0 ∧ (x - c₁) * (y - d₁) = 4 ∧ (x - c) ^ 2 ≠ (x - c₁) ^ 2 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have htwo : ∀ S : Set K, (2 : K) ∈ acl 𝕜 S := fun S => by
    have := algebraMap_mem_acl (𝕜 := 𝕜) S 2
    rwa [map_ofNat] at this
  have hhalf : ∀ (S : Set K) (u : K), u / 2 ∈ acl 𝕜 S → u ∈ acl 𝕜 S := fun S u h => by
    have := mul_mem h (htwo S)
    rwa [div_mul_cancel₀ _ h2] at this
  have hz : x / 2 ∉ acl 𝕜 (∅ : Set K) := fun h => hx (hhalf _ _ h)
  have hw : y / 2 ∉ acl 𝕜 {x / 2} := fun h => hy (hhalf _ _ (acl_le (by
    rintro _ rfl; exact div_mem (mem_acl_self x) (htwo _)) h))
  obtain ⟨a, b, a₁, b₁, hne, e1, e2, e3, e4⟩ := hf.double.two_sites hz hw
  refine ⟨2 * a, 2 * b, 2 * a₁, 2 * b₁, (ev_double a b f).symm.trans e1, ?_,
    (ev_double a₁ b₁ f).symm.trans e3, ?_, fun h => ?_⟩
  · have : x = 2 * (x / 2) := by field_simp
    have h' : y = 2 * (y / 2) := by field_simp
    rw [this, h']; linear_combination 4 * e2
  · have : x = 2 * (x / 2) := by field_simp
    have h' : y = 2 * (y / 2) := by field_simp
    rw [this, h']; linear_combination 4 * e4
  · have h3 : (a - a₁) * (x / 2 - a + (x / 2 - a₁)) = 0 := by
      have : x = 2 * (x / 2) := by field_simp
      rw [this] at h
      have h4 : (4 : K) ≠ 0 := by exact_mod_cast (four_ne_zero : (4 : ℕ) ≠ 0)
      apply mul_left_cancel₀ h4
      linear_combination -h
    have h5 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
    have hα : x / 2 - a ≠ 0 := left_ne_zero_of_mul (by rw [e2]; exact one_ne_zero)
    have h6 : y / 2 - b₁ = -(y / 2 - b) := by
      apply mul_left_cancel₀ hα
      linear_combination (y / 2 - b₁) * h5 - e4 + e2
    refine hf.double.not_concentric e1 e3 (hf.double.pair_generic hf.double hz hw e1 e2 e3 e4 hne)
      (k := 4) (by exact_mod_cast (four_ne_zero : (4 : ℕ) ≠ 0)) ?_
    rw [map_ofNat]
    linear_combination 4 * e2 - ((y / 2 - b) - (y / 2 - b₁)) * h5 - 2 * (x / 2 - a) * h6

end generic

end Erdos104UnitCircles
