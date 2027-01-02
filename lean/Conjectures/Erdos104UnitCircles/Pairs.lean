import Conjectures.Erdos104UnitCircles.Sheets
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Ordered pairs of sites on the same curve
-/

open Polynomial IntermediateField

namespace Erdos104UnitCircles

/-- A polynomial evaluated at a nonconstant linear power series vanishes only if it is zero. -/
lemma transc_linear {k : Type*} [Field k] (r c : k) (hc : c ≠ 0) (p : k[X])
    (h : eval₂ (PowerSeries.C : k →+* PowerSeries k) (PowerSeries.C r + PowerSeries.C c * PowerSeries.X) p
      = 0) : p = 0 := by
  have h1 : ((p.comp (C r + C c * X) : k[X]) : PowerSeries k) = 0 := by
    rw [← h, comp]
    have : ((eval₂ C (C r + C c * X) p : k[X]) : PowerSeries k)
        = Polynomial.coeToPowerSeries.ringHom (eval₂ C (C r + C c * X) p) := rfl
    rw [this, hom_eval₂]
    congr 1
    · ext x; simp
    · simp
  have h2 : p.comp (C r + C c * X) = 0 := by exact_mod_cast h1
  have hd : (C r + C c * X : k[X]).natDegree = 1 := by
    rw [add_comm]; exact natDegree_linear hc
  have h3 := congrArg natDegree h2
  rw [natDegree_comp, hd, mul_one, natDegree_zero] at h3
  rw [eq_C_of_natDegree_eq_zero h3] at h2 ⊢
  simpa using h2

section chars

variable {𝕜 Ω : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field Ω] [Algebra 𝕜 Ω]

omit [IsAlgClosed 𝕜] in
/-- A generic point of a curve is a smooth point, and the curve is not tangent there to the line
where the first coordinate is constant. -/
lemma IsCurve.smooth {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a b : Ω}
    (ha : a ∉ acl 𝕜 (∅ : Set Ω)) (h : ev (algebraMap 𝕜 Ω) a b f = 0) :
    ev (algebraMap 𝕜 Ω) a b (derivative f) ≠ 0 := by
  classical
  intro h1
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 Ω) a) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt ha p hp
  have hd := dvd_of_common_root _ hinj hf.irr (by rw [hf.degB]; exact hf.pos.ne') h h1
  have h0 : derivative f ≠ 0 := by
    intro h0
    have := derivative_eq_zero.mp h0
    rw [hf.degB] at this; exact hf.pos.ne' this
  exact h0 (eq_zero_of_dvd_of_natDegree_lt hd (natDegree_derivative_lt (by
    rw [hf.degB]; exact hf.pos.ne')))

omit [IsAlgClosed 𝕜] in
/-- Above a generic first coordinate there is a second site when the degree is at least two. -/
lemma IsCurve.other_root [IsAlgClosed Ω] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    {a b : Ω} (ha : a ∉ acl 𝕜 (∅ : Set Ω)) (h : ev (algebraMap 𝕜 Ω) a b f = 0) :
    ∃ c, c ≠ b ∧ ev (algebraMap 𝕜 Ω) a c f = 0 := by
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 Ω) a) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt ha p hp
  set g := f.map (eval₂RingHom (algebraMap 𝕜 Ω) a) with hg
  have hgd : g.natDegree = e := by rw [hg, natDegree_map_eq_of_injective hinj, hf.degB]
  have hgb : g.IsRoot b := by rw [IsRoot, hg, eval_map]; exact h
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hgb
  have hg0 : g ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hgd; omega
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
  have hqd : q.natDegree = e - 1 := by
    have := hgd
    rw [hq, natDegree_mul (X_sub_C_ne_zero b) hq0, natDegree_X_sub_C] at this; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by
    rw [degree_eq_natDegree hq0, hqd]; norm_cast; omega)
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    have hsm := hf.smooth ha h
    apply hsm
    rw [ev, ← eval_map, ← derivative_map, ← hg, hq]
    simp [hc.eq_zero]
  · rw [ev, ← eval_map, ← hg, hq, eval_mul, hc.eq_zero, mul_zero]

end chars

/-- The quadratic equation for a center at unit distance from two sites. -/
lemma center_quadratic {R : Type*} [CommRing R] [IsDomain R] {z w a b a' b' : R}
    (h : (z - a) * (w - b) = 1) (h' : (z - a') * (w - b') = 1) :
    (b' - b) * (z - a) ^ 2 - (a' - a) * (b' - b) * (z - a) + (a' - a) = 0 := by
  linear_combination (z - a') * h - (z - a) * h'

lemma snd_ne {R : Type*} [CommRing R] [IsDomain R] {z w a b a' b' : R}
    (h : (z - a) * (w - b) = 1) (h' : (z - a') * (w - b') = 1) (ha : a ≠ a') : b ≠ b' := by
  rintro rfl
  have h1 : w - b ≠ 0 := right_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
  apply ha
  have := mul_right_cancel₀ h1 (h.trans h'.symm)
  exact sub_right_injective this

variable {𝕜 Ω : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field Ω] [Algebra 𝕜 Ω]
  [IsAlgClosed Ω]

omit [CharZero 𝕜] [IsAlgClosed Ω] in
/-- Two different sites at unit distance from a generic center are independent. -/
lemma IsCurve.pair_generic {f f' : 𝕜[X][X]} {e e' : ℕ} (hf : IsCurve f e) (hf' : IsCurve f' e')
    {z w a b a' b' : Ω}
    (hz : z ∉ acl 𝕜 (∅ : Set Ω)) (hw : w ∉ acl 𝕜 {z})
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1)
    (h' : ev (algebraMap 𝕜 Ω) a' b' f' = 0) (hs' : (z - a') * (w - b') = 1) (hne : a ≠ a') :
    a' ∉ acl 𝕜 {a} := by
  intro h1
  have hb := hf.mem_acl h
  have hb' : b' ∈ acl 𝕜 {a} := acl_le (Set.singleton_subset_iff.mpr h1) (hf'.mem_acl h')
  have hq := center_quadratic hs hs'
  have hbb := snd_ne hs hs' hne
  refine (hf.sheet_generic hz hw h hs).2 ?_
  have ma := mem_acl_self (𝕜 := 𝕜) a
  have hX : z - a ∈ acl 𝕜 {a} := by
    refine mem_acl_of_root (C (b' - b) * X ^ 2 + C (-((a' - a) * (b' - b))) * X + C (a' - a))
      ?_ (fun i => ?_) ?_
    · intro h0
      have := congrArg (fun p => coeff p 2) h0
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
      norm_num at this
      exact hbb (sub_eq_zero.mp this).symm
    · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      refine add_mem (add_mem (mul_mem (sub_mem hb' hb) ?_) (mul_mem ?_ ?_)) ?_
      · split_ifs; exacts [one_mem _, zero_mem _]
      · exact neg_mem (mul_mem (sub_mem h1 ma) (sub_mem hb' hb))
      · split_ifs; exacts [one_mem _, zero_mem _]
      · split_ifs; exacts [sub_mem h1 ma, zero_mem _]
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hq
  have := add_mem hX ma
  rwa [sub_add_cancel] at this

/-- The center is not a rational function of two different sites on a curve of degree at least two:
over the field generated by the sites it satisfies an irreducible quadratic equation. -/
lemma IsCurve.center_not_rational {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    {z w a b a' b' : Ω} (hp : IsPlane 𝕜 z w)
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1)
    (h' : ev (algebraMap 𝕜 Ω) a' b' f = 0) (hs' : (z - a') * (w - b') = 1) (hne : a ≠ a') :
    z - a ∉ adjoin (acl 𝕜 {a}) {a', b'} := by
  intro hmem
  have ha := (hf.sheet_generic hp.fst hp.snd h hs).1
  have ha' := hf.pair_generic hf hp.fst hp.snd h hs h' hs' hne
  let K := acl 𝕜 {a}
  let A : K := ⟨a, mem_acl_self a⟩
  let B' : K := ⟨b, hf.mem_acl h⟩
  have hAB : ev (algebraMap 𝕜 K) A B' f = 0 := by
    apply (algebraMap K Ω).injective; rw [map_ev, map_zero]; exact h
  have hA : A ∉ acl 𝕜 (∅ : Set K) := by
    rw [not_mem_empty_iff]
    intro r hr
    exact not_mem_empty_iff.mp ha r (congrArg Subtype.val hr)
  obtain ⟨β₀, hβne, hβ⟩ := hf.other_root he hA hAB
  -- lift the other site to a family of sites
  let θ : 𝕜[X] →+* PowerSeries K :=
    eval₂RingHom ((PowerSeries.C).comp (algebraMap 𝕜 K)) (PowerSeries.C A + PowerSeries.C 1 * PowerSeries.X)
  have hθ : (PowerSeries.constantCoeff).comp θ = eval₂RingHom (algebraMap 𝕜 K) A := by
    ext r <;> simp [θ]
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 K) A) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt hA p hp
  have hlc : θ f.leadingCoeff ≠ 0 := by
    intro h0
    have : eval₂RingHom (algebraMap 𝕜 K) A f.leadingCoeff = 0 := by
      rw [← hθ, RingHom.comp_apply, h0, map_zero]
    exact leadingCoeff_ne_zero.mpr hf.irr.ne_zero (hinj (by rw [this, map_zero]))
  obtain ⟨β, hβr, hβc⟩ := exists_root_lift (f.map θ) (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit ((PowerSeries.constantCoeff.comp θ) f.leadingCoeff)
    rw [hθ, isUnit_iff_ne_zero]
    exact fun h0 => leadingCoeff_ne_zero.mpr hf.irr.ne_zero (hinj (by rw [h0, map_zero]))) β₀
    (by rw [Polynomial.map_map, hθ, eval_map]; exact hβ)
    (by rw [Polynomial.map_map, hθ, derivative_map, eval_map]; exact hf.smooth hA hβ)
  -- embed into the closure of the field of Laurent series
  let L := FractionRing (PowerSeries K)
  let N := AlgebraicClosure L
  let j : PowerSeries K →+* N := (algebraMap L N).comp (algebraMap (PowerSeries K) L)
  have hj : Function.Injective j :=
    (algebraMap L N).injective.comp (IsFractionRing.injective (PowerSeries K) L)
  have hirr := irreducible_bmap (algebraMap 𝕜 K) hf.irr
  have hdeg : (bmap (algebraMap 𝕜 K) f).natDegree = e := by
    rw [bmap, natDegree_map_eq_of_injective (Polynomial.map_injective _ (algebraMap 𝕜 K).injective),
      hf.degB]
  obtain ⟨Θ, t1, t2, t3⟩ := exists_hom (algebraMap K Ω) (j.comp PowerSeries.C) hirr
    (by rw [hdeg]; omega) (x := a') (b := b')
    (x' := j (PowerSeries.C A + PowerSeries.C 1 * PowerSeries.X)) (b' := j β)
    (hp.change ha ha').gen
    (by
      intro p hp0
      rw [← hom_eval₂] at hp0
      exact transc_linear A 1 one_ne_zero p (hj (by rw [hp0, map_zero])))
    ((ev_bmap _ _ _ _ _).trans h')
    (by
      refine (ev_bmap _ _ _ _ _).trans ?_
      rw [RingHom.comp_assoc, ← map_ev]
      have : ev (PowerSeries.C.comp (algebraMap 𝕜 K)) (PowerSeries.C A + PowerSeries.C 1 * PowerSeries.X)
          β f = 0 := by rw [eval_map] at hβr; exact hβr
      rw [this, map_zero])
  have t4 : ∀ r : K, Θ r = j (PowerSeries.C r) := fun r => congrArg (fun g : K →+* N => g r) t1
  have hrange : ∀ ω ∈ adjoin K {a', b'}, ∃ y : L, algebraMap L N y = Θ ω := by
    intro ω hω
    induction hω using adjoin_induction with
    | mem t ht =>
      rcases ht with rfl | rfl
      · exact ⟨_, t2.symm⟩
      · exact ⟨_, t3.symm⟩
    | algebraMap r => exact ⟨_, (t4 r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
    | inv x _ hx => obtain ⟨u, hu⟩ := hx; exact ⟨u⁻¹, by rw [map_inv₀, map_inv₀, hu]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
      exact ⟨u * v, by rw [map_mul, map_mul, hu, hv]⟩
  obtain ⟨y, hy⟩ := hrange _ hmem
  have hq := congrArg Θ (center_quadratic hs hs')
  have hta : Θ a = j (PowerSeries.C A) := t4 A
  have htb : Θ b = j (PowerSeries.C B') := t4 B'
  rw [map_sub, hta] at hy
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, t2, t3, hta, htb] at hq
  let u : PowerSeries K := β - PowerSeries.C B'
  have hu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [u, map_sub, hβc, PowerSeries.constantCoeff_C]
    exact sub_ne_zero.mpr hβne
  have hL : algebraMap (PowerSeries K) L u * y ^ 2
      - algebraMap (PowerSeries K) L (PowerSeries.X * u) * y
      + algebraMap (PowerSeries K) L PowerSeries.X = 0 := by
    apply (algebraMap L N).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, hy, u]
    have hjj : ∀ t, algebraMap L N (algebraMap (PowerSeries K) L t) = j t := fun _ => rfl
    have hj1 : j (PowerSeries.C 1) = 1 := by rw [map_one, map_one]
    simp only [hjj]
    rw [hj1] at hq
    linear_combination hq
  obtain ⟨v, hv⟩ := hu
  have hint : IsIntegral (PowerSeries K) y := by
    refine ⟨X ^ 2 + (C (-PowerSeries.X) * X
      + C (((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * PowerSeries.X)), ?_, ?_⟩
    · exact monic_X_pow_add (lt_of_le_of_lt (degree_linear_le) (by norm_num))
    · have hvi : algebraMap (PowerSeries K) L ((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)
          * algebraMap (PowerSeries K) L u = 1 := by
        rw [← map_mul, ← hv, Units.inv_mul, map_one]
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_neg, eval₂_neg, map_mul] at hL ⊢
      linear_combination algebraMap (PowerSeries K) L ((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * hL
        - (y ^ 2 - algebraMap (PowerSeries K) L PowerSeries.X * y) * hvi
  obtain ⟨Y, hY⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hYq : u * Y ^ 2 - PowerSeries.X * u * Y + PowerSeries.X = 0 := by
    apply IsFractionRing.injective (PowerSeries K) L
    rw [← hY] at hL
    simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using hL
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    simp only [u, map_sub, hβc, PowerSeries.constantCoeff_C]
    exact sub_ne_zero.mpr hβne
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    have := congrArg PowerSeries.constantCoeff hYq
    simpa [hu0] using this
  obtain ⟨Y1, hY1⟩ := PowerSeries.X_dvd_iff.mpr hY0
  have h5 : (PowerSeries.X : PowerSeries K) * (PowerSeries.X * (u * Y1 ^ 2 - u * Y1) + 1) = 0 := by
    rw [hY1] at hYq; linear_combination hYq
  have h6 := (mul_eq_zero.mp h5).resolve_left PowerSeries.X_ne_zero
  have := congrArg PowerSeries.constantCoeff h6
  simp at this

/-- The two centers at unit distance from a pair of sites are exchanged by an embedding. -/
lemma IsCurve.swap_center {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    {z w a b a' b' : Ω} (hp : IsPlane 𝕜 z w)
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1)
    (h' : ev (algebraMap 𝕜 Ω) a' b' f = 0) (hs' : (z - a') * (w - b') = 1) (hne : a ≠ a') :
    ∃ σ : Ω →ₐ[𝕜] Ω, σ a = a ∧ σ b = b ∧ σ a' = a' ∧ σ b' = b' ∧ σ (z - a) = a' - z := by
  have hnr := hf.center_not_rational he hp h hs h' hs' hne
  have ha := (hf.sheet_generic hp.fst hp.snd h hs).1
  have ha' := hf.pair_generic hf hp.fst hp.snd h hs h' hs' hne
  let K := acl 𝕜 {a}
  let E := adjoin K {a', b'}
  have hg := (hp.change ha ha').gen
  let a1 : E := ⟨a', subset_adjoin _ _ (by simp)⟩
  let b1 : E := ⟨b', subset_adjoin _ _ (by simp)⟩
  let a0 : E := algebraMap K E ⟨a, mem_acl_self a⟩
  let b0 : E := algebraMap K E ⟨b, hf.mem_acl h⟩
  have halg : Algebra.IsAlgebraic E Ω := by
    refine ⟨fun ω => ?_⟩
    obtain ⟨P, hP, hPω⟩ := hg.alg ω
    have hc : (algebraMap E Ω).comp (eval₂RingHom (algebraMap K E) a1)
        = eval₂RingHom (algebraMap K Ω) a' := by
      ext r
      · simp
      · simp; rfl
    have hinj : Function.Injective (eval₂RingHom (algebraMap K E) a1) := by
      have : Function.Injective ((algebraMap E Ω).comp (eval₂RingHom (algebraMap K E) a1)) := by
        rw [hc]; exact (injective_iff_map_eq_zero _).mpr fun p hp => hg.transc p hp
      exact Function.Injective.of_comp (f := algebraMap E Ω) this
    refine ⟨P.map (eval₂RingHom (algebraMap K E) a1), (Polynomial.map_ne_zero_iff hinj).mpr hP, ?_⟩
    rw [aeval_def, eval₂_map, hc]; exact hPω
  have hb : b ≠ b' := snd_ne hs hs' hne
  have hd : b1 - b0 ≠ 0 := by
    intro h0
    exact hb (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
  let g : E[X] := X ^ 2 + (C (-(a1 - a0)) * X + C ((a1 - a0) / (b1 - b0)))
  have hgm : g.Monic := monic_X_pow_add (lt_of_le_of_lt degree_linear_le (by norm_num))
  have hgd : g.natDegree = 2 := natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact lt_of_le_of_lt degree_linear_le (by norm_num))
  have hd' : b' - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hgz : aeval (z - a) g = 0 := by
    have hq := center_quadratic hs hs'
    simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change (z - a) ^ 2 + (-(a' - a) * (z - a) + (a' - a) / (b' - b)) = 0
    field_simp
    linear_combination hq
  have hgz' : aeval (a' - z) g = 0 := by
    have hq := center_quadratic hs hs'
    simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change (a' - z) ^ 2 + (-(a' - a) * (a' - z) + (a' - a) / (b' - b)) = 0
    field_simp
    linear_combination hq
  have hroots : ∀ y : E, ¬ g.IsRoot y := by
    intro y hy
    have h1 : aeval (y : Ω) g = 0 := by
      change aeval (algebraMap E Ω y) g = 0
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hy.eq_zero, map_zero]
    have h2 : ((y : Ω) - (z - a)) * ((y : Ω) - (a' - z)) = 0 := by
      simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at h1 hgz
      change (y : Ω) ^ 2 + (-(a' - a) * y + (a' - a) / (b' - b)) = 0 at h1
      change (z - a) ^ 2 + (-(a' - a) * (z - a) + (a' - a) / (b' - b)) = 0 at hgz
      linear_combination h1 - hgz
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hnr (by rw [← sub_eq_zero.mp h3]; exact y.2)
    · apply hnr
      have h4 : z - a = (a' - a) - y := by linear_combination h3
      rw [h4]
      exact sub_mem (sub_mem a1.2 a0.2) y.2
  have hgi : Irreducible g := by
    rw [hgm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    exact fun y hy => hroots y (isRoot_of_mem_roots hy)
  have hconj : IsConjRoot E (a' - z) (z - a) := by
    rw [IsConjRoot, ← minpoly.eq_of_irreducible_of_monic hgi hgz hgm,
      ← minpoly.eq_of_irreducible_of_monic hgi hgz' hgm]
  have hN : IsAlgClosure E Ω := ⟨inferInstance, halg⟩
  have hnorm : Normal E Ω := IsAlgClosure.normal E Ω
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hconj
  refine ⟨((σ : Ω →ₐ[E] Ω).restrictScalars K).restrictScalars 𝕜, ?_, ?_, ?_, ?_, hσ⟩
  · exact σ.commutes a0
  · exact σ.commutes b0
  · exact σ.commutes a1
  · exact σ.commutes b1

/-- Embeddings fixing a generic center act transitively on ordered pairs of different sites on a
curve of degree at least two. -/
theorem IsCurve.move_pair {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    {z w a b a' b' c d c' d' : Ω} (hp : IsPlane 𝕜 z w)
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1)
    (h' : ev (algebraMap 𝕜 Ω) a' b' f = 0) (hs' : (z - a') * (w - b') = 1) (hne : a ≠ a')
    (k : ev (algebraMap 𝕜 Ω) c d f = 0) (ks : (z - c) * (w - d) = 1)
    (k' : ev (algebraMap 𝕜 Ω) c' d' f = 0) (ks' : (z - c') * (w - d') = 1) (kne : c ≠ c') :
    ∃ Φ : Ω →ₐ[𝕜] Ω, Φ a = c ∧ Φ a' = c' ∧ Φ z = z ∧ Φ w = w := by
  have ha := (hf.sheet_generic hp.fst hp.snd h hs).1
  have ha' := hf.pair_generic hf hp.fst hp.snd h hs h' hs' hne
  have hc := (hf.sheet_generic hp.fst hp.snd k ks).1
  have hc' := hf.pair_generic hf hp.fst hp.snd k ks k' ks' kne
  obtain ⟨φ, h1, h2, h3, h4⟩ := hf.move_closure ha h hc k
  have hirr := irreducible_bmap (algebraMap 𝕜 (acl 𝕜 {a})) hf.irr
  have hdeg : (bmap (algebraMap 𝕜 (acl 𝕜 {a})) f).natDegree = e := by
    rw [bmap, natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (algebraMap 𝕜 (acl 𝕜 {a})).injective), hf.degB]
  obtain ⟨Φ, k1, k2, k3⟩ := exists_hom (algebraMap (acl 𝕜 {a}) Ω) φ hirr
    (by rw [hdeg]; omega) (x := a') (b := b') (x' := c') (b' := d') (hp.change ha ha').gen
    (transc_of_not_mem φ h4 hc') ((ev_bmap _ _ _ _ _).trans h')
    ((ev_bmap _ _ _ _ _).trans (by rw [h1]; exact k'))
  have k5 : ∀ r : acl 𝕜 {a}, Φ r = φ r := fun r => congrArg (fun g : acl 𝕜 {a} →+* Ω => g r) k1
  have ka : Φ a = c := (k5 ⟨a, mem_acl_self a⟩).trans h2
  have kb : Φ b = d := (k5 ⟨b, hf.mem_acl h⟩).trans h3
  let Φ' : Ω →ₐ[𝕜] Ω := ⟨Φ, fun r =>
    (k5 (algebraMap 𝕜 _ r)).trans (congrArg (fun g : 𝕜 →+* Ω => g r) h1)⟩
  have hdne : d' - d ≠ 0 := sub_ne_zero.mpr (snd_ne ks ks' kne).symm
  have hq := congrArg Φ (center_quadratic hs hs')
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, ka, kb, k2, k3] at hq
  have hq' := center_quadratic ks ks'
  have hprod : (Φ z - z) * (Φ z - (c + c' - z)) = 0 := by
    apply mul_left_cancel₀ hdne
    linear_combination hq - hq'
  have hwz : ∀ Ψ : Ω →ₐ[𝕜] Ω, Ψ a = c → Ψ b = d → Ψ z = z → Ψ w = w := by
    intro Ψ p1 p2 p3
    have h6 := congrArg Ψ (center_snd hs)
    rw [map_add, map_inv₀, map_sub, p1, p2, p3] at h6
    exact h6.trans (center_snd ks).symm
  rcases mul_eq_zero.mp hprod with h5 | h5
  · have hz : Φ' z = z := sub_eq_zero.mp h5
    exact ⟨Φ', ka, k2, hz, hwz Φ' ka kb hz⟩
  · obtain ⟨σ, s1, s2, s3, s4, s5⟩ := hf.swap_center he hp k ks k' ks' kne
    have hz : σ.comp Φ' z = z := by
      change σ (Φ z) = z
      rw [sub_eq_zero.mp h5]
      rw [map_sub, s1] at s5
      rw [map_sub, map_add, s1, s3]
      linear_combination -s5
    have pa : σ.comp Φ' a = c := by change σ (Φ a) = c; rw [ka, s1]
    have pb : σ.comp Φ' b = d := by change σ (Φ b) = d; rw [kb, s2]
    exact ⟨σ.comp Φ', pa, by change σ (Φ a') = c'; rw [k2, s3], hz, hwz _ pa pb hz⟩

end Erdos104UnitCircles
