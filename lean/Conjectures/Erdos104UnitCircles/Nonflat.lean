import Conjectures.Erdos104UnitCircles.Surface

/-!
# Relations between sites on three curves are not locally additive
-/

open Polynomial

namespace Erdos104UnitCircles

section forms

variable {𝕜 : Type*} [Field 𝕜]

/-- The circle `(a - c) * (b - c') = K` in isotropic coordinates. -/
noncomputable def circ (c c' K : 𝕜) : 𝕜[X][X] := C (X - C c) * (X - C (C c')) - C (C K)

/-- The line `s * a + s' * b + r = 0` in isotropic coordinates. -/
noncomputable def lin (s s' r : 𝕜) : 𝕜[X][X] := C (C s') * X + C (C s * X + C r)

variable {L : Type*} [CommRing L] [Algebra 𝕜 L]

lemma ev_circ (c c' K : 𝕜) (x y : L) : ev (algebraMap 𝕜 L) x y (circ c c' K)
    = (x - algebraMap 𝕜 L c) * (y - algebraMap 𝕜 L c') - algebraMap 𝕜 L K := by
  simp only [circ, ev, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom, eval₂_sub]

lemma ev_lin (s s' r : 𝕜) (x y : L) : ev (algebraMap 𝕜 L) x y (lin s s' r)
    = algebraMap 𝕜 L s * x + algebraMap 𝕜 L s' * y + algebraMap 𝕜 L r := by
  simp only [lin, ev, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom, eval₂_add]
  ring

end forms

lemma IsCurve.dvd_of_generic {𝕜 : Type*} [Field 𝕜] {f g : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    {L : Type*} [Field L] [Algebra 𝕜 L] {x y : L} (hx : x ∉ acl 𝕜 (∅ : Set L))
    (h : ev (algebraMap 𝕜 L) x y f = 0) (h' : ev (algebraMap 𝕜 L) x y g = 0) : f ∣ g := by
  classical
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 L) x) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt hx p hp
  exact dvd_of_common_root _ hinj hf.irr (by rw [hf.degB]; exact hf.pos.ne') h h'

/-- Among three lines and circles, the curve `f i₀` occurs once, and the parallel curve at distance
two on one of its sides is none of the three. -/
def FreeSide {𝕜 : Type*} [Field 𝕜] (f : Fin 3 → 𝕜[X][X]) (i₀ : Fin 3) : Prop :=
  (∀ i, i ≠ i₀ → ¬ Associated (f i) (f i₀)) ∧
  ((∃ c c' r : 𝕜, r ≠ 0 ∧ r + 1 ≠ 0 ∧ r + 2 ≠ 0 ∧ circ c c' (r ^ 2) ∣ f i₀ ∧
      ∀ i, ¬ f i ∣ circ c c' ((r + 2) ^ 2)) ∨
    ∃ s s' r α : 𝕜, s ≠ 0 ∧ s' ≠ 0 ∧ s * α ^ 2 = s' ∧ lin s s' r ∣ f i₀ ∧
      ∀ i, ¬ f i ∣ lin s s' (r - 4 * s * α))

section choice

variable {𝕜 k : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field k] [IsAlgClosed k] [Algebra 𝕜 k]
  {δ : Derivation 𝕜 k k}

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed k] in
/-- A tangential center exists for three lines and circles with a free side. -/
lemma FreeSide.exists_tangency {f : Fin 3 → 𝕜[X][X]} {e : Fin 3 → ℕ} (hf : ∀ i, IsCurve (f i) (e i))
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (hne : ∃ x, δ x ≠ 0) {i₀ : Fin 3}
    (h : FreeSide f i₀) :
    ∃ a b α β : k, Tangency δ a b α β ∧ ev (algebraMap 𝕜 k) a b (f i₀) = 0 ∧
      (∀ i, ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) (f i) ≠ 0) ∧
      ∀ i, i ≠ i₀ → ev (algebraMap 𝕜 k) a b (f i) ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (map_zero δ)
  obtain ⟨hsing, hform⟩ := h
  have hinj := (algebraMap 𝕜 k).injective
  have hn : ∀ r : 𝕜, r ≠ 0 → algebraMap 𝕜 k r ≠ 0 := fun r hr => by simpa using hr
  have hc : ∀ r : 𝕜, δ (algebraMap 𝕜 k r) = 0 := δ.map_algebraMap
  rcases hform with ⟨c, c', r, h1, h2, h3, h4, h5⟩ | ⟨s, s', r, α, h1, h2, h3, h4, h5⟩
  · have hmov : ∀ t : 𝕜, t ≠ 0 → algebraMap 𝕜 k c + algebraMap 𝕜 k t * x ∉ acl 𝕜 (∅ : Set k) := by
      intro t ht h0
      have h6 := (hδ _).mpr h0
      rw [map_add, Derivation.leibniz, hc, hc, smul_eq_mul, smul_zero, add_zero, zero_add] at h6
      exact mul_ne_zero (hn t ht) hx h6
    have hd : x * δ x⁻¹ + x⁻¹ * δ x = 0 := by
      have := congrArg δ (mul_inv_cancel₀ hx0)
      rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at this
    have hpt : ∀ t : 𝕜, ev (algebraMap 𝕜 k) (algebraMap 𝕜 k c + algebraMap 𝕜 k t * x)
        (algebraMap 𝕜 k c' + algebraMap 𝕜 k t * x⁻¹) (circ c c' (t ^ 2)) = 0 := by
      intro t
      rw [ev_circ, map_pow]
      linear_combination (algebraMap 𝕜 k t) ^ 2 * mul_inv_cancel₀ hx0
    have h6 := ev_dvd h4 (hpt r)
    refine ⟨algebraMap 𝕜 k c + algebraMap 𝕜 k r * x, algebraMap 𝕜 k c' + algebraMap 𝕜 k r * x⁻¹, x, x⁻¹,
      ⟨mul_inv_cancel₀ hx0, ?_, fun h0 => hmov r h1 ((hδ _).mp h0), fun h0 => hmov (r + 1) h2 ((hδ _).mp ?_)⟩,
      h6, fun i hi => ?_, fun i hi h0 => hsing i hi ((hf i).same (hf i₀) (hmov r h1) h0 h6)⟩
    · simp only [map_add, Derivation.leibniz, hc, smul_eq_mul]
      linear_combination (algebraMap 𝕜 k r) * hd
    · rw [← h0]; congr 1; rw [map_add, map_one]; ring
    · have e1 : algebraMap 𝕜 k c + algebraMap 𝕜 k r * x + 2 * x
          = algebraMap 𝕜 k c + algebraMap 𝕜 k (r + 2) * x := by rw [map_add, map_ofNat]; ring
      have e2 : algebraMap 𝕜 k c' + algebraMap 𝕜 k r * x⁻¹ + 2 * x⁻¹
          = algebraMap 𝕜 k c' + algebraMap 𝕜 k (r + 2) * x⁻¹ := by rw [map_add, map_ofNat]; ring
      rw [e1, e2] at hi
      exact h5 i ((hf i).dvd_of_generic (hmov _ h3) hi (hpt _))
  · have hα : α ≠ 0 := by rintro rfl; apply h2; rw [← h3]; ring
    have hα' := hn α hα
    have hs' := hn s' h2
    have hxc : ∀ t : 𝕜, x + algebraMap 𝕜 k t ∉ acl 𝕜 (∅ : Set k) := by
      intro t h0
      have h6 := (hδ _).mpr h0
      rw [map_add, hc, add_zero] at h6
      exact hx h6
    have hx' : x ∉ acl 𝕜 (∅ : Set k) := fun h0 => hx ((hδ _).mpr h0)
    have h3' : algebraMap 𝕜 k s * (algebraMap 𝕜 k α) ^ 2 = algebraMap 𝕜 k s' := by
      rw [← map_pow, ← map_mul, h3]
    set y : k := -(algebraMap 𝕜 k s * x + algebraMap 𝕜 k r) / algebraMap 𝕜 k s' with hy
    have hys : algebraMap 𝕜 k s' * y = -(algebraMap 𝕜 k s * x + algebraMap 𝕜 k r) := by
      rw [hy]; field_simp
    have hdy : algebraMap 𝕜 k s' * δ y = - (algebraMap 𝕜 k s * δ x) := by
      have := congrArg δ hys
      simp only [map_add, map_neg, Derivation.leibniz, hc, smul_eq_mul] at this
      linear_combination this
    have h6 : ev (algebraMap 𝕜 k) x y (f i₀) = 0 := by
      refine ev_dvd h4 ?_
      rw [ev_lin]; linear_combination hys
    refine ⟨x, y, algebraMap 𝕜 k α, (algebraMap 𝕜 k α)⁻¹,
      ⟨mul_inv_cancel₀ hα', ?_, hx, by rw [map_add, hc, add_zero]; exact hx⟩, h6, fun i hi => ?_,
      fun i hi h0 => hsing i hi ((hf i).same (hf i₀) hx' h0 h6)⟩
    · apply mul_left_cancel₀ hs'
      linear_combination (algebraMap 𝕜 k α) * hdy - (algebraMap 𝕜 k α)⁻¹ * δ x * h3'
        + algebraMap 𝕜 k s * algebraMap 𝕜 k α * δ x * mul_inv_cancel₀ hα'
    · refine h5 i ((hf i).dvd_of_generic ?_ hi ?_)
      · have := hxc (2 * α)
        rwa [map_mul, map_ofNat] at this
      · rw [ev_lin]
        simp only [map_sub, map_mul, map_ofNat]
        linear_combination hys - 2 * (algebraMap 𝕜 k α)⁻¹ * h3'
          + 2 * algebraMap 𝕜 k s * algebraMap 𝕜 k α * mul_inv_cancel₀ hα'

end choice

/-- Renaming the variables preserves local additivity. -/
lemma LocalAddition.rename {F : MvPolynomial (Fin 3) ℂ} (h : LocalAddition F) (σ : Equiv.Perm (Fin 3)) :
    LocalAddition (MvPolynomial.rename σ F) := by
  obtain ⟨B, hB, hloc⟩ := h
  refine ⟨MvPolynomial.rename σ B, ?_, fun v hv hvB => ?_⟩
  · intro hdvd
    apply hB
    have := map_dvd (MvPolynomial.rename σ.symm) hdvd
    simpa [MvPolynomial.rename_rename] using this
  · rw [MvPolynomial.eval_rename] at hv hvB
    obtain ⟨E, φ, ψ, h1, h2⟩ := hloc _ hv hvB
    refine ⟨fun i => E (σ.symm i), fun i => φ (σ.symm i), fun i => ψ (σ.symm i), fun i => ?_, fun x hx => ?_⟩
    · have := h1 (σ.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
    · rw [MvPolynomial.eval_rename, h2 (x ∘ σ) (fun i => by simpa using hx (σ i))]
      have h3 : φ 0 ((x ∘ σ) 0) + φ 1 ((x ∘ σ) 1) + φ 2 ((x ∘ σ) 2)
          = φ (σ.symm 0) (x 0) + φ (σ.symm 1) (x 1) + φ (σ.symm 2) (x 2) := by
        have h4 := Equiv.sum_comp σ (fun i => φ (σ.symm i) (x i))
        simpa only [Fin.sum_univ_three, Equiv.symm_apply_apply, Function.comp_apply] using h4
      rw [h3]

/-- A site on a curve is algebraic over a nonconstant center at unit distance. -/
lemma IsCurve.site_mem_acl {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω] {z w x y : Ω}
    (hnc : z ∉ acl 𝕜 (∅ : Set Ω) ∨ w ∉ acl 𝕜 (∅ : Set Ω)) (hs : (z - x) * (w - y) = 1)
    (h : ev (algebraMap 𝕜 Ω) x y f = 0) : x ∈ acl 𝕜 {z, w} := by
  let S := acl 𝕜 ({z, w} : Set Ω)
  let z₁ : S := ⟨z, subset_acl _ (by simp)⟩
  let w₁ : S := ⟨w, subset_acl _ (by simp)⟩
  have hmap : (sheetPoly f z₁ w₁).map (algebraMap S Ω) = sheetPoly f z w :=
    sheetPoly_map (IsScalarTower.toAlgHom 𝕜 S Ω) f z₁ w₁
  refine mem_acl_of_root (sheetPoly f z w) ?_ (fun l => ?_) ?_
  · rcases hnc with h | h
    · intro h0
      have h1 := eval_sheetPoly_center f z w
      rw [h0, eval_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h2
      · exact leadingCoeff_ne_zero.mpr hf.irr.ne_zero (transc_pt h _ h2)
    · exact (hf.sheetPoly_natDegree h).2
  · rw [← hmap, coeff_map]; exact ((sheetPoly f z₁ w₁).coeff l).2
  · rw [eval_sheetPoly f hs, h, mul_zero]

/-- Sites whose linear coordinates are pairwise independent are generic and differ in both
isotropic coordinates. -/
lemma sites_generic {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] {f : Fin 3 → 𝕜[X][X]} {e : Fin 3 → ℕ}
    (hf : ∀ i, IsCurve (f i) (e i)) {lam mu : 𝕜} {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω]
    {t p q : Fin 3 → Ω} (hpair : ∀ i i', i ≠ i' → t i ∉ acl 𝕜 {t i'})
    (hpq : ∀ i, lam • p i + mu • q i = t i ∧ ev (algebraMap 𝕜 Ω) (p i) (q i) (f i) = 0) :
    (∀ (S : Set Ω) i, p i ∈ acl 𝕜 S → t i ∈ acl 𝕜 S) ∧ (∀ i, p i ∉ acl 𝕜 (∅ : Set Ω)) ∧
      (∀ i i', i ≠ i' → p i ≠ p i') ∧ ∀ i i', i ≠ i' → q i ≠ q i' := by
  have ht0 : ∀ i, t i ∉ acl 𝕜 (∅ : Set Ω) := by
    intro i h
    obtain ⟨i', hi', -⟩ := exists_third i i
    exact hpair i i' hi'.symm (acl_le (Set.empty_subset _) h)
  have hlinear : ∀ (S : Set Ω) i, p i ∈ acl 𝕜 S → t i ∈ acl 𝕜 S := by
    intro S i h
    have hq : q i ∈ acl 𝕜 S := acl_le (Set.singleton_subset_iff.mpr h) ((hf i).mem_acl (hpq i).2)
    rw [← (hpq i).1]
    exact add_mem ((acl 𝕜 S).smul_mem h) ((acl 𝕜 S).smul_mem hq)
  refine ⟨hlinear, fun i h => ht0 i (hlinear _ i h), ?_, ?_⟩
  · intro i i' hne h
    have h1 := exchange_one (hlinear {p i'} i' (mem_acl_self _)) (ht0 i')
    exact hpair i i' hne (acl_le (Set.singleton_subset_iff.mpr h1)
      (hlinear {p i'} i (by rw [h]; exact mem_acl_self _)))
  · intro i i' hne h
    have h1 := exchange_one (hlinear {q i'} i' ((hf i').mem_acl' (hpq i').2)) (ht0 i')
    exact hpair i i' hne (acl_le (Set.singleton_subset_iff.mpr h1)
      (hlinear {q i'} i (by rw [← h]; exact (hf i).mem_acl' (hpq i).2)))

/-- An irreducible relation in three linear coordinates of sites that lie on three curves and have a
common center is not locally additive, unless the three curves are the same unit circle, or they
are lines and circles without a free side. -/
theorem not_localAddition {f : Fin 3 → ℂ[X][X]} {e : Fin 3 → ℕ} (hf : ∀ i, IsCurve (f i) (e i))
    (hcirc : ¬ ∃ z w : ℂ, ∀ i, f i ∣ circ z w 1)
    (hlin : (∀ i, e i = 1) → ∃ i₀, FreeSide f i₀) (lam mu : ℂ)
    {F : MvPolynomial (Fin 3) ℂ} (hF : Irreducible F) (hd : ∀ i, MvPolynomial.pderiv i F ≠ 0)
    (hsite : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] (t : Fin 3 → Ω),
      MvPolynomial.aeval t F = 0 → ∃ p q : Fin 3 → Ω,
        (∀ i, lam • p i + mu • q i = t i ∧ ev (algebraMap ℂ Ω) (p i) (q i) (f i) = 0) ∧
        ((∀ i i', i ≠ i' → p i ≠ p i' ∧ q i ≠ q i') → ∃ z w, ∀ i, (z - p i) * (w - q i) = 1)) :
    ¬ LocalAddition F := by
  intro hadd
  obtain ⟨Ω, _, _, _, t, hker, hpair, hpl⟩ := exists_generic_point hF hd
  obtain ⟨p, q, hpq, hcen⟩ := hsite Ω t ((hker F).mpr dvd_rfl)
  obtain ⟨hlinear, hp0, hpne, hqne⟩ := sites_generic hf hpair hpq
  obtain ⟨z, w, hzw⟩ := hcen fun i i' hne => ⟨hpne i i' hne, hqne i i' hne⟩
  -- the center is generic
  have hnc : z ∉ acl ℂ (∅ : Set Ω) ∨ w ∉ acl ℂ (∅ : Set Ω) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z', rfl⟩ := exists_of_mem_acl_empty hcon.1
    obtain ⟨w', rfl⟩ := exists_of_mem_acl_empty hcon.2
    refine hcirc ⟨z', w', fun i => (hf i).dvd_of_generic (hp0 i) (hpq i).2 ?_⟩
    rw [ev_circ, map_one]
    linear_combination hzw i
  have hmem : ∀ i, p i ∈ acl ℂ {z, w} := fun i => (hf i).site_mem_acl hnc (hzw i) (hpq i).2
  have htzw : ∀ i, t i ∈ acl ℂ {z, w} := fun i => hlinear _ i (hmem i)
  have hz : z ∉ acl ℂ (∅ : Set Ω) := by
    intro h
    have h1 : acl ℂ ({z, w} : Set Ω) ≤ acl ℂ {w} := acl_le (by
      intro s hs
      rcases hs with rfl | rfl
      · exact acl_le (Set.empty_subset _) h
      · exact mem_acl_self _)
    exact not_both_mem hpl.fst hpl.snd ⟨h1 (htzw 0), h1 (htzw 1)⟩
  have hw : w ∉ acl ℂ {z} := by
    intro h
    have h1 : acl ℂ ({z, w} : Set Ω) ≤ acl ℂ {z} := acl_le (by
      intro s hs
      rcases hs with rfl | rfl
      · exact mem_acl_self _
      · exact h)
    exact not_both_mem hpl.fst hpl.snd ⟨h1 (htzw 0), h1 (htzw 1)⟩
  have hplane := hpl.change hz hw
  -- choose the tangential center
  obtain ⟨k, _, _, _, δ, hδ, hδne⟩ := exists_diff_field ℂ
  obtain ⟨i₀, a, b, α, β, T, hcur, hout, hdich⟩ : ∃ i₀, ∃ a b α β : k, Tangency δ a b α β ∧
      ev (algebraMap ℂ k) a b (f i₀) = 0 ∧
      (∀ i, ev (algebraMap ℂ k) (a + 2 * α) (b + 2 * β) (f i) ≠ 0) ∧
      (2 ≤ e i₀ ∨ ∀ i, i ≠ i₀ → ev (algebraMap ℂ k) a b (f i) ≠ 0) := by
    by_cases he : ∀ i, e i = 1
    · obtain ⟨i₀, h⟩ := hlin he
      obtain ⟨a, b, α, β, h1, h2, h3, h4⟩ := h.exists_tangency hf hδ hδne
      exact ⟨i₀, a, b, α, β, h1, h2, h3, Or.inr h4⟩
    · push Not at he
      obtain ⟨i₁, hi₁⟩ := he
      obtain ⟨i₀, h0, a, b, α, β, h1, h2, h3⟩ := exists_tangency hf hδ hδne (i₁ := i₁)
        (by have := (hf i₁).pos; omega)
      exact ⟨i₀, a, b, α, β, h1, h2, h3, Or.inl h0⟩
  -- reorder the curves so that the chosen one is the last
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 i₀
  have hσ : σ 2 = i₀ := Equiv.swap_apply_left _ _
  have hσσ : ∀ i, σ (σ i) = i := fun i => Equiv.swap_apply_self _ _ i
  have hF' : Irreducible (MvPolynomial.rename σ F) :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℂ σ)).mpr hF
  have hae : ∀ G : MvPolynomial (Fin 3) ℂ, MvPolynomial.aeval (fun i => lam • p (σ i) + mu • q (σ i)) (MvPolynomial.rename σ G)
      = MvPolynomial.aeval t G := by
    intro G
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext i
    simp only [Function.comp_apply, hσσ]
    exact (hpq i).1
  have hpd : ∀ i, MvPolynomial.pderiv i (MvPolynomial.rename σ F)
      = MvPolynomial.rename σ (MvPolynomial.pderiv (σ i) F) := by
    intro i
    have := MvPolynomial.pderiv_rename (f := σ) σ.injective (σ i) F
    rwa [hσσ] at this
  have hd' : ∀ i, MvPolynomial.pderiv i (MvPolynomial.rename σ F) ≠ 0 := by
    intro i
    rw [hpd]
    exact (map_ne_zero_iff _ (MvPolynomial.rename_injective σ σ.injective)).mpr (hd _)
  refine not_flat_of_sites (f := fun i => f (σ i)) (e := fun i => e (σ i)) (fun i => hf _) hδ T
    (by rw [hσ]; exact hcur) (fun i => hout _) ?_ hplane (p := fun i => p (σ i)) (q := fun i => q (σ i))
    (fun i => (hpq _).2) (fun i => hzw _) (fun i i' hne => hpne _ _ (fun h => hne (σ.injective h)))
    lam mu (MvPolynomial.rename σ F) ?_ ?_ ?_ ((hadd.rename σ).dvd hF' hd')
  · rcases hdich with h | h
    · left; rw [hσ]; exact h
    · right
      intro i hi
      exact h _ (fun h0 => hi (σ.injective (h0.trans hσ.symm)))
  · rw [hae]; exact (hker F).mpr dvd_rfl
  · intro i
    rw [hpd, hae]
    exact fun h => not_dvd_pderiv _ F (hd _) ((hker _).mp h)
  · intro i i' hne
    rw [(hpq _).1, (hpq _).1]
    exact hpair _ _ (fun h => hne (σ.injective h))

end Erdos104UnitCircles
