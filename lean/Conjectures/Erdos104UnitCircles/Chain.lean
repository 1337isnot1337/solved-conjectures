import Conjectures.Erdos104UnitCircles.Key

/-!
# Choosing a tangential center

Starting at a generic point of a curve of degree at least two, one walks along the normal line in
steps of length two and stops at the last point that lies on one of the three curves.
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 k : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field k] [Algebra 𝕜 k]
  {δ : Derivation 𝕜 k k}

omit [CharZero 𝕜] in
/-- A generic point of a curve of degree at least two satisfies no bilinear equation with constant
coefficients. -/
lemma IsCurve.no_bilinear {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e) {a b : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) (h : ev (algebraMap 𝕜 k) a b f = 0) {s₁ s₂ s₃ s₄ : k}
    (h₁ : s₁ ∈ acl 𝕜 (∅ : Set k)) (h₂ : s₂ ∈ acl 𝕜 (∅ : Set k)) (h₃ : s₃ ∈ acl 𝕜 (∅ : Set k))
    (h₄ : s₄ ∈ acl 𝕜 (∅ : Set k)) (h0 : s₁ * (a * b) + s₂ * a + s₃ * b + s₄ = 0) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  classical
  obtain ⟨r₁, rfl⟩ := exists_of_mem_acl_empty h₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_acl_empty h₂
  obtain ⟨r₃, rfl⟩ := exists_of_mem_acl_empty h₃
  obtain ⟨r₄, rfl⟩ := exists_of_mem_acl_empty h₄
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 k) a) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt ha p hp
  let g : 𝕜[X][X] := C (C r₁ * X + C r₃) * X + C (C r₂ * X + C r₄)
  have hg : ev (algebraMap 𝕜 k) a b g = 0 := by
    simp only [g, ev, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom]
    linear_combination h0
  have h1 := dvd_of_common_root _ hinj hf.irr (by rw [hf.degB]; exact hf.pos.ne') h hg
  have h2 : g = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt h1 (lt_of_le_of_lt natDegree_linear_le ?_)
    rw [hf.degB]; exact he
  have c : ∀ i j, (g.coeff i).coeff j = 0 := fun i j => by rw [h2, coeff_zero, coeff_zero]
  have c11 := c 1 1
  have c10 := c 1 0
  have c01 := c 0 1
  have c00 := c 0 0
  simp only [g, coeff_add, coeff_C_mul, coeff_X_one, coeff_X_zero, coeff_C_zero, coeff_C_succ,
    mul_one, mul_zero, add_zero, zero_add] at c11 c10 c01 c00
  simp [c11, c10, c01, c00]

omit [CharZero 𝕜] in
/-- Every generic first coordinate belongs to a point of the curve. -/
lemma IsCurve.exists_above [IsAlgClosed k] {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) :
    ∃ b, ev (algebraMap 𝕜 k) a b f = 0 ∧ b ∉ acl 𝕜 (∅ : Set k) := by
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 k) a) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt ha p hp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (f.map (eval₂RingHom (algebraMap 𝕜 k) a)) (by
    rw [degree_map_eq_of_injective hinj, degree_eq_natDegree hf.irr.ne_zero, hf.degB]
    exact_mod_cast hf.pos.ne')
  have hb' : ev (algebraMap 𝕜 k) a b f = 0 := by rw [ev, ← eval_map]; exact hb
  exact ⟨b, hb', fun h => ha (acl_le (Set.singleton_subset_iff.mpr h) (hf.mem_acl' hb'))⟩

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- A unit normal exists at every nonconstant point. -/
lemma exists_normal [IsAlgClosed k] (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) {a b : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) (hb : b ∉ acl 𝕜 (∅ : Set k)) :
    ∃ α β : k, α * β = 1 ∧ α * δ b + β * δ a = 0 := by
  have ha' : δ a ≠ 0 := fun h => ha ((hδ _).mp h)
  have hb' : δ b ≠ 0 := fun h => hb ((hδ _).mp h)
  obtain ⟨α, hα⟩ := IsAlgClosed.isSquare (-δ a / δ b)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [mul_zero, div_eq_zero_iff, neg_eq_zero] at hα
    exact hα.elim ha' hb'
  refine ⟨α, α⁻¹, mul_inv_cancel₀ hα0, ?_⟩
  have h1 : α * α * δ b = - δ a := by rw [← hα, div_mul_cancel₀ _ hb']
  field_simp
  linear_combination h1

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- Moving along the normal line keeps the tangent direction. -/
lemma normal_shift {a b α β x : k} (hu : α * β = 1) (ht : α * δ b + β * δ a = 0) (hx : δ x = 0) :
    α * δ (b + x * β) + β * δ (a + x * α) = 0 := by
  have h := congrArg δ hu
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at h
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hx]
  linear_combination ht + x * h

omit [CharZero 𝕜] in
/-- On a curve of degree at least two no point of the normal line at constant distance is
constant. -/
lemma IsCurve.shift_moving {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) {a b α β x : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) (h : ev (algebraMap 𝕜 k) a b f = 0)
    (hu : α * β = 1) (ht : α * δ b + β * δ a = 0) (hx : δ x = 0) : δ (a + x * α) ≠ 0 := by
  intro h0
  have h1 := normal_shift hu ht hx
  rw [h0, mul_zero, add_zero] at h1
  have hα : α ≠ 0 := left_ne_zero_of_mul (by rw [hu]; exact one_ne_zero)
  have h2 := (hδ _).mp h0
  have h3 := (hδ _).mp ((mul_eq_zero.mp h1).resolve_left hα)
  have hx' := (hδ _).mp hx
  have := (hf.no_bilinear he ha h (s₁ := 1) (s₂ := -(b + x * β)) (s₃ := -(a + x * α))
    (s₄ := (a + x * α) * (b + x * β) - x ^ 2) (one_mem _) (neg_mem h3) (neg_mem h2)
    (sub_mem (mul_mem h2 h3) (pow_mem hx' 2)) (by linear_combination x ^ 2 * hu)).1
  exact one_ne_zero this

omit [IsAlgClosed 𝕜] in
/-- A normal line meets each curve in finitely many points. -/
lemma IsCurve.line_finite {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) {a b α β : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) (hu : α * β = 1) (ht : α * δ b + β * δ a = 0) :
    {x : k | ev (algebraMap 𝕜 k) (a + x * α) (b + x * β) f = 0}.Finite := by
  classical
  let g : k[X] := ev (algebraMap 𝕜 k[X]) (C a + X * C α) (C b + X * C β) f
  have hg : ∀ x, g.eval x = ev (algebraMap 𝕜 k) (a + x * α) (b + x * β) f := by
    intro x
    have h := map_ev (algebraMap 𝕜 k[X]) (evalRingHom x) (C a + X * C α) (C b + X * C β) f
    have h1 : (evalRingHom x).comp (algebraMap 𝕜 k[X]) = algebraMap 𝕜 k := by
      ext r; simp [Polynomial.algebraMap_apply]
    rw [h1] at h
    simpa only [coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X] using h
  have hg0 : g ≠ 0 := by
    intro h0
    have hc : CharZero k := charZero_of_injective_algebraMap (algebraMap 𝕜 k).injective
    set A : PowerSeries k := PowerSeries.C a + PowerSeries.X * PowerSeries.C α
    set B : PowerSeries k := PowerSeries.C b + PowerSeries.X * PowerSeries.C β
    have h1 : ev (algebraMap 𝕜 (PowerSeries k)) A B f = 0 := by
      have h := map_ev (algebraMap 𝕜 k[X]) (Polynomial.coeToPowerSeries.ringHom)
        (C a + X * C α) (C b + X * C β) f
      have h2 : (Polynomial.coeToPowerSeries.ringHom (R := k)).comp (algebraMap 𝕜 k[X])
          = algebraMap 𝕜 (PowerSeries k) := by
        ext1 r
        rw [RingHom.comp_apply, Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply]
        simp
      have h3 : ev (algebraMap 𝕜 k[X]) (C a + X * C α) (C b + X * C β) f = 0 := h0
      rw [h2, h3, map_zero] at h
      rw [h]; congr 1
      · simp only [A, map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_C, Polynomial.coe_X]
      · simp only [B, map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_C, Polynomial.coe_X]
    have h2 := congrArg (coefD δ) h1
    have h3 := congrArg (derX 𝕜) h1
    rw [der_ev, map_zero] at h2 h3
    simp only [A, B, map_add, Derivation.leibniz, coefD_C, coefD_X, derX_C, derX_X, smul_eq_mul, mul_zero,
      zero_add, add_zero, mul_one] at h2 h3
    set p := ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C b + PowerSeries.X * PowerSeries.C β)
      (PowerSeries.C a + PowerSeries.X * PowerSeries.C α) (derivative (Bivariate.swap f))
    set q := ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C a + PowerSeries.X * PowerSeries.C α)
      (PowerSeries.C b + PowerSeries.X * PowerSeries.C β) (derivative f) with hq
    have hβ : β ≠ 0 := right_ne_zero_of_mul (by rw [hu]; exact one_ne_zero)
    have hδa : δ a ≠ 0 := fun h => ha ((hδ _).mp h)
    have h4 : q * (PowerSeries.C α * (PowerSeries.C (δ b) + PowerSeries.X * PowerSeries.C (δ β))
        - PowerSeries.C β * (PowerSeries.C (δ a) + PowerSeries.X * PowerSeries.C (δ α))) = 0 := by
      linear_combination PowerSeries.C α * h2
        - (PowerSeries.C (δ a) + PowerSeries.X * PowerSeries.C (δ α)) * h3
    have h5 : q = 0 := by
      refine (mul_eq_zero.mp h4).resolve_right fun h6 => ?_
      have h7 := congrArg PowerSeries.constantCoeff h6
      simp at h7
      have h8 : 2 * (β * δ a) = 0 := by linear_combination ht - h7
      simp [hβ, hδa] at h8
    have hce : ∀ g : 𝕜[X][X], PowerSeries.constantCoeff (ev (algebraMap 𝕜 (PowerSeries k)) A B g)
        = ev (algebraMap 𝕜 k) a b g := by
      intro g
      have := map_ev_alg (constHom 𝕜 k) A B g
      change _ = ev (algebraMap 𝕜 k) (PowerSeries.constantCoeff A) (PowerSeries.constantCoeff B) g at this
      have a1 : PowerSeries.constantCoeff A = a := by simp [A]
      have b1 : PowerSeries.constantCoeff B = b := by simp [B]
      rw [a1, b1] at this
      exact this
    apply hf.smooth ha
    · rw [← hce, h1, map_zero]
    · rw [← hce]; exact (congrArg PowerSeries.constantCoeff h5).trans (map_zero _)
  refine (g.roots.toFinset.finite_toSet).subset fun x hx => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0, IsRoot, hg]
  exact hx

omit [CharZero 𝕜] in
/-- A curve of degree one in each isotropic coordinate that is normal to the line through a generic
point of a curve of higher degree cannot occur at constant distance. -/
lemma IsCurve.degree_two_of_normal {f g : 𝕜[X][X]} {e e' : ℕ} (hf : IsCurve f e) (he : 2 ≤ e)
    (hg : IsCurve g e')
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) {a b α β x : k}
    (ha : a ∉ acl 𝕜 (∅ : Set k)) (h : ev (algebraMap 𝕜 k) a b f = 0)
    (hu : α * β = 1) (ht : α * δ b + β * δ a = 0) (hx : δ x = 0)
    (h' : ev (algebraMap 𝕜 k) (a + x * α) (b + x * β) g = 0) : 2 ≤ e' := by
  by_contra hlt
  have he' : e' = 1 := by have := hg.pos; omega
  have hα : α ≠ 0 := left_ne_zero_of_mul (by rw [hu]; exact one_ne_zero)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (by rw [hu]; exact one_ne_zero)
  -- coefficients
  let m : ℕ → ℕ → k := fun i l => algebraMap 𝕜 k ((g.coeff l).coeff i)
  have mc : ∀ i l, m i l ∈ acl 𝕜 (∅ : Set k) := fun i l => algebraMap_mem_acl _ _
  have hgB : g = C (g.coeff 1) * X + C (g.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (by rw [hg.degB, he'])
  have hgA : ∀ l, g.coeff l = C ((g.coeff l).coeff 1) * X + C ((g.coeff l).coeff 0) := by
    intro l
    refine eq_X_add_C_of_natDegree_le_one (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
    have h0 : (Bivariate.swap g).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hg.degA, he']; exact hi)
    rw [← coeff_coeff_swap g i l, h0, coeff_zero]
  have hgform : g = C (C ((g.coeff 1).coeff 1) * X + C ((g.coeff 1).coeff 0)) * X
      + C (C ((g.coeff 0).coeff 1) * X + C ((g.coeff 0).coeff 0)) := by
    rw [← hgA, ← hgA]; exact hgB
  have hev : ∀ u v : k, ev (algebraMap 𝕜 k) u v g
      = m 1 1 * (u * v) + m 1 0 * u + m 0 1 * v + m 0 0 := by
    intro u v
    rw [hgform]
    simp only [ev, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom]
    simp only [m]
    ring
  rw [hev] at h'
  have h1 := congrArg δ h'
  have hm : ∀ i l, δ (m i l) = 0 := fun i l => (hδ _).mpr (mc i l)
  have hmov := hf.shift_moving he hδ ha h hu ht hx
  have hn := normal_shift (a := a) (b := b) hu ht hx
  set a' := a + x * α with ha'
  set b' := b + x * β with hb'
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, hm, mul_zero, add_zero] at h1
  have h2 : α * (m 1 1 * b' + m 1 0) = β * (m 1 1 * a' + m 0 1) := by
    have : δ a' * (α * (m 1 1 * b' + m 1 0) - β * (m 1 1 * a' + m 0 1)) = 0 := by
      linear_combination α * h1 - (m 1 1 * a' + m 0 1) * hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hmov)
  have hx' := (hδ _).mp hx
  have hconst : ∀ y : k, y ^ 2 ∈ acl 𝕜 (∅ : Set k) → y ∈ acl 𝕜 (∅ : Set k) := by
    intro y hy
    refine mem_acl_of_root (X ^ 2 - C (y ^ 2)) (X_pow_sub_C_ne_zero (by norm_num) _) (fun i => ?_) (by simp)
    rw [coeff_sub, coeff_X_pow, coeff_C]
    refine sub_mem ?_ ?_
    · split_ifs; exacts [one_mem _, zero_mem _]
    · split_ifs; exacts [hy, zero_mem _]
  have hg0 := hg.irr.ne_zero
  by_cases h11 : m 1 1 = 0
  · rw [h11] at h2 h'
    have h3 : m 1 0 * α ^ 2 = m 0 1 := by linear_combination α * h2 + m 0 1 * hu
    have h10 : m 1 0 ≠ 0 := by
      intro h10
      rw [h10, zero_mul] at h3
      have h00 : m 0 0 = 0 := by rw [h10, ← h3] at h'; linear_combination h'
      apply hg0
      have z : ∀ i l, m i l = 0 → (g.coeff l).coeff i = 0 := fun i l h =>
        (map_eq_zero _).mp h
      rw [hgform, z 1 1 h11, z 0 1 h3.symm, z 1 0 h10, z 0 0 h00]; simp
    have hαc : α ∈ acl 𝕜 (∅ : Set k) := by
      apply hconst
      have : α ^ 2 = m 0 1 / m 1 0 := by rw [← h3]; field_simp
      rw [this]; exact div_mem (mc _ _) (mc _ _)
    have hβc : β ∈ acl 𝕜 (∅ : Set k) := by
      rw [← inv_eq_of_mul_eq_one_right hu]; exact inv_mem hαc
    have h4 := (hf.no_bilinear he ha h (s₁ := 0) (s₂ := m 1 0) (s₃ := m 0 1)
      (s₄ := m 1 0 * (x * α) + m 0 1 * (x * β) + m 0 0) (zero_mem _) (mc _ _) (mc _ _)
      (add_mem (add_mem (mul_mem (mc _ _) (mul_mem hx' hαc)) (mul_mem (mc _ _) (mul_mem hx' hβc)))
        (mc _ _)) (by rw [ha', hb'] at h'; linear_combination h')).2.1
    exact h10 h4
  · have hρ : β * (m 1 1 * a' + m 0 1) ∈ acl 𝕜 (∅ : Set k) := by
      apply hconst
      have : (β * (m 1 1 * a' + m 0 1)) ^ 2 = m 1 0 * m 0 1 - m 1 1 * m 0 0 := by
        linear_combination -(β * (m 1 1 * a' + m 0 1)) * h2
          + (m 1 1 * b' + m 1 0) * (m 1 1 * a' + m 0 1) * hu + m 1 1 * h'
      rw [this]; exact sub_mem (mul_mem (mc _ _) (mc _ _)) (mul_mem (mc _ _) (mc _ _))
    set ρ := β * (m 1 1 * a' + m 0 1) with hρd
    have e1 : m 1 1 * a' + m 0 1 = ρ * α := by rw [hρd]; linear_combination -(m 1 1 * a' + m 0 1) * hu
    have e2 : m 1 1 * b' + m 1 0 = ρ * β := by
      linear_combination β * h2 - (m 1 1 * b' + m 1 0) * hu
    have e3 : m 1 1 * a + m 0 1 = (ρ - m 1 1 * x) * α := by rw [ha'] at e1; linear_combination e1
    have e4 : m 1 1 * b + m 1 0 = (ρ - m 1 1 * x) * β := by rw [hb'] at e2; linear_combination e2
    have h4 := (hf.no_bilinear he ha h (s₁ := m 1 1 * m 1 1) (s₂ := m 1 1 * m 1 0) (s₃ := m 1 1 * m 0 1)
      (s₄ := m 0 1 * m 1 0 - (ρ - m 1 1 * x) ^ 2) (mul_mem (mc _ _) (mc _ _))
      (mul_mem (mc _ _) (mc _ _)) (mul_mem (mc _ _) (mc _ _))
      (sub_mem (mul_mem (mc _ _) (mc _ _)) (pow_mem (sub_mem hρ (mul_mem (mc _ _) hx')) 2))
      (by
        linear_combination (m 1 1 * b + m 1 0) * e3 + (ρ - m 1 1 * x) * α * e4
          + (ρ - m 1 1 * x) ^ 2 * hu)).1
    exact h11 (mul_self_eq_zero.mp h4)

/-- A tangential center exists for three curves when one of them has degree at least two. -/
theorem exists_tangency [IsAlgClosed k] {f : Fin 3 → 𝕜[X][X]} {e : Fin 3 → ℕ}
    (hf : ∀ i, IsCurve (f i) (e i))
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (hne : ∃ x, δ x ≠ 0) {i₁ : Fin 3} (he : 2 ≤ e i₁) :
    ∃ i₀, 2 ≤ e i₀ ∧ ∃ a b α β : k, Tangency δ a b α β ∧ ev (algebraMap 𝕜 k) a b (f i₀) = 0 ∧
      ∀ i, ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) (f i) ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  have ha' : a ∉ acl 𝕜 (∅ : Set k) := fun h => ha ((hδ _).mpr h)
  obtain ⟨b, hab, hb⟩ := (hf i₁).exists_above ha'
  obtain ⟨α, β, hu, ht⟩ := exists_normal hδ ha' hb
  have hch : CharZero k := charZero_of_injective_algebraMap (algebraMap 𝕜 k).injective
  let S : Set ℕ := {n | ∃ i, ev (algebraMap 𝕜 k) (a + (2 * n : ℕ) * α) (b + (2 * n : ℕ) * β) (f i) = 0}
  have hS : S.Finite := by
    have h1 : S = ⋃ i, (fun n : ℕ => ((2 * n : ℕ) : k)) ⁻¹'
        {x : k | ev (algebraMap 𝕜 k) (a + x * α) (b + x * β) (f i) = 0} := by
      ext n; simp [S]
    rw [h1]
    refine Set.finite_iUnion fun i => ((hf i).line_finite hδ ha' hu ht).preimage ?_
    intro n _ n' _ h
    have : 2 * n = 2 * n' := Nat.cast_injective (R := k) h
    omega
  have h0 : (0 : ℕ) ∈ S := ⟨i₁, by simpa using hab⟩
  obtain ⟨n, hn, hmax⟩ := hS.exists_maximal ⟨0, h0⟩
  obtain ⟨i₀, hi₀⟩ := hn
  have hc : ∀ n : ℕ, δ (n : k) = 0 := fun n => by
    have := δ.map_algebraMap (n : 𝕜); rwa [map_natCast] at this
  refine ⟨i₀, (hf i₁).degree_two_of_normal he (hf i₀) hδ ha' hab hu ht (hc _) hi₀,
    _, _, α, β, ⟨hu, normal_shift hu ht (hc (2 * n)), (hf i₁).shift_moving he hδ ha' hab hu ht (hc _), ?_⟩,
    hi₀, fun i hi => ?_⟩
  · have := (hf i₁).shift_moving he hδ ha' hab hu ht (hc (2 * n + 1))
    convert this using 2
    push_cast; ring
  · have h2 : n + 1 ∈ S := by
      refine ⟨i, ?_⟩
      convert hi using 2 <;> push_cast <;> ring
    have := hmax h2 (Nat.le_succ n)
    omega

end Erdos104UnitCircles
