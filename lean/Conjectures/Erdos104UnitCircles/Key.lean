import Conjectures.Erdos104UnitCircles.Arrange

/-!
# The local obstruction on a family of site triples
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 k : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field k] [Algebra 𝕜 k]

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma alg_linear {L M : Type*} [CommRing L] [Algebra 𝕜 L] [CommRing M] [Algebra 𝕜 M]
    (Ψ : L →ₐ[𝕜] M) (lam mu : 𝕜) (x y : L) :
    Ψ (lam • x + mu • y) = lam • Ψ x + mu • Ψ y := by
  rw [map_add, map_smul, map_smul]

omit [CharZero 𝕜] in
/-- A linear coordinate that is not constant at one generic point of a curve is not constant at
any other generic point. -/
lemma IsCurve.linear_generic {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {L M : Type*} [Field L]
    [Algebra 𝕜 L] [Field M] [Algebra 𝕜 M] (lam mu : 𝕜) {x y : L} {x' y' : M}
    (hx : x ∉ acl 𝕜 (∅ : Set L))
    (h : ev (algebraMap 𝕜 L) x y f = 0) (h' : ev (algebraMap 𝕜 M) x' y' f = 0)
    (ht : lam • x' + mu • y' ∉ acl 𝕜 (∅ : Set M)) : lam • x + mu • y ∉ acl 𝕜 (∅ : Set L) := by
  classical
  intro h0
  obtain ⟨c, hc⟩ := exists_of_mem_acl_empty h0
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 L) x) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt hx p hp
  let g : 𝕜[X][X] := C (C lam * X - C c) + C (C mu) * X
  have hg : ev (algebraMap 𝕜 L) x y g = lam • x + mu • y - algebraMap 𝕜 L c := by
    simp only [g, ev, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom, eval₂_sub,
      Algebra.smul_def]
    ring
  have hg' : ev (algebraMap 𝕜 M) x' y' g = lam • x' + mu • y' - algebraMap 𝕜 M c := by
    simp only [g, ev, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom, eval₂_sub,
      Algebra.smul_def]
    ring
  have h1 : ev (algebraMap 𝕜 L) x y g = 0 := by rw [hg, hc, sub_self]
  have h2 := ev_dvd (dvd_of_common_root _ hinj hf.irr (by rw [hf.degB]; exact hf.pos.ne') h h1) h'
  rw [hg', sub_eq_zero] at h2
  exact ht (by rw [h2]; exact algebraMap_mem_acl _ c)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- Homomorphisms of fields preserve algebraic dependence. -/
lemma map_mem_acl {L M : Type*} [Field L] [Algebra 𝕜 L] [Field M] [Algebra 𝕜 M] (Ψ : L →ₐ[𝕜] M)
    {x y u : L} (h : u ∈ acl 𝕜 {x, y}) : Ψ u ∈ acl 𝕜 {Ψ x, Ψ y} := by
  have h1 : ∀ t ∈ IntermediateField.adjoin 𝕜 ({x, y} : Set L), Ψ t ∈ acl 𝕜 {Ψ x, Ψ y} := by
    intro t ht
    induction ht using IntermediateField.adjoin_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact subset_acl _ (by simp)
      · exact subset_acl _ (by simp)
    | algebraMap r => rw [AlgHom.commutes]; exact algebraMap_mem_acl _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨p, hp, hpu⟩ := mem_acl.mp h
  let g : IntermediateField.adjoin 𝕜 ({x, y} : Set L) →+* M :=
    (Ψ : L →+* M).comp (algebraMap _ L)
  refine mem_acl_of_root (p.map g) ((Polynomial.map_ne_zero_iff g.injective).mpr hp) (fun i => ?_) ?_
  · rw [coeff_map]; exact h1 _ (p.coeff i).2
  · have h2 := congrArg (Ψ : L →+* M) hpu
    rw [aeval_def, hom_eval₂, map_zero] at h2
    rw [eval_map]; exact h2

/-- A polynomial relation between linear coordinates of three sites with a common center is not
locally additive, when a suitable tangential center exists. -/
theorem not_flat_of_sites [IsAlgClosed k] {δ : Derivation 𝕜 k k} {a b α β : k}
    {f : Fin 3 → 𝕜[X][X]} {e : Fin 3 → ℕ} (hf : ∀ i, IsCurve (f i) (e i))
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β)
    (hcur : ev (algebraMap 𝕜 k) a b (f 2) = 0)
    (hout : ∀ i, ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) (f i) ≠ 0)
    (hdich : 2 ≤ e 2 ∨ ∀ i, i ≠ 2 → ev (algebraMap 𝕜 k) a b (f i) ≠ 0)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω] {z w : Ω} (hp : IsPlane 𝕜 z w)
    {p q : Fin 3 → Ω} (hmem : ∀ i, ev (algebraMap 𝕜 Ω) (p i) (q i) (f i) = 0)
    (hs : ∀ i, (z - p i) * (w - q i) = 1) (hne : ∀ i i', i ≠ i' → p i ≠ p i')
    (lam mu : 𝕜) (F : MvPolynomial (Fin 3) 𝕜)
    (hF : MvPolynomial.aeval (fun i => lam • p i + mu • q i) F = 0)
    (hg : ∀ i, MvPolynomial.aeval (fun i => lam • p i + mu • q i) (MvPolynomial.pderiv i F) ≠ 0)
    (ht : ∀ i i', i ≠ i' → lam • p i + mu • q i ∉ acl 𝕜 {lam • p i' + mu • q i'}) :
    ¬ F ∣ flatPoly F := by
  let L := FractionRing (PowerSeries k)
  let N := AlgebraicClosure L
  let j : PowerSeries k →ₐ[𝕜] N := IsScalarTower.toAlgHom 𝕜 (PowerSeries k) N
  have hj : Function.Injective j := by
    have : Function.Injective ((algebraMap L N).comp (algebraMap (PowerSeries k) L)) :=
      (algebraMap L N).injective.comp (IsFractionRing.injective (PowerSeries k) L)
    intro x y hxy
    exact this (by
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]; exact hxy)
  obtain ⟨d1, hd1⟩ := exists_derivation 𝕜 (PowerSeries k) L (k := N)
    ((Algebra.linearMap (PowerSeries k) N).compDer (coefD δ))
  obtain ⟨e1, he1⟩ := exists_derivation 𝕜 (PowerSeries k) L (k := N)
    ((Algebra.linearMap (PowerSeries k) N).compDer (derX 𝕜))
  have hd1' : ∀ u, d1 (j u) = j (coefD δ u) := hd1
  have he1' : ∀ u, e1 (j u) = j (derX 𝕜 u) := he1
  have ha : a ∉ acl 𝕜 (∅ : Set k) := fun h => T.moving ((hδ _).mpr h)
  have ha' : j (PowerSeries.C a) ∉ acl 𝕜 (∅ : Set N) := by
    intro h
    have h1 := der_acl d1 (S := ∅) (fun s hs => hs.elim) h
    rw [hd1', coefD_C, map_eq_zero_iff j hj, ← map_zero (PowerSeries.C (R := k))] at h1
    exact T.moving (PowerSeries.C_injective h1)
  have hz' : j (cenZ a α) ∉ acl 𝕜 {j (PowerSeries.C a)} := by
    intro h
    have h1 := der_acl e1 (by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs, he1', derX_C, map_zero]) h
    rw [he1', (der_cenZ (δ := δ) a α).2, map_eq_zero_iff j hj,
      ← map_zero (PowerSeries.C (R := k))] at h1
    exact T.ne_zero (PowerSeries.C_injective h1)
  obtain ⟨Θ, t1, t2, t3, t4⟩ := exists_arrangement hf hδ T hcur hout hdich j hj ha' hz' hp
    (fun i => ⟨q i, hmem i, hs i⟩) hne
  obtain ⟨A, B, hA, hAp⟩ : ∃ A B : Fin 3 → PowerSeries k,
      (∀ i, i ≠ 2 → GoodSite (f i) a b α β (A i) (B i)) ∧ ∀ i, i ≠ 2 → j (A i) = Θ (p i) := by
    choose! A B h1 h2 using t4
    exact ⟨A, B, h1, h2⟩
  have hBq : ∀ i, i ≠ 2 → j (B i) = Θ (q i) := by
    intro i hi
    have h1 : (Θ z - Θ (p i)) * (Θ w - j (B i)) = 1 := by
      rw [t1, t2, ← hAp i hi, ← map_sub, ← map_sub, ← map_mul, (hA i hi).dist, map_one]
    have h2 : (Θ z - Θ (p i)) * (Θ w - Θ (q i)) = 1 := by
      rw [← map_sub, ← map_sub, ← map_mul, hs, map_one]
    have h3 : Θ z - Θ (p i) ≠ 0 := left_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
    exact sub_right_injective (mul_left_cancel₀ h3 (h1.trans h2.symm))
  have hq2 : j (PowerSeries.C b) = Θ (q 2) := by
    have h1 : (Θ z - Θ (p 2)) * (Θ w - Θ (q 2)) = 1 := by
      rw [← map_sub, ← map_sub, ← map_mul, hs, map_one]
    have h3 : (PowerSeries.C α : PowerSeries k) * PowerSeries.C β = 1 := by
      rw [← map_mul, T.unit, map_one]
    have h4 : (cenZ a α - PowerSeries.C a) * (cenW b β - PowerSeries.C b) = 1 := by
      rw [cenZ, cenW]
      linear_combination (1 + PowerSeries.X) * (1 + PowerSeries.X : PowerSeries k)⁻¹ * h3
        + one_add_X_mul_inv (k := k)
    have h2 : (Θ z - Θ (p 2)) * (Θ w - j (PowerSeries.C b)) = 1 := by
      rw [t1, t2, t3, ← map_sub, ← map_sub, ← map_mul, h4, map_one]
    have h5 : Θ z - Θ (p 2) ≠ 0 := left_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
    exact sub_right_injective (mul_left_cancel₀ h5 (h2.trans h1.symm))
  -- the coordinates as power series
  let t : Fin 3 → PowerSeries k := fun i =>
    if i = 2 then PowerSeries.C (lam • a + mu • b) else lam • A i + mu • B i
  let c : k →ₐ[𝕜] PowerSeries k := ⟨PowerSeries.C, fun r => (PowerSeries.algebraMap_apply).symm⟩
  have hc : ∀ x, c x = PowerSeries.C x := fun _ => rfl
  have htΘ : ∀ i, j (t i) = Θ (lam • p i + mu • q i) := by
    intro i
    by_cases hi : i = 2
    · subst hi
      simp only [t, ite_true]
      rw [← hc, alg_linear, alg_linear, alg_linear, hc, hc, t3, hq2]
    · simp only [t, ite_eq_right hi]
      rw [alg_linear, alg_linear, hAp i hi, hBq i hi]
  have hae : ∀ G : MvPolynomial (Fin 3) 𝕜,
      j (MvPolynomial.aeval t G) = Θ (MvPolynomial.aeval (fun i => lam • p i + mu • q i) G) := by
    intro G
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i; exact htΘ i
  have hconst : ∀ i, lam • p i + mu • q i ∉ acl 𝕜 (∅ : Set Ω) := by
    intro i h
    obtain ⟨i', hi'⟩ : ∃ i' : Fin 3, i ≠ i' := ⟨i + 1, by fin_cases i <;> decide⟩
    exact ht i i' hi' (acl_le (Set.empty_subset _) h)
  -- derivatives at the tangential center
  have hpe : ∀ i, i ≠ 2 → ∀ (D : PowerSeries k →ₗ[𝕜] PowerSeries k),
      PowerSeries.constantCoeff (D (t i)) = lam • PowerSeries.constantCoeff (D (A i))
        + mu • PowerSeries.constantCoeff (D (B i)) := by
    intro i hi D
    simp only [t, ite_eq_right hi]
    rw [map_add, map_smul, map_smul]
    exact alg_linear (constHom 𝕜 k) lam mu _ _
  have hδl : ∀ x y : k, δ (lam • x + mu • y) = lam • δ x + mu • δ y := by
    intro x y; rw [map_add, Derivation.map_smul, Derivation.map_smul]
  have hce : ∀ (A B : PowerSeries k) (f : 𝕜[X][X]),
      PowerSeries.constantCoeff (ev (algebraMap 𝕜 (PowerSeries k)) A B f)
        = ev (algebraMap 𝕜 k) (PowerSeries.constantCoeff A) (PowerSeries.constantCoeff B) f :=
    fun A B f => map_ev_alg (constHom 𝕜 k) A B f
  have hd : ∀ i, i ≠ 2 → PowerSeries.constantCoeff (coefD δ (t i)) ≠ 0 := by
    intro i hi
    have h1 := hpe i hi (coefD δ : PowerSeries k →ₗ[𝕜] PowerSeries k)
    change PowerSeries.constantCoeff (coefD δ (t i)) = lam • PowerSeries.constantCoeff (coefD δ (A i))
        + mu • PowerSeries.constantCoeff (coefD δ (B i)) at h1
    rw [h1, constantCoeff_coefD, constantCoeff_coefD, ← hδl]
    intro h2
    have h3 : ev (algebraMap 𝕜 k) (PowerSeries.constantCoeff (A i)) (PowerSeries.constantCoeff (B i)) (f i) = 0 := by
      rw [← hce, (hA i hi).mem, map_zero]
    have h4 := congrArg PowerSeries.constantCoeff (hA i hi).dist
    rw [map_mul, map_sub, map_sub, const_cenZ, const_cenW, map_one] at h4
    exact (hf i).linear_generic lam mu ((hf i).site_moving hδ T h4 h3 (hA i hi).away) h3 (hmem i)
      (hconst i) ((hδ _).mp h2)
  have hprop : ∀ i, i ≠ 2 → PowerSeries.constantCoeff (coefD δ (t i))
      = δ (a + α) / α * PowerSeries.constantCoeff (derX 𝕜 (t i)) := by
    intro i hi
    have h1 := hpe i hi (coefD δ : PowerSeries k →ₗ[𝕜] PowerSeries k)
    have h2 := hpe i hi (derX 𝕜 (k := k) : PowerSeries k →ₗ[𝕜] PowerSeries k)
    change PowerSeries.constantCoeff (coefD δ (t i)) = lam • PowerSeries.constantCoeff (coefD δ (A i))
        + mu • PowerSeries.constantCoeff (coefD δ (B i)) at h1
    change PowerSeries.constantCoeff (derX 𝕜 (t i)) = lam • PowerSeries.constantCoeff (derX 𝕜 (A i))
        + mu • PowerSeries.constantCoeff (derX 𝕜 (B i)) at h2
    obtain ⟨h3, h4⟩ := (hA i hi).der (hf i) hδ T
    rw [h1, h2, constantCoeff_coefD, constantCoeff_coefD, h3, h4]
    simp only [Algebra.smul_def]; ring
  have he : ∀ i, i ≠ 2 → PowerSeries.constantCoeff (derX 𝕜 (t i)) ≠ 0 := by
    intro i hi h0
    apply hd i hi
    rw [hprop i hi, h0, mul_zero]
  have hd2 : PowerSeries.constantCoeff (coefD δ (t 2)) ≠ 0 := by
    simp only [t, ite_true]
    rw [coefD_C, PowerSeries.constantCoeff_C]
    intro h
    exact (hf 2).linear_generic lam mu ha hcur (hmem 2) (hconst 2) ((hδ _).mp h)
  have he2 : derX 𝕜 (t 2) = 0 := by
    simp only [t, ite_true]; exact derX_C _
  have hpl : IsPlane 𝕜 (lam • p 0 + mu • q 0) (lam • p 1 + mu • q 1) :=
    hp.change (hconst 0) (ht 1 0 (by decide))
  have hch : CharZero k := charZero_of_injective_algebraMap (algebraMap 𝕜 k).injective
  refine not_dvd_flatPoly F (coefD δ) (derX 𝕜) (coefD_X δ) derX_X t ?_ ?_ ?_ ?_ ?_ ?_ (hd 0 (by decide)) hd2
  · apply hj; rw [hae, hF, map_zero, map_zero]
  · intro i h
    have h1 := hae (MvPolynomial.pderiv i F)
    rw [h, map_zero] at h1
    exact hg i (Θ.injective (h1.symm.trans (map_zero Θ).symm))
  · refine jac_ne_zero j (coefD δ) (derX 𝕜) d1 e1 hj hd1' he1' ?_ ?_ ?_ T.jac_center
    · intro h; exact hd 0 (by decide) (by rw [h, map_zero])
    · rw [← t1, htΘ, htΘ]; exact map_mem_acl Θ (hpl.top z)
    · rw [← t2, htΘ, htΘ]; exact map_mem_acl Θ (hpl.top w)
  · rw [jac, map_sub, map_mul, map_mul, hprop 0 (by decide), hprop 1 (by decide)]; ring
  · rw [jac, map_sub, map_mul, map_mul, he2, map_zero, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hd2 (he 1 (by decide)))
  · rw [jac, map_sub, map_mul, map_mul, he2, map_zero, mul_zero, sub_zero]
    exact mul_ne_zero hd2 (he 0 (by decide))

end Erdos104UnitCircles
