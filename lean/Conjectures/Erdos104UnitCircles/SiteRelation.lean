import Conjectures.Erdos104UnitCircles.Coupling
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The relation between two sites on curves and a free site
-/

open Polynomial

namespace Erdos104UnitCircles

section relation

variable {𝕜 : Type*} [Field 𝕜]

/-- The condition for a common center in terms of the second coordinates of two sites, their chart
coordinates and the coordinates of the free site. -/
noncomputable def phiFree (lam mu : 𝕜) : MvPolynomial (Fin 6) 𝕜 :=
  phi ![MvPolynomial.C lam⁻¹ * (MvPolynomial.X 2 - MvPolynomial.C mu * MvPolynomial.X 0),
      MvPolynomial.C lam⁻¹ * (MvPolynomial.X 3 - MvPolynomial.C mu * MvPolynomial.X 1), MvPolynomial.X 4]
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 5]

lemma totalDegree_phiFree (lam mu : 𝕜) : (phiFree lam mu).totalDegree ≤ 6 := by
  have hX : ∀ i : Fin 6, (MvPolynomial.X i : MvPolynomial (Fin 6) 𝕜).totalDegree ≤ 1 := fun i =>
    (MvPolynomial.totalDegree_X i).le
  have hC : ∀ (r : 𝕜) (p : MvPolynomial (Fin 6) 𝕜), p.totalDegree ≤ 1 →
      (MvPolynomial.C r * p).totalDegree ≤ 1 := by
    intro r p hp
    have := td_mul (MvPolynomial.totalDegree_C (σ := Fin 6) r).le hp
    omega
  refine totalDegree_phi (fun i => ?_) (fun i => ?_)
  · fin_cases i
    · exact hC _ _ (td_sub (hX _) (hC _ _ (hX _)))
    · exact hC _ _ (td_sub (hX _) (hC _ _ (hX _)))
    · exact hX _
  · fin_cases i <;> exact hX _

/-- The relation between the chart coordinates of two sites and the coordinates of a free site with a
common center. -/
noncomputable def siteRelation (lam mu : 𝕜) (h k : 𝕜[X][X]) (d e : ℕ) : MvPolynomial (Fin 4) 𝕜 :=
  elim k e 1 (elim h d 1 (phiFree lam mu) 6) (d * 6)

variable {lam mu : 𝕜} {h k : 𝕜[X][X]} {d e : ℕ}

lemma totalDegree_siteRelation (hh : MonicCurve h d) (hk : MonicCurve k e) :
    (siteRelation lam mu h k d e).totalDegree ≤ e * (d * 6) :=
  hk.totalDegree_elim _ (hh.totalDegree_elim _ (totalDegree_phiFree _ _))

lemma siteRelation_eq_zero_iff (hlam : lam ≠ 0) {f g : 𝕜[X][X]} (hh : MonicCurve h d) (hk : MonicCurve k e)
    (hf : Chart lam mu f h) (hg : Chart lam mu g k) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω]
    (t u x y : Ω) : MvPolynomial.aeval ![t, u, x, y] (siteRelation lam mu h k d e) = 0 ↔
      ∃ a b c d' : Ω, ev (algebraMap 𝕜 Ω) a b f = 0 ∧ ev (algebraMap 𝕜 Ω) c d' g = 0 ∧
        lam • a + mu • b = t ∧ lam • c + mu • d' = u ∧ phi ![a, c, x] ![b, d', y] = 0 := by
  have hlam' : algebraMap 𝕜 Ω lam ≠ 0 := by simpa using hlam
  let A : Ω → Ω → Ω := fun t b => (algebraMap 𝕜 Ω lam)⁻¹ * (t - algebraMap 𝕜 Ω mu * b)
  have hA : ∀ t b, lam • A t b + mu • b = t := by
    intro t b
    simp only [A, Algebra.smul_def]
    rw [mul_inv_cancel_left₀ hlam', sub_add_cancel]
  have hA' : ∀ a b, A (lam • a + mu • b) b = a := by
    intro a b
    simp only [A, Algebra.smul_def]
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ hlam']
  have hPhi : ∀ b d' : Ω, MvPolynomial.aeval (Fin.cons b (Fin.cons d' ![t, u, x, y] : Fin 5 → Ω) : Fin 6 → Ω)
      (phiFree lam mu) = phi ![A t b, A u d', x] ![b, d', y] := by
    intro b d'
    refine (map_phi ((MvPolynomial.aeval (Fin.cons b (Fin.cons d' ![t, u, x, y] : Fin 5 → Ω) : Fin 6 → Ω) :
      MvPolynomial (Fin 6) 𝕜 →ₐ[𝕜] Ω) : MvPolynomial (Fin 6) 𝕜 →+* Ω) _ _).trans ?_
    congr 1
    · funext i
      fin_cases i <;> simp [A]
    · funext i
      fin_cases i <;> simp
  have e0 := totalDegree_phiFree lam mu
  have e1 := hh.totalDegree_elim 1 e0
  rw [siteRelation, hk.elim_eq_zero_iff 1 e1]
  constructor
  · rintro ⟨d', k2, k⟩
    obtain ⟨b, k1, k⟩ := (hh.elim_eq_zero_iff 1 e0 _).mp k
    rw [hPhi] at k
    exact ⟨A t b, b, A u d', d', by rw [hf, hA]; exact k1, by rw [hg, hA]; exact k2, hA _ _, hA _ _, k⟩
  · rintro ⟨a, b, c, d', h1, h2, rfl, rfl, h3⟩
    refine ⟨d', (hg _ _).mp h2, (hh.elim_eq_zero_iff 1 e0 _).mpr ⟨b, (hf _ _).mp h1, ?_⟩⟩
    rw [hPhi, hA', hA']; exact h3

end relation

/-- A polynomial that vanishes on the diagonal is divisible by the difference of the variables. -/
lemma dvd_of_diag_eq_zero {𝕜 : Type*} [Field 𝕜] {P : MvPolynomial (Fin 4) 𝕜}
    (h : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] P
      = (0 : MvPolynomial (Fin 3) 𝕜)) :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 4) 𝕜) ∣ P := by
  let I := Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 4) 𝕜)}
  let π := Ideal.Quotient.mkₐ 𝕜 I
  let δ : MvPolynomial (Fin 4) 𝕜 →ₐ[𝕜] MvPolynomial (Fin 3) 𝕜 :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  let ι : MvPolynomial (Fin 3) 𝕜 →ₐ[𝕜] MvPolynomial (Fin 4) 𝕜 :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 3]
  have h1 : (π.comp ι).comp δ = π := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have h2 : π (MvPolynomial.X 0) = π (MvPolynomial.X 1) :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span rfl)
    fin_cases i
    · simp [δ, ι]
    · simp [δ, ι, h2]
    · simp [δ, ι]
    · simp [δ, ι]
  have h3 := congrArg (fun g : MvPolynomial (Fin 4) 𝕜 →ₐ[𝕜] _ => g P) h1
  simp only [AlgHom.comp_apply] at h3
  rw [show δ P = 0 from h, map_zero, map_zero] at h3
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3.symm)

section generic

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] {F G : MvPolynomial (Fin 2) 𝕜} {lam mu : 𝕜}

omit [IsAlgClosed 𝕜] in
/-- The relation does not vanish identically. -/
lemma siteRelation_ne_zero (hF : ∃ e, IsCurve (toCurve F) e) (hlam : lam ≠ 0)
    (htF : (topForm F).eval (-(lam⁻¹ * mu)) ≠ 0) (htG : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0) :
    siteRelation lam mu (chart lam mu F) (chart lam mu G) F.totalDegree G.totalDegree ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, _, s, hpair, -⟩ := exists_three_independent 𝕜
  obtain ⟨e, hf⟩ := hF
  have h1 := (siteRelation_eq_zero_iff hlam (monicCurve_chart htF) (monicCurve_chart htG)
    (chart_isChart hlam htF) (chart_isChart hlam htG) (0 : Ω) 1 (s 0) (s 1)).mp (by rw [h0, map_zero])
  obtain ⟨a, b, c, d, hab, hcd, ht, hu, hphi⟩ := h1
  have hx0 : s 0 ∉ acl 𝕜 (∅ : Set Ω) := fun h => hpair 0 1 (by decide) (acl_le (Set.empty_subset _) h)
  have hyx : s 1 ∉ acl 𝕜 {s 0} := hpair 1 0 (by decide)
  have hy0 : s 1 ∉ acl 𝕜 (∅ : Set Ω) := fun h => hyx (acl_le (Set.empty_subset _) h)
  have ha : a ∈ acl 𝕜 (∅ : Set Ω) := acl_le (Set.singleton_subset_iff.mpr (by rw [ht]; exact zero_mem _))
    (Chart.mem_acl (chart_isChart hlam htF) hlam (monicCurve_chart htF) hab)
  have hc : c ∈ acl 𝕜 (∅ : Set Ω) := acl_le (Set.singleton_subset_iff.mpr (by rw [hu]; exact one_mem _))
    (Chart.mem_acl (chart_isChart hlam htG) hlam (monicCurve_chart htG) hcd)
  have hsnd : ∀ {p q : Ω} {τ : Ω}, lam • p + mu • q = τ → τ ∈ acl 𝕜 (∅ : Set Ω) → p ∈ acl 𝕜 (∅ : Set Ω) →
      mu ≠ 0 → q ∈ acl 𝕜 (∅ : Set Ω) := by
    intro p q τ h hτ hp hmu
    have h2 : q = mu⁻¹ • (τ - lam • p) := by
      rw [← h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hmu, one_smul]
    rw [h2]; exact (acl 𝕜 _).smul_mem (sub_mem hτ ((acl 𝕜 _).smul_mem hp))
  have hroot : ∀ {P : MvPolynomial (Fin 2) 𝕜} (htP : (topForm P).eval (-(lam⁻¹ * mu)) ≠ 0) {p q τ : Ω},
      ev (algebraMap 𝕜 Ω) p q (toCurve P) = 0 → lam • p + mu • q = τ → τ ∈ acl 𝕜 (∅ : Set Ω) →
      q ∈ acl 𝕜 (∅ : Set Ω) := by
    intro P htP p q τ h hτ hmem
    have h2 := (chart_isChart hlam htP p q).mp h
    rw [hτ] at h2
    refine mem_acl_of_root ((chart lam mu P).map (eval₂RingHom (algebraMap 𝕜 Ω) τ))
      ((monicCurve_chart htP).monic.map _).ne_zero (fun i => ?_) (by rw [eval_map]; exact h2)
    rw [coeff_map]; exact poly_mem_acl hmem _
  have hb := hroot htF hab ht (zero_mem _)
  have hd := hroot htG hcd hu (one_mem _)
  obtain ⟨⟨z, w, h2, h3, h4⟩, hac⟩ := exists_center_of_pair hphi (fun h => hx0 (h ▸ hc)) (fun h => hy0 (h ▸ hd))
    (by rintro ⟨rfl, rfl⟩; rw [ht] at hu; exact zero_ne_one hu)
    (by rintro ⟨rfl, -⟩; exact hx0 ha)
  obtain ⟨hz, hw⟩ := center_mem_acl ha hb hc hd h2 h3 hac
  apply hyx
  have h5 : s 1 = w - (z - s 0)⁻¹ := by rw [← eq_inv_of_mul_eq_one_right h4]; ring
  rw [h5]
  exact sub_mem (acl_le (Set.empty_subset _) hw)
    (inv_mem (sub_mem (acl_le (Set.empty_subset _) hz) (mem_acl_self _)))

/-- There is a row whose second site and free site are independent, with different chart coordinates. -/
lemma exists_generic_row (hF : ∃ e, IsCurve (toCurve F) e) (hG : ∃ e, IsCurve (toCurve G) e) (hlam : lam ≠ 0)
    (htF : (topForm F).eval (-(lam⁻¹ * mu)) ≠ 0) (htG : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra 𝕜 Ω) (a b c d x y : Ω),
      ev (algebraMap 𝕜 Ω) a b (toCurve F) = 0 ∧ ev (algebraMap 𝕜 Ω) c d (toCurve G) = 0 ∧
      phi ![a, c, x] ![b, d, y] = 0 ∧ lam • a + mu • b ≠ lam • c + mu • d ∧
      x ∉ acl 𝕜 (∅ : Set Ω) ∧ y ∉ acl 𝕜 {x} ∧ lam • c + mu • d ∉ acl 𝕜 {x, y} := by
  obtain ⟨Ω, _, _, _, s, hpair, h3⟩ := exists_three_independent 𝕜
  obtain ⟨e, hf⟩ := hF
  obtain ⟨e', hg⟩ := hG
  have hz : s 0 ∉ acl 𝕜 (∅ : Set Ω) := fun h => hpair 0 1 (by decide) (acl_le (Set.empty_subset _) h)
  have hw : s 1 ∉ acl 𝕜 {s 0} := hpair 1 0 (by decide)
  obtain ⟨c, d, -, -, -, hcG, hcs, -, -⟩ := hg.two_sites hz hw
  obtain ⟨a₁, b₁, a₂, b₂, hne, h1F, h1s, h2F, h2s⟩ := hf.two_sites hz hw
  have hlin : ∀ {P : MvPolynomial (Fin 2) 𝕜} {ε : ℕ}, IsCurve (toCurve P) ε → ∀ {S : Set Ω} {p q : Ω},
      ev (algebraMap 𝕜 Ω) p q (toCurve P) = 0 → p ∈ acl 𝕜 S → lam • p + mu • q ∈ acl 𝕜 S := by
    intro P ε hP S p q h hp
    exact smul_add_mem hp (acl_le (Set.singleton_subset_iff.mpr hp) (hP.mem_acl h))
  obtain ⟨a, b, haF, has, hat⟩ : ∃ a b : Ω, ev (algebraMap 𝕜 Ω) a b (toCurve F) = 0 ∧
      (s 0 - a) * (s 1 - b) = 1 ∧ lam • a + mu • b ≠ lam • c + mu • d := by
    by_contra hcon
    push Not at hcon
    have e1 := (hcon a₁ b₁ h1F h1s).trans (hcon a₂ b₂ h2F h2s).symm
    have m1 : a₁ ∈ acl 𝕜 {a₁} := mem_acl_self _
    have m2 : a₂ ∈ acl 𝕜 {a₁} := acl_le (Set.singleton_subset_iff.mpr (by rw [← e1]; exact hlin hf h1F m1))
      (Chart.mem_acl (chart_isChart hlam htF) hlam (monicCurve_chart htF) h2F)
    exact not_both_mem hz hw (center_mem_acl m1 (hf.mem_acl h1F) m2
      (acl_le (Set.singleton_subset_iff.mpr m2) (hf.mem_acl h2F)) h1s h2s hne)
  have hz2 : s 2 ∉ acl 𝕜 {s 0} := hpair 2 0 (by decide)
  have hzx : s 0 - s 2 ≠ 0 := fun h => hz2 (by rw [← sub_eq_zero.mp h]; exact mem_acl_self _)
  set y := s 1 - (s 0 - s 2)⁻¹ with hy
  have hfree : (s 0 - s 2) * (s 1 - y) = 1 := by rw [hy, sub_sub_cancel, mul_inv_cancel₀ hzx]
  have hcx : c ≠ s 2 := by
    rintro rfl
    refine h3 (acl_le ?_ (hg.site_mem_acl (Or.inl hz) hcs hcG))
    rintro _ (rfl | rfl) <;> exact subset_acl _ (by simp)
  have hx0 : s 2 ∉ acl 𝕜 (∅ : Set Ω) := fun h => hz2 (acl_le (Set.empty_subset _) h)
  have hcu : c ∈ acl 𝕜 {lam • c + mu • d} :=
    Chart.mem_acl (chart_isChart hlam htG) hlam (monicCurve_chart htG) hcG
  have hyx : y ∉ acl 𝕜 {s 2} := by
    intro h
    have hw1 : s 1 ∈ acl 𝕜 (insert (s 0) {s 2}) := by
      have : s 1 = y + (s 0 - s 2)⁻¹ := by rw [hy]; ring
      rw [this]
      exact add_mem (acl_le ((Set.subset_insert _ _).trans (subset_acl _)) h)
        (inv_mem (sub_mem (subset_acl _ (by simp)) (subset_acl _ (by simp))))
    have h4 : s 2 ∈ acl 𝕜 (insert (s 1) {s 0}) := exchange (by rw [Set.pair_comm]; exact hw1) hw
    exact h3 (by rw [Set.pair_comm]; exact h4)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, a, b, c, d, s 2, y, haF, hcG,
    phi_eq_zero (z := s 0) (w := s 1) ?_, hat, hx0, hyx, fun hu => ?_⟩
  · intro i; fin_cases i
    exacts [has, hcs, hfree]
  · have hc := acl_le (Set.singleton_subset_iff.mpr hu) hcu
    have hd := acl_le (Set.singleton_subset_iff.mpr hc) (hg.mem_acl hcG)
    obtain ⟨m1, m2⟩ := center_mem_acl hc hd (subset_acl _ (by simp)) (subset_acl _ (by simp)) hcs hfree hcx
    have k1 : s 0 ∉ acl 𝕜 {s 2} := hpair 0 2 (by decide)
    have k2 : y ∈ acl 𝕜 (insert (s 0) {s 2}) := exchange (by rw [Set.pair_comm]; exact m1) k1
    have k3 : s 1 ∈ acl 𝕜 (insert (s 0) {s 2}) := acl_le (by
      rintro _ (rfl | rfl)
      · exact subset_acl _ (by simp)
      · exact k2) m2
    have h4 : s 2 ∈ acl 𝕜 (insert (s 1) {s 0}) := exchange (by rw [Set.pair_comm]; exact k3) hw
    exact h3 (by rw [Set.pair_comm]; exact h4)

end generic

end Erdos104UnitCircles
