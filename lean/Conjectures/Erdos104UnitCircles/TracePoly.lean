import Conjectures.Erdos104UnitCircles.SiteRelation

/-!
# The trace of two free sites as a plane curve
-/

open Polynomial

namespace Erdos104UnitCircles

/-- The two slices of a polynomial `H (t, u, x, y)` at `(v, x, y)` and at `(v', x', y')`, with `t` as main
variable and coefficients in the variables `(v, v', x, y, x', y')`. -/
noncomputable def slice {𝕜 : Type*} [Field 𝕜] (ι : Fin 3 → Fin 6) (H : MvPolynomial (Fin 4) 𝕜) :
    (MvPolynomial (Fin 6) 𝕜)[X] :=
  (MvPolynomial.finSuccEquiv 𝕜 3 H).map (MvPolynomial.rename ι : _ →ₐ[𝕜] MvPolynomial (Fin 6) 𝕜).toRingHom

/-- The equation of the trace, by elimination of `t`. -/
noncomputable def tracePoly {𝕜 : Type*} [Field 𝕜] (H : MvPolynomial (Fin 4) 𝕜) : MvPolynomial (Fin 6) 𝕜 :=
  resultant (slice ![0, 2, 3] H) (slice ![1, 4, 5] H)
    (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree

section degree

variable {𝕜 : Type*} [Field 𝕜] {H : MvPolynomial (Fin 4) 𝕜} {d : ℕ}

lemma natDegree_slice_le (hd : H.totalDegree ≤ d) : (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree ≤ d := by
  by_cases h0 : MvPolynomial.finSuccEquiv 𝕜 3 H = 0
  · rw [h0]; simp
  · have h1 := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le H (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h0)
    omega

lemma totalDegree_coeff_slice (hd : H.totalDegree ≤ d) (ι : Fin 3 → Fin 6) (l : ℕ) :
    ((slice ι H).coeff l).totalDegree ≤ d := by
  rw [slice, coeff_map]
  refine (MvPolynomial.totalDegree_rename_le ι _).trans ?_
  by_cases h0 : (MvPolynomial.finSuccEquiv 𝕜 3 H).coeff l = 0
  · rw [h0]; simp
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le H l h0
    omega

lemma totalDegree_tracePoly (hd : H.totalDegree ≤ d) : (tracePoly H).totalDegree ≤ 6 * d ^ 2 := by
  set N := (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree with hN
  have hNd : N ≤ d := natDegree_slice_le hd
  refine (totalDegree_det_le _ (fun _ => d + 2 * N) ((N + N) * (d + 2 * N)) (fun i j => ?_) ?_).trans ?_
  · have hi : (i : ℕ) < N + N := i.2
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs with h
      · right
        have := totalDegree_coeff_slice hd ![1, 4, 5] (i - j)
        omega
      · exact Or.inl rfl
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs with h
      · right
        have := totalDegree_coeff_slice hd ![0, 2, 3] (i - j)
        omega
      · exact Or.inl rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact Nat.le_add_right _ _
  · nlinarith

end degree

section values

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {H : MvPolynomial (Fin 4) 𝕜}

omit [IsAlgClosed 𝕜] in
lemma eval_slice (ι : Fin 3 → Fin 6) (q : Fin 6 → 𝕜) (t : 𝕜) :
    ((slice ι H).map (MvPolynomial.eval q)).eval t = MvPolynomial.eval (Fin.cons t (q ∘ ι) : Fin 4 → 𝕜) H := by
  rw [slice, Polynomial.map_map, eval_map]
  have h : (MvPolynomial.eval q).comp (MvPolynomial.rename ι : _ →ₐ[𝕜] MvPolynomial (Fin 6) 𝕜).toRingHom
      = MvPolynomial.eval (q ∘ ι) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp
  rw [h, ← eval_map]
  exact (MvPolynomial.eval_eq_eval_mv_eval' (q ∘ ι) t H).symm

omit [IsAlgClosed 𝕜] in
lemma coeff_slice (ι : Fin 3 → Fin 6) (q : Fin 6 → 𝕜) :
    ((slice ι H).map (MvPolynomial.eval q)).coeff (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree
      = MvPolynomial.eval (q ∘ ι) (MvPolynomial.finSuccEquiv 𝕜 3 H).leadingCoeff := by
  rw [slice, coeff_map, coeff_map]
  exact MvPolynomial.eval_rename ι q _

/-- Resultants of a common formal degree. -/
lemma resultant_common_root {p q : 𝕜[X]} {N : ℕ} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (h : p.coeff N ≠ 0 ∨ q.coeff N ≠ 0) : resultant p q N N = 0 ↔ ∃ t, p.eval t = 0 ∧ q.eval t = 0 := by
  have key : ∀ {p q : 𝕜[X]}, p.natDegree ≤ N → q.natDegree ≤ N → p.coeff N ≠ 0 →
      (resultant p q N N = 0 ↔ ∃ t, p.eval t = 0 ∧ q.eval t = 0) := by
    intro p q hp hq h
    have h1 : p.natDegree = N := le_antisymm hp (le_natDegree_of_ne_zero h)
    have h2 := resultant_eq_zero_iff_common_root (f := p) (g := q) (by rintro rfl; simp at h) hq
    rwa [h1] at h2
  rcases h with h | h
  · exact key hp hq h
  · rw [resultant_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), key hq hp h]
    simp only [and_comm]

omit [IsAlgClosed 𝕜] in
lemma eval_tracePoly (q : Fin 6 → 𝕜) : MvPolynomial.eval q (tracePoly H)
    = resultant ((slice ![0, 2, 3] H).map (MvPolynomial.eval q)) ((slice ![1, 4, 5] H).map (MvPolynomial.eval q))
      (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree := by
  rw [tracePoly, ← resultant_map_map]

omit [IsAlgClosed 𝕜] in
lemma natDegree_map_slice (ι : Fin 3 → Fin 6) (q : Fin 6 → 𝕜) :
    ((slice ι H).map (MvPolynomial.eval q)).natDegree ≤ (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree :=
  natDegree_map_le.trans natDegree_map_le

lemma onTrace_of_eval {v v' x y x' y' : 𝕜} (h : MvPolynomial.eval ![v, v', x, y, x', y'] (tracePoly H) = 0) :
    OnTrace H (MvPolynomial.finSuccEquiv 𝕜 3 H).leadingCoeff v v' x y x' y' := by
  intro h0
  rw [eval_tracePoly] at h
  have e1 : (![v, v', x, y, x', y'] : Fin 6 → 𝕜) ∘ ![0, 2, 3] = ![v, x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (![v, v', x, y, x', y'] : Fin 6 → 𝕜) ∘ ![1, 4, 5] = ![v', x', y'] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨t, h1, h2⟩ := (resultant_common_root (natDegree_map_slice _ _) (natDegree_map_slice _ _) (by
    rw [coeff_slice, coeff_slice, e1, e2]; exact h0)).mp h
  rw [eval_slice, e1] at h1
  rw [eval_slice, e2] at h2
  exact ⟨t, h1, h2⟩

lemma eval_tracePoly_eq_zero (hN : 0 < (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree) {t v v' x y x' y' : 𝕜}
    (h1 : MvPolynomial.eval ![t, v, x, y] H = 0) (h2 : MvPolynomial.eval ![t, v', x', y'] H = 0) :
    MvPolynomial.eval ![v, v', x, y, x', y'] (tracePoly H) = 0 := by
  rw [eval_tracePoly]
  have e1 : (![v, v', x, y, x', y'] : Fin 6 → 𝕜) ∘ ![0, 2, 3] = ![v, x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (![v, v', x, y, x', y'] : Fin 6 → 𝕜) ∘ ![1, 4, 5] = ![v', x', y'] := by
    funext i; fin_cases i <;> rfl
  have d1 := natDegree_map_slice (H := H) ![0, 2, 3] ![v, v', x, y, x', y']
  have d2 := natDegree_map_slice (H := H) ![1, 4, 5] ![v, v', x, y, x', y']
  by_cases h0 : ((slice ![0, 2, 3] H).map (MvPolynomial.eval ![v, v', x, y, x', y'])).coeff
      (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree ≠ 0 ∨
    ((slice ![1, 4, 5] H).map (MvPolynomial.eval ![v, v', x, y, x', y'])).coeff
      (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree ≠ 0
  · refine (resultant_common_root d1 d2 h0).mpr ⟨t, ?_, ?_⟩
    · rw [eval_slice, e1]; exact h1
    · rw [eval_slice, e2]; exact h2
  · push Not at h0
    have key : ∀ p : 𝕜[X], p.natDegree ≤ (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree →
        p.coeff (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree = 0 →
        p.natDegree < (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree := by
      intro p hp hc
      refine lt_of_le_of_ne hp fun h => ?_
      rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at hc
      rw [hc, natDegree_zero] at h
      omega
    exact resultant_eq_zero_of_lt_lt _ _ _ _ (key _ d1 h0.1) (key _ d2 h0.2)

end values

/-- The trace polynomial of two curves in a common chart: its zeros lie on the trace, and it vanishes at
the sites of two rows with a common first site. -/
theorem exists_tracePoly {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] {F G : MvPolynomial (Fin 2) 𝕜}
    {lam mu : 𝕜} {D : ℕ} (hF : ∃ e, IsCurve (toCurve F) e) (hG : ∃ e, IsCurve (toCurve G) e) (hlam : lam ≠ 0)
    (htF : (topForm F).eval (-(lam⁻¹ * mu)) ≠ 0) (htG : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0)
    (hdF : F.totalDegree ≤ D) (hdG : G.totalDegree ≤ D) :
    ∃ (H : MvPolynomial (Fin 4) 𝕜) (L : MvPolynomial (Fin 3) 𝕜) (T : MvPolynomial (Fin 6) 𝕜),
      TraceData 𝕜 F G lam mu H L ∧ H.totalDegree ≤ 6 * D ^ 2 ∧ L.totalDegree ≤ 6 * D ^ 2 ∧
      T.totalDegree ≤ 6 * (6 * D ^ 2) ^ 2 ∧
      (∀ v v' x y x' y', MvPolynomial.eval ![v, v', x, y, x', y'] T = 0 → OnTrace H L v v' x y x' y') ∧
      ∀ a b c d c' d' x y x' y' : 𝕜, MvPolynomial.eval ![a, b] F = 0 → MvPolynomial.eval ![c, d] G = 0 →
        MvPolynomial.eval ![c', d'] G = 0 → phi ![a, c, x] ![b, d, y] = 0 → phi ![a, c', x'] ![b, d', y'] = 0 →
        lam * a + mu * b ≠ lam * c + mu * d → lam * a + mu * b ≠ lam * c' + mu * d' →
        MvPolynomial.eval ![lam * c + mu * d, lam * c' + mu * d', x, y, x', y'] T = 0 := by
  set R := siteRelation lam mu (chart lam mu F) (chart lam mu G) F.totalDegree G.totalDegree with hR
  have hR0 : R ≠ 0 := siteRelation_ne_zero hF hlam htF htG
  have hRd : R.totalDegree ≤ 6 * D ^ 2 := by
    refine (totalDegree_siteRelation (monicCurve_chart htF) (monicCurve_chart htG)).trans ?_
    calc G.totalDegree * (F.totalDegree * 6) ≤ D * (D * 6) :=
          Nat.mul_le_mul hdG (Nat.mul_le_mul_right _ hdF)
      _ = 6 * D ^ 2 := by ring
  have hRiff := fun {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω] (t u x y : Ω) =>
    siteRelation_eq_zero_iff hlam (monicCurve_chart htF) (monicCurve_chart htG) (chart_isChart hlam htF)
      (chart_isChart hlam htG) t u x y
  let q : MvPolynomial (Fin 4) 𝕜 := MvPolynomial.X 0 - MvPolynomial.X 1
  have hqv : ∀ {Ω : Type} [Field Ω] [Algebra 𝕜 Ω] (t u x y : Ω), MvPolynomial.aeval ![t, u, x, y] q = t - u := by
    intro Ω _ _ t u x y; simp [q]
  have hq : ¬ IsUnit q := fun h => by
    have := h.map (MvPolynomial.aeval (![0, 0, 0, 0] : Fin 4 → 𝕜))
    rw [hqv, sub_self] at this
    exact this.ne_zero rfl
  obtain ⟨H, hH, hdvd⟩ := (FiniteMultiplicity.of_not_isUnit hq hR0).exists_eq_pow_mul_and_not_dvd
  set k := multiplicity q R
  have hH0 : H ≠ 0 := by rintro rfl; exact hdvd (dvd_zero _)
  have hq0 : q ^ k ≠ 0 := by rintro h; rw [h, zero_mul] at hH; exact hR0 hH
  have hHd : H.totalDegree ≤ 6 * D ^ 2 := by
    rw [hH, MvPolynomial.totalDegree_mul_of_isDomain hq0 hH0] at hRd; omega
  have hzero : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω] (a b c d x y : Ω),
      ev (algebraMap 𝕜 Ω) a b (toCurve F) = 0 → ev (algebraMap 𝕜 Ω) c d (toCurve G) = 0 →
      phi ![a, c, x] ![b, d, y] = 0 → lam • a + mu • b ≠ lam • c + mu • d →
      MvPolynomial.aeval ![lam • a + mu • b, lam • c + mu • d, x, y] H = 0 := by
    intro Ω _ _ _ a b c d x y h1 h2 h3 h4
    have h5 := (hRiff _ _ _ _).mpr ⟨a, b, c, d, h1, h2, rfl, rfl, h3⟩
    rw [← hR, hH, map_mul, map_pow, hqv, mul_eq_zero] at h5
    exact h5.resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h4))
  have hN : 0 < (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree := by
    refine Nat.pos_of_ne_zero fun hN => ?_
    obtain ⟨Ω, _, _, _, a, b, c, d, x, y, h1, h2, h3, h4, hx, hy, hu⟩ := exists_generic_row hF hG hlam htF htG
    have h5 := hzero a b c d x y h1 h2 h3 h4
    have hc : ∃ P : MvPolynomial (Fin 3) 𝕜, H = MvPolynomial.rename Fin.succ P := by
      refine ⟨(MvPolynomial.finSuccEquiv 𝕜 3 H).coeff 0, (MvPolynomial.finSuccEquiv 𝕜 3).injective ?_⟩
      have h6 : ((MvPolynomial.finSuccEquiv 𝕜 3).toAlgHom.comp (MvPolynomial.rename Fin.succ))
          = (Algebra.ofId (MvPolynomial (Fin 3) 𝕜) (MvPolynomial (Fin 3) 𝕜)[X]).restrictScalars 𝕜 :=
        MvPolynomial.algHom_ext fun i => by
          simp [MvPolynomial.finSuccEquiv_X_succ, Algebra.ofId_apply]
      exact (eq_C_of_natDegree_eq_zero hN).trans (congrArg (fun g : MvPolynomial (Fin 3) 𝕜 →ₐ[𝕜] _ =>
        g ((MvPolynomial.finSuccEquiv 𝕜 3 H).coeff 0)) h6).symm
    obtain ⟨P, rfl⟩ := hc
    rw [MvPolynomial.aeval_rename] at h5
    refine aeval_ne_zero_of_generic (P := P) (fun h => hH0 (by rw [h, map_zero])) hx hy hu ?_
    convert h5 using 2
    congr 1
  have hLd : (MvPolynomial.finSuccEquiv 𝕜 3 H).leadingCoeff.totalDegree ≤ 6 * D ^ 2 := by
    have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le H (MvPolynomial.finSuccEquiv 𝕜 3 H).natDegree
      (by rw [coeff_natDegree, leadingCoeff_ne_zero]
          exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv 𝕜 3).injective).mpr hH0)
    rw [coeff_natDegree] at this
    omega
  refine ⟨H, (MvPolynomial.finSuccEquiv 𝕜 3 H).leadingCoeff, tracePoly H,
    ⟨hF, hG, hlam, htF, htG, fun h => hdvd (dvd_of_diag_eq_zero h),
      leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv 𝕜 3).injective).mpr hH0),
      fun t u x y h => ?_⟩, hHd, hLd, totalDegree_tracePoly hHd, fun v v' x y x' y' => onTrace_of_eval, ?_⟩
  · obtain ⟨a, b, c, d, h1, h2, h3⟩ := (hRiff t u x y).mp (by rw [← hR, hH, map_mul, h, mul_zero])
    rw [ev_toCurve] at h1 h2
    exact ⟨a, b, c, d, h1, h2, h3⟩
  · intro a b c d c' d' x y x' y' h1 h2 h2' h3 h3' h4 h4'
    exact eval_tracePoly_eq_zero hN
      (hzero a b c d x y (by rw [ev_toCurve]; exact h1) (by rw [ev_toCurve]; exact h2) h3 h4)
      (hzero a b c' d' x' y' (by rw [ev_toCurve]; exact h1) (by rw [ev_toCurve]; exact h2') h3' h4')

end Erdos104UnitCircles
