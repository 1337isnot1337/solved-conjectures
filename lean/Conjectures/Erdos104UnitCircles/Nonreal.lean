import Conjectures.Erdos104UnitCircles.Grid

/-!
# Components that differ from their conjugates
-/

open Polynomial ComplexConjugate

namespace Erdos104UnitCircles

lemma transc_eval₂ {𝕜 L : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] {x : L}
    (hx : x ∉ acl 𝕜 (∅ : Set L)) : Function.Injective (eval₂RingHom (algebraMap 𝕜 L) x) :=
  (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt hx p hp

/-- An irreducible plane curve through a generic point of another curve is contained in it. -/
lemma dvd_of_generic_fst {𝕜 L : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] {f g : 𝕜[X][X]}
    (hf : Irreducible f) {x y : L} (hx : x ∉ acl 𝕜 (∅ : Set L))
    (h : ev (algebraMap 𝕜 L) x y f = 0) (h' : ev (algebraMap 𝕜 L) x y g = 0) : f ∣ g := by
  classical
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  refine dvd_of_common_root _ (transc_eval₂ hx) hf (fun h0 => ?_) h h'
  rw [eq_C_of_natDegree_eq_zero h0, ev, eval₂_C] at h
  have h1 := transc_eval₂ hx (h.trans (map_zero _).symm)
  rw [eq_C_of_natDegree_eq_zero h0, h1, C_0] at hf
  exact hf.ne_zero rfl

lemma dvd_of_generic_point {𝕜 L : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] {f g : 𝕜[X][X]}
    (hf : Irreducible f) {x y : L} (hxy : x ∉ acl 𝕜 (∅ : Set L) ∨ y ∉ acl 𝕜 (∅ : Set L))
    (h : ev (algebraMap 𝕜 L) x y f = 0) (h' : ev (algebraMap 𝕜 L) x y g = 0) : f ∣ g := by
  rcases hxy with hx | hy
  · exact dvd_of_generic_fst hf hx h h'
  · refine (map_dvd_iff (Bivariate.swap (R := 𝕜))).mp (dvd_of_generic_fst
      ((MulEquiv.irreducible_iff (Bivariate.swap (R := 𝕜))).mpr hf) (y := x) hy ?_ ?_)
    · rw [ev_swap]; exact h
    · rw [ev_swap]; exact h'

section degree

variable {σ ι R 𝕜 : Type*} [CommRing R] [Field 𝕜]

lemma totalDegree_subst {ρ : R →+* 𝕜} {x : σ → MvPolynomial ι 𝕜} (hx : ∀ i, (x i).totalDegree ≤ 1)
    (G : MvPolynomial σ R) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ρ) x G).totalDegree ≤ G.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (td_mul (MvPolynomial.totalDegree_C _).le
    (MvPolynomial.totalDegree_finsetProd m.support fun i => x i ^ m i)).trans ?_
  rw [zero_add]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hm)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc m i * (x i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hx i)
    _ = m i := mul_one _

end degree

/-- A polynomial in the coordinates `a` and `b` in terms of `b` and `lam * a + mu * b`. -/
noncomputable def recoord (lam mu : ℂ) : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℂ))
    ![MvPolynomial.C lam⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C mu * MvPolynomial.X 0), MvPolynomial.X 0]

lemma aeval_recoord {lam : ℂ} (mu : ℂ) (hlam : lam ≠ 0) {L : Type*} [Field L] [Algebra ℂ L] (p q : L)
    (G : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![q, lam • p + mu • q] (recoord lam mu G) = MvPolynomial.aeval ![p, q] G := by
  have hlam' : algebraMap ℂ L lam ≠ 0 := by simpa using hlam
  have h : ((MvPolynomial.aeval ![q, lam • p + mu • q] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L) :
      MvPolynomial (Fin 2) ℂ →+* L).comp (recoord lam mu)
      = ((MvPolynomial.aeval ![p, q] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L) :
        MvPolynomial (Fin 2) ℂ →+* L) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [recoord]
    · fin_cases i
      · simp [recoord, Algebra.smul_def]
        field_simp
      · simp [recoord]
  exact congrArg (fun g : MvPolynomial (Fin 2) ℂ →+* L => g G) h

lemma totalDegree_recoord (lam mu : ℂ) (G : MvPolynomial (Fin 2) ℂ) :
    (recoord lam mu G).totalDegree ≤ G.totalDegree := by
  refine totalDegree_subst (fun i => ?_) G
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := fun i =>
    (MvPolynomial.totalDegree_X i).le
  have hC : ∀ (r : ℂ) (p : MvPolynomial (Fin 2) ℂ), p.totalDegree ≤ 1 →
      (MvPolynomial.C r * p).totalDegree ≤ 1 := by
    intro r p hp
    have := td_mul (MvPolynomial.totalDegree_C (σ := Fin 2) r).le hp
    omega
  fin_cases i
  · exact hC _ _ (td_sub (hX _) (hC _ _ (hX _)))
  · exact hX 0

lemma totalDegree_star2 (G : MvPolynomial (Fin 2) ℂ) : (star2 G).totalDegree ≤ G.totalDegree := by
  refine totalDegree_subst (fun i => ?_) G
  fin_cases i <;> exact (MvPolynomial.totalDegree_X _).le

/-- A component that differs from its conjugate has few real points. -/
lemma card_le_of_not_dvd_star2 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h : ¬ G ∣ star2 G)
    {lam mu : ℂ} (hlam : lam ≠ 0) (htop : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0) {τ : ℂ → ℝ}
    (hτ : ∀ p, (τ p : ℂ) = lam * p + mu * conj p) {A : Finset ℂ} (hinj : Set.InjOn τ A)
    (hA : ∀ p ∈ A, MvPolynomial.aeval ![p, conj p] G = 0) : A.card ≤ G.totalDegree ^ 2 := by
  classical
  have hm := monicCurve_chart htop
  have hK : (recoord lam mu (star2 G)).totalDegree ≤ G.totalDegree :=
    (totalDegree_recoord _ _ _).trans (totalDegree_star2 _)
  let E := elim (chart lam mu G) G.totalDegree (0 : Fin 1) (recoord lam mu (star2 G)) G.totalDegree
  have hdeg : E.totalDegree ≤ G.totalDegree * G.totalDegree := hm.totalDegree_elim 0 hK
  have hE : E ≠ 0 := by
    intro h0
    obtain ⟨Ω, _, _, _, t, hpair, -⟩ := exists_three_independent ℂ
    have ht : t 0 ∉ acl ℂ (∅ : Set Ω) := fun h => hpair 0 1 (by decide) (acl_le (Set.empty_subset _) h)
    obtain ⟨s, hs, hs'⟩ := (hm.elim_eq_zero_iff 0 hK ![t 0]).mp (by
      change MvPolynomial.aeval _ E = 0; rw [h0, map_zero])
    have hlam' : algebraMap ℂ Ω lam ≠ 0 := by simpa using hlam
    obtain ⟨p, hp⟩ : ∃ p : Ω, lam • p + mu • s = t 0 := by
      refine ⟨(algebraMap ℂ Ω lam)⁻¹ * (t 0 - algebraMap ℂ Ω mu * s), ?_⟩
      simp only [Algebra.smul_def]; field_simp; ring
    have hcons : (Fin.cons s ![t 0] : Fin 2 → Ω) = ![s, lam • p + mu • s] := by rw [hp]; rfl
    rw [hcons, aeval_recoord mu hlam, ← ev_toCurve] at hs'
    change ev (algebraMap ℂ Ω) (t 0) s _ = 0 at hs
    rw [← hp] at hs
    refine h (toCurve_dvd.mp (dvd_of_generic_point (irreducible_toCurve hG) ?_
      ((chart_isChart hlam htop p s).mpr hs) hs'))
    by_contra hcon
    push Not at hcon
    exact ht (by rw [← hp]; exact add_mem ((acl ℂ _).smul_mem hcon.1) ((acl ℂ _).smul_mem hcon.2))
  have hzero : ∀ p ∈ A, MvPolynomial.aeval ![(τ p : ℂ)] E = 0 := by
    intro p hp
    refine (hm.elim_eq_zero_iff 0 hK _).mpr ⟨conj p, ?_, ?_⟩
    · have := (chart_isChart hlam htop p (conj p)).mp (by rw [ev_toCurve]; exact hA p hp)
      rw [smul_eq_mul, smul_eq_mul, ← hτ] at this
      exact this
    · have hcons : (Fin.cons (conj p) ![(τ p : ℂ)] : Fin 2 → ℂ)
          = ![conj p, lam • p + mu • conj p] := by rw [smul_eq_mul, smul_eq_mul, ← hτ]; rfl
      rw [hcons, aeval_recoord mu hlam, eval_star2, Complex.conj_conj, hA p hp, map_zero]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  let S := A.image fun p => (τ p : ℂ)
  have hS : S.card = A.card := Finset.card_image_of_injOn fun p hp q hq he =>
    hinj hp hq (Complex.ofReal_injective he)
  have hS0 : (0 : ℚ≥0) < S.card := by rw [hS]; exact_mod_cast hne.card_pos
  have h1 := MvPolynomial.schwartz_zippel_totalDegree hE S
  rw [Finset.filter_true_of_mem, Fintype.card_piFinset_const, pow_one,
    pow_one, div_le_div_iff_of_pos_right hS0] at h1
  · have h2 : S.card ≤ E.totalDegree := by simpa using h1
    rw [← hS, pow_two]; exact h2.trans hdeg
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx 0)
    have : x = ![(τ p : ℂ)] := by funext i; fin_cases i; exact hpx.symm
    rw [this, ← MvPolynomial.coe_aeval_eq_eval]; exact hzero p hp

/-- A real linear coordinate that separates finitely many points and is in general position with
respect to finitely many curves. -/
lemma exists_coordinate (P : Finset ℂ) (G : Fin 3 → MvPolynomial (Fin 2) ℂ) (hG : ∀ i, G i ≠ 0) :
    ∃ (lam mu : ℂ) (τ : ℂ → ℝ), lam ≠ 0 ∧ (∀ i, (topForm (G i)).eval (-(lam⁻¹ * mu)) ≠ 0) ∧
      (∀ p, (τ p : ℂ) = lam * p + mu * conj p) ∧ Set.InjOn τ P := by
  let u : ℝ → ℂ := fun y => 1 + y * Complex.I
  have hu : ∀ y, u y ≠ 0 := fun y h => by simpa [u] using congrArg Complex.re h
  have hcu : ∀ y, conj (u y) = 1 - y * Complex.I := fun y => by simp [u, sub_eq_add_neg]
  have hinj : Function.Injective fun y => -((u y)⁻¹ * conj (u y)) := by
    intro y y' h
    have h1 := neg_injective h
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hu y) (hu y'), hcu, hcu] at h1
    have h2 : (2 * Complex.I) * ((y' : ℂ) - y) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_left (by simp)
    exact_mod_cast (sub_eq_zero.mp h3).symm
  have f1 : ∀ i, {y : ℝ | (topForm (G i)).eval (-((u y)⁻¹ * conj (u y))) = 0}.Finite := by
    intro i
    have : {y : ℝ | (topForm (G i)).eval (-((u y)⁻¹ * conj (u y))) = 0}
        = (fun y => -((u y)⁻¹ * conj (u y))) ⁻¹' {x | (topForm (G i)).IsRoot x} := rfl
    rw [this]
    exact Set.Finite.preimage hinj.injOn (finite_setOfPred_isRoot (topForm_ne_zero (hG i)))
  have f2 : ∀ x ∈ P ×ˢ P, {y : ℝ | x.1 ≠ x.2 ∧ (u y * (x.1 - x.2)).re = 0}.Finite := by
    intro x _
    refine Set.Subsingleton.finite fun y hy y' hy' => ?_
    obtain ⟨hne, h1⟩ := hy
    have h2 := hy'.2
    have e : ∀ y, (u y * (x.1 - x.2)).re = (x.1 - x.2).re - y * (x.1 - x.2).im := fun y => by
      simp [u]
    rw [e] at h1 h2
    have h3 : (y - y') * (x.1 - x.2).im = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · rw [h, mul_zero, sub_zero] at h1
      exact absurd (sub_eq_zero.mp (Complex.ext h1 h)) hne
  obtain ⟨y, hy⟩ := ((Set.finite_iUnion f1).union (Set.Finite.biUnion (P ×ˢ P).finite_toSet f2)).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hy
  have hτ : ∀ p, ((2 * (u y * p).re : ℝ) : ℂ) = u y * p + conj (u y) * conj p := fun p => by
    rw [← map_mul, Complex.add_conj]
  refine ⟨u y, conj (u y), fun p => 2 * (u y * p).re, hu y, hy.1, hτ, fun p hp q hq h => ?_⟩
  by_contra hne
  refine hy.2 (p, q) (by simpa using And.intro hp hq) hne ?_
  have h' : 2 * (u y * p).re = 2 * (u y * q).re := h
  rw [mul_sub, Complex.sub_re]; linarith

end Erdos104UnitCircles
