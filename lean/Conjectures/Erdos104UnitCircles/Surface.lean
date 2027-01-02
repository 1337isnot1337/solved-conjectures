import Conjectures.Erdos104UnitCircles.Chain
import Conjectures.Erdos104UnitCircles.Flat

/-!
# The generic point of a surface of site triples
-/

open Polynomial

namespace Erdos104UnitCircles

universe u

lemma exists_third (i i' : Fin 3) : ∃ l : Fin 3, l ≠ i ∧ l ≠ i' := by
  revert i i'; decide

section generic

variable {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜]

/-- A multiple of `F` whose derivative in a variable that occurs in `F` vanishes is zero. -/
lemma eq_zero_of_dvd_of_pderiv {F G : MvPolynomial (Fin 3) 𝕜} (hF : Irreducible F) (i : Fin 3)
    (hd : MvPolynomial.pderiv i F ≠ 0) (h : F ∣ G) (hG : MvPolynomial.pderiv i G = 0) : G = 0 := by
  by_contra h0
  obtain ⟨H, hH, hdvd⟩ := (FiniteMultiplicity.of_not_isUnit hF.not_isUnit h0).exists_eq_pow_mul_and_not_dvd
  have hpos : multiplicity F G ≠ 0 := fun h0 => hdvd (by rw [h0, pow_zero, one_mul] at hH; rwa [← hH])
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hm] at hH
  rw [hH, Derivation.leibniz, Derivation.leibniz_pow] at hG
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hG
  have h1 : F ^ m * (F * MvPolynomial.pderiv i H + H * (((m + 1 : ℕ) : MvPolynomial (Fin 3) 𝕜)
      * MvPolynomial.pderiv i F)) = 0 := by
    rw [← hG]; ring
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hF.ne_zero)
  have h3 : F ∣ H * (((m + 1 : ℕ) : MvPolynomial (Fin 3) 𝕜) * MvPolynomial.pderiv i F) :=
    ⟨-MvPolynomial.pderiv i H, by linear_combination h2⟩
  rcases hF.prime.dvd_or_dvd h3 with h4 | h4
  · exact hdvd h4
  rcases hF.prime.dvd_or_dvd h4 with h5 | h5
  · have hu : IsUnit (((m + 1 : ℕ) : MvPolynomial (Fin 3) 𝕜)) := by
      have h6 : IsUnit ((m + 1 : ℕ) : 𝕜) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      simpa using h6.map (MvPolynomial.C (σ := Fin 3))
    exact hF.not_isUnit (isUnit_of_dvd_unit h5 hu)
  · exact not_dvd_pderiv i F hd h5

/-- The generic point of an irreducible surface that depends on all three variables. -/
lemma exists_generic_point {F : MvPolynomial (Fin 3) 𝕜} (hF : Irreducible F)
    (hd : ∀ i, MvPolynomial.pderiv i F ≠ 0) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra 𝕜 Ω) (t : Fin 3 → Ω),
      (∀ G, MvPolynomial.aeval t G = 0 ↔ F ∣ G) ∧
      (∀ i i', i ≠ i' → t i ∉ acl 𝕜 {t i'}) ∧ IsPlane 𝕜 (t 0) (t 1) := by
  have hprime : (Ideal.span {F}).IsPrime :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr hF.prime
  let R := MvPolynomial (Fin 3) 𝕜 ⧸ Ideal.span {F}
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let π : MvPolynomial (Fin 3) 𝕜 →ₐ[𝕜] R := Ideal.Quotient.mkₐ 𝕜 _
  let ι : R →ₐ[𝕜] Ω := IsScalarTower.toAlgHom 𝕜 R Ω
  have hι : Function.Injective ι := by
    have : Function.Injective ((algebraMap K Ω).comp (algebraMap R K)) :=
      (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
    intro x y hxy
    exact this (by simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]; exact hxy)
  let t : Fin 3 → Ω := fun i => ι (π (MvPolynomial.X i))
  have ht : ∀ G, MvPolynomial.aeval t G = ι (π G) := by
    intro G
    have : (MvPolynomial.aeval t : _ →ₐ[𝕜] Ω) = ι.comp π := by
      ext i; simp [t]
    rw [this]; rfl
  have hker : ∀ G, MvPolynomial.aeval t G = 0 ↔ F ∣ G := by
    intro G
    rw [ht, map_eq_zero_iff ι hι]
    change Ideal.Quotient.mk _ G = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hpair : ∀ i i', i ≠ i' → t i ∉ acl 𝕜 {t i'} := by
    intro i i' hne h
    obtain ⟨P, hP, hPt⟩ := exists_poly_of_mem_acl h
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨l, hl, hl'⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ i' := exists_third i i'
    let G : MvPolynomial (Fin 3) 𝕜 :=
      ev (algebraMap 𝕜 _) (MvPolynomial.X i') (MvPolynomial.X i) P
    have h1 : MvPolynomial.aeval t G = 0 := by
      have := map_ev_alg (MvPolynomial.aeval t : _ →ₐ[𝕜] Ω) (MvPolynomial.X i') (MvPolynomial.X i) P
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
      exact this.trans hPt
    have h2 : MvPolynomial.pderiv l G = 0 := by
      rw [der_ev, MvPolynomial.pderiv_X_of_ne hl'.symm, MvPolynomial.pderiv_X_of_ne hl.symm]; simp
    have h3 := eq_zero_of_dvd_of_pderiv hF l (hd l) ((hker G).mp h1) h2
    apply hP0
    let s : Fin 3 → 𝕜[X][X] := fun j => if j = i then X else C X
    have h4 := map_ev_alg (MvPolynomial.aeval s : _ →ₐ[𝕜] 𝕜[X][X]) (MvPolynomial.X i')
      (MvPolynomial.X i) P
    have h5 : MvPolynomial.aeval s G = 0 := by rw [h3, map_zero]
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h4
    have h6 : s i' = C X := by simp [s, hne.symm]
    have h7 : s i = X := by simp [s]
    rw [h6, h7] at h4
    have h8 : ev (algebraMap 𝕜 𝕜[X][X]) (C X) X P = P := by
      have : eval₂RingHom (algebraMap 𝕜 𝕜[X][X]) (C X) = C := by
        ext r <;> simp [Polynomial.algebraMap_apply]
      rw [ev, this, eval₂_C_X]
    rw [← h8, ← h4]; exact h5
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, t, hker, hpair, ?_, hpair 1 0 (by decide), ?_⟩
  · intro h; exact hpair 0 1 (by decide) (acl_le (Set.empty_subset _) h)
  -- the third coordinate is algebraic over the first two
  have h2 : t 2 ∈ acl 𝕜 {t 0, t 1} := by
    let s : Fin 3 → (Polynomial Ω) := ![C (t 0), C (t 1), X]
    have he : ∀ G : MvPolynomial (Fin 3) 𝕜, (MvPolynomial.aeval s G).eval (t 2) = MvPolynomial.aeval t G := by
      intro G
      have := MvPolynomial.comp_aeval_apply s (AlgHom.restrictScalars 𝕜 (Polynomial.aeval (R := Ω) (t 2))) G
      change (MvPolynomial.aeval s G).eval (t 2) = _ at this
      rw [this]; congr 2
      funext i; fin_cases i <;> simp [s]
    have hder := derivation_aeval (Derivation.restrictScalars 𝕜 (Polynomial.derivative' (R := Ω))) s F
    refine mem_acl_of_root (MvPolynomial.aeval s F) ?_ (fun i => ?_) (by rw [he, (hker F).mpr dvd_rfl])
    · intro h0
      rw [h0, map_zero] at hder
      have h3 := congrArg (Polynomial.eval (t 2)) hder
      have h4 : MvPolynomial.aeval t (MvPolynomial.pderiv 2 F) = 0 := by
        rw [← he]
        simpa [s, Fin.sum_univ_three] using h3.symm
      exact not_dvd_pderiv 2 F (hd 2) ((hker _).mp h4)
    · have : ∀ G : MvPolynomial (Fin 3) 𝕜, ∀ i, (MvPolynomial.aeval s G).coeff i ∈ acl 𝕜 {t 0, t 1} := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C r =>
          intro i
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
          split_ifs; exacts [algebraMap_mem_acl _ r, zero_mem _]
        | add p q hp hq => intro i; rw [map_add, coeff_add]; exact add_mem (hp i) (hq i)
        | mul_X p j hp =>
          intro i
          rw [map_mul, MvPolynomial.aeval_X, coeff_mul]
          refine sum_mem fun u _ => mul_mem (hp _) ?_
          fin_cases j
          · change (C (t 0)).coeff _ ∈ _
            rw [coeff_C]; split_ifs; exacts [subset_acl _ (by simp), zero_mem _]
          · change (C (t 1)).coeff _ ∈ _
            rw [coeff_C]; split_ifs; exacts [subset_acl _ (by simp), zero_mem _]
          · change (X : (Polynomial Ω)).coeff _ ∈ _
            rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]
      exact this F i
  intro ω
  obtain ⟨p, hp, hpω⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) ω
  refine mem_acl_of_root (p.map (algebraMap K Ω))
    ((Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).mpr hp) (fun i => ?_)
    (by rw [eval_map]; exact hpω)
  rw [coeff_map]
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := R) (p.coeff i)
  have h1 : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ acl 𝕜 {t 0, t 1} := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have : algebraMap K Ω (algebraMap R K (Ideal.Quotient.mk _ G)) = MvPolynomial.aeval t G := by
      rw [ht, ← IsScalarTower.algebraMap_apply R K Ω]; rfl
    rw [this]
    induction G using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact algebraMap_mem_acl _ r
    | add p q hp hq =>
      rw [map_add]
      exact add_mem (hp (by rw [ht, ← IsScalarTower.algebraMap_apply R K Ω]; rfl))
        (hq (by rw [ht, ← IsScalarTower.algebraMap_apply R K Ω]; rfl))
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem (hp (by rw [ht, ← IsScalarTower.algebraMap_apply R K Ω]; rfl)) ?_
      fin_cases j
      · exact subset_acl _ (by simp)
      · exact subset_acl _ (by simp)
      · exact h2
  rw [← hrs, map_div₀]
  exact div_mem (h1 r) (h1 s)

end generic

end Erdos104UnitCircles
