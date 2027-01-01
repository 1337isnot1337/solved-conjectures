import Conjectures.QuinticSquares.IdealSeries
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ComputeDegree

/-!
# Primes modulo which `-1` is a square

The sum of the inverse norms of the odd primes `𝔭` of `K` with `-1` a square modulo `𝔭`
diverges.  This follows from the pole of the zeta function of `K(i)`.
-/

namespace QuinticSquares

open NumberField Filter Topology nonZeroDivisors Module

variable {K : Type*} [Field K] [NumberField K]

/-- An odd prime ideal modulo which `-1` is a square. -/
structure IsGood (p : (Ideal (𝓞 K))⁰) : Prop where
  prime : Prime (p : Ideal (𝓞 K))
  odd : (2 : 𝓞 K) ∉ (p : Ideal (𝓞 K))
  sq : ∃ x : 𝓞 K, x ^ 2 + 1 ∈ (p : Ideal (𝓞 K))

theorem two_le_nrm {p : (Ideal (𝓞 K))⁰} (hp : Prime (p : Ideal (𝓞 K))) : 2 ≤ nrm p := by
  have h1 : Ideal.absNorm (p : Ideal (𝓞 K)) ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors p
  have h2 : Ideal.absNorm (p : Ideal (𝓞 K)) ≠ 1 := fun h ↦
    hp.not_isUnit (Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 h))
  have : 2 ≤ Ideal.absNorm (p : Ideal (𝓞 K)) := by omega
  rw [nrm]; exact_mod_cast this

/-- The zeta function is bounded in terms of its prime sums. -/
theorem zeta_le_of_primes {s B : ℝ} (hs : 1 < s)
    (hB : ∀ S : Finset (primes K), ∑ p ∈ S, nrm (p : (Ideal (𝓞 K))⁰) ^ (-s) ≤ B) :
    idealL (K := K) (fun _ ↦ 1) s ≤ Real.exp (2 * B) := by
  have h1 := euler_ideal (K := K) 1 (fun I ↦ by simp) hs
  have hL : 0 ≤ idealL (K := K) (fun _ ↦ 1) s :=
    tsum_nonneg fun I ↦ by
      rw [one_mul]; exact Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _
  have h2 : ∀ S : Finset (primes K), idealL (K := K) (fun _ ↦ 1) s * Real.exp (-(2 * B)) ≤
      idealL (fun I ↦ (1 : (Ideal (𝓞 K))⁰ →* ℝ) I) s *
        ∏ p ∈ S, (1 - (1 : (Ideal (𝓞 K))⁰ →* ℝ) p * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s)) := by
    intro S
    simp only [MonoidHom.one_apply, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ hL
    calc Real.exp (-(2 * B)) ≤ Real.exp (∑ p ∈ S, -(2 * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s))) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          have := hB S
          gcongr
      _ = ∏ p ∈ S, Real.exp (-(2 * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s))) := Real.exp_sum _ _
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p _ ↦ ?_
          have h3 := two_le_nrm p.2
          have h4 : nrm (p : (Ideal (𝓞 K))⁰) ^ (-s) ≤ 1 / 2 := by
            calc nrm (p : (Ideal (𝓞 K))⁰) ^ (-s) ≤ nrm (p : (Ideal (𝓞 K))⁰) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (nrm (p : (Ideal (𝓞 K))⁰))⁻¹ := Real.rpow_neg_one _
              _ ≤ 1 / 2 := by rw [one_div]; gcongr
          have h5 : 0 ≤ nrm (p : (Ideal (𝓞 K))⁰) ^ (-s) := Real.rpow_nonneg (by linarith) _
          set x := nrm (p : (Ideal (𝓞 K))⁰) ^ (-s)
          -- `exp(-2x) ≤ 1/(1+2x) ≤ 1-x` on `[0,1/2]`
          have h6 := Real.add_one_le_exp (2 * x)
          rw [Real.exp_neg]
          rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
          refine le_trans ?_ h6
          rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
  have h3 : idealL (K := K) (fun _ ↦ 1) s * Real.exp (-(2 * B)) ≤ 1 :=
    ge_of_tendsto' h1 h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at h3
  exact h3

section Extension

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

/-- The prime of `K` below a prime of `E`. -/
noncomputable def below (P : primes E) : primes K :=
  have hP : Prime (P : Ideal (𝓞 E)) := P.2
  have _h1 : (P : Ideal (𝓞 E)).IsPrime := Ideal.isPrime_of_prime hP
  have h2 : (P : Ideal (𝓞 E)).under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot _ hP.ne_zero
  ⟨⟨(P : Ideal (𝓞 E)).under (𝓞 K), mem_nonZeroDivisors_of_ne_zero h2⟩,
    (Ideal.prime_iff_isPrime h2).2 inferInstance⟩

/-- At most `[E : K]` primes of `E` lie above a given prime of `K`. -/
theorem card_fiber (S : Finset (primes E)) (p : primes K) [DecidableEq (primes K)] :
    (S.filter fun P ↦ below P = p).card ≤ finrank K E := by
  classical
  have hp : (p : Ideal (𝓞 K)).IsPrime := Ideal.isPrime_of_prime p.2
  have hm : (p : Ideal (𝓞 K)).IsMaximal := hp.isMaximal p.2.ne_zero
  have : Fintype ((p : Ideal (𝓞 K)).primesOver (𝓞 E)) :=
    (IsDedekindDomain.primesOver_finite (p : Ideal (𝓞 K)) (𝓞 E)).fintype
  have h1 := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 K) (S := 𝓞 E) (p : Ideal (𝓞 K))
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E] at h1
  rw [← h1]
  have h2 : ∀ q : (p : Ideal (𝓞 K)).primesOver (𝓞 E),
      1 ≤ q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) := by
    intro q
    have := q.2.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
  refine le_trans ?_ (Finset.sum_le_sum fun q _ ↦ h2 q)
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  refine le_trans (Finset.card_le_card_of_injOn (fun P ↦ (P : Ideal (𝓞 E)))
    (t := Finset.univ.image fun q : (p : Ideal (𝓞 K)).primesOver (𝓞 E) ↦ q.1) ?_ ?_)
    Finset.card_image_le
  · intro P hP
    have h3 := (Finset.mem_filter.1 hP).2
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨⟨(P : Ideal (𝓞 E)), Ideal.isPrime_of_prime P.2, ⟨by rw [← h3]; rfl⟩⟩,
        Finset.mem_univ _, rfl⟩)
  · intro P _ Q _ h
    exact Subtype.ext (Subtype.ext h)

/-- A prime of `E` is above a good prime or an even prime, or its norm is at least a square. -/
theorem trichotomy_below {j : 𝓞 E} (hj : j ^ 2 = -1) (P : primes E) :
    IsGood (below (K := K) P : (Ideal (𝓞 K))⁰) ∨
      (2 : 𝓞 K) ∈ ((below (K := K) P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∨
      nrm (below (K := K) P : (Ideal (𝓞 K))⁰) ^ 2 ≤ nrm (P : (Ideal (𝓞 E))⁰) := by
  have hP : (P : Ideal (𝓞 E)).IsPrime := Ideal.isPrime_of_prime P.2
  have hPm : (P : Ideal (𝓞 E)).IsMaximal := hP.isMaximal P.2.ne_zero
  set p := below (K := K) P with hpdef
  have hp : (p : Ideal (𝓞 K)).IsPrime := Ideal.isPrime_of_prime p.2
  have hm : (p : Ideal (𝓞 K)).IsMaximal := hp.isMaximal p.2.ne_zero
  have hlies : (P : Ideal (𝓞 E)).LiesOver (p : Ideal (𝓞 K)) := ⟨rfl⟩
  have h1 := Ideal.absNorm_pow_inertiaDeg (p : Ideal (𝓞 K)) (P : Ideal (𝓞 E))
  have h2 := Ideal.inertiaDeg_pos (P : Ideal (𝓞 E)) (𝓞 K)
  rcases Nat.lt_or_ge 1 ((P : Ideal (𝓞 E)).inertiaDeg (𝓞 K)) with h3 | h3
  · right; right
    have h4 := two_le_nrm p.2
    have h5 : nrm (P : (Ideal (𝓞 E))⁰) = nrm (p : (Ideal (𝓞 K))⁰) ^
        (P : Ideal (𝓞 E)).inertiaDeg (𝓞 K) := by
      simp only [nrm]; rw [← h1]; push_cast; rfl
    rw [h5]
    exact pow_le_pow_right₀ (by linarith) h3
  · by_cases h4 : (2 : 𝓞 K) ∈ (p : Ideal (𝓞 K))
    · exact Or.inr (Or.inl h4)
    refine Or.inl ⟨p.2, h4, ?_⟩
    have h5 : (P : Ideal (𝓞 E)).inertiaDeg (𝓞 K) = 1 := by omega
    rw [Ideal.inertiaDeg_eq_of_isMaximal (p : Ideal (𝓞 K)) (P : Ideal (𝓞 E))] at h5
    let _ : Field (𝓞 K ⧸ (p : Ideal (𝓞 K))) := Ideal.Quotient.field _
    let _ : Field (𝓞 E ⧸ (P : Ideal (𝓞 E))) := Ideal.Quotient.field _
    obtain ⟨y, hy⟩ := (finrank_eq_one_iff_of_nonzero' (1 : 𝓞 E ⧸ (P : Ideal (𝓞 E)))
      one_ne_zero).1 h5 (Ideal.Quotient.mk _ j)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, ?_⟩
    have h6 : Ideal.Quotient.mk (P : Ideal (𝓞 E)) (algebraMap (𝓞 K) (𝓞 E) x) =
        Ideal.Quotient.mk _ j := by
      rw [← hy, Algebra.smul_def, mul_one]; rfl
    change x ^ 2 + 1 ∈ (P : Ideal (𝓞 E)).under (𝓞 K)
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_one, map_add,
      map_pow, h6, ← map_pow, hj]
    simp

end Extension

theorem finite_even : {p : primes K | (2 : 𝓞 K) ∈ (p : Ideal (𝓞 K))}.Finite := by
  have h2 : Ideal.span {(2 : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact two_ne_zero
  have h1 := (Ideal.finite_factors h2)
  refine Set.Finite.of_finite_image (f := fun p : primes K ↦
    (⟨(p : Ideal (𝓞 K)), Ideal.isPrime_of_prime p.2, p.2.ne_zero⟩ :
      IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (h1.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)
  · intro p _ q _ h
    exact Subtype.ext (Subtype.ext (congrArg (fun v ↦ v.asIdeal) h))

/-- A square root of `-1` exists in an extension of degree at most two. -/
theorem exists_ext (K : Type*) [Field K] [NumberField K] :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ finrank K E ≤ 2 ∧
      ∃ j : E, j ^ 2 = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) two_pos
  have hpoly : Polynomial.aeval z (Polynomial.X ^ 2 + 1 : Polynomial K) = 0 := by simp [hz]
  have hne : (Polynomial.X ^ 2 + 1 : Polynomial K).natDegree = 2 := by compute_degree!
  have hint : IsIntegral K z := ⟨_, by monicity!, hpoly⟩
  refine ⟨IntermediateField.adjoin K {z}, IntermediateField.adjoin.finiteDimensional hint, ?_,
    ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩, Subtype.ext hz⟩
  rw [IntermediateField.adjoin.finrank hint, ← hne]
  have h0 : (Polynomial.X ^ 2 + 1 : Polynomial K) ≠ 0 := by
    intro h; rw [h] at hne; simp at hne
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K z hpoly) h0

/-- The sum of the inverse norms of the good primes diverges. -/
theorem good_diverges (K : Type*) [Field K] [NumberField K] (B : ℝ) :
    ¬ ∀ S : Finset (primes K), (∀ p ∈ S, IsGood (p : (Ideal (𝓞 K))⁰)) →
      ∑ p ∈ S, (nrm (p : (Ideal (𝓞 K))⁰))⁻¹ ≤ B := by
  classical
  intro hB
  obtain ⟨E, hfin, hdeg, j, hj⟩ := exists_ext K
  have : NumberField E := NumberField.of_module_finite K E
  have hjint : IsIntegral ℤ j := by
    refine ⟨Polynomial.X ^ 2 + 1, by monicity!, ?_⟩
    simp [hj]
  let j' : 𝓞 E := ⟨j, hjint⟩
  have hj' : j' ^ 2 = -1 := by
    exact RingOfIntegers.ext hj
  have hpos : ∀ p : primes K, 0 < nrm (p : (Ideal (𝓞 K))⁰) := fun p ↦ by
    have := two_le_nrm p.2; linarith
  let g₁ : primes K → ℝ := fun p ↦ if IsGood (p : (Ideal (𝓞 K))⁰) then
    (nrm (p : (Ideal (𝓞 K))⁰))⁻¹ else 0
  let g₂ : primes K → ℝ := fun p ↦ if (2 : 𝓞 K) ∈ (p : Ideal (𝓞 K)) then 1 else 0
  let g₃ : primes K → ℝ := fun p ↦ nrm (p : (Ideal (𝓞 K))⁰) ^ (-2 : ℝ)
  have hg₁ : ∀ p, 0 ≤ g₁ p := fun p ↦ by
    have := hpos p
    simp only [g₁]; split_ifs <;> positivity
  have hg₂ : ∀ p, 0 ≤ g₂ p := fun p ↦ by simp only [g₂]; split_ifs <;> norm_num
  have hg₃ : ∀ p, 0 ≤ g₃ p := fun p ↦ Real.rpow_nonneg (hpos p).le _
  have hsum₃ : Summable g₃ := (summable_nrm K one_lt_two).comp_injective Subtype.val_injective
  have hbound : ∀ T : Finset (primes K), ∑ p ∈ T, (g₁ p + g₂ p + g₃ p) ≤
      B + (finite_even (K := K)).toFinset.card + ∑' p, g₃ p := by
    intro T
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ ?_) (hsum₃.sum_le_tsum T fun p _ ↦ hg₃ p)
    · simp only [g₁]
      rw [← Finset.sum_filter]
      exact hB _ fun p hp ↦ (Finset.mem_filter.1 hp).2
    · simp only [g₂]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card fun p hp ↦ by
        simpa using (Finset.mem_filter.1 hp).2
  refine not_bounded_zeta E (Real.exp (2 * (2 * (B + (finite_even (K := K)).toFinset.card +
    ∑' p, g₃ p)))) fun s hs _ ↦ zeta_le_of_primes hs fun S ↦ ?_
  have hterm : ∀ P ∈ S, nrm (P : (Ideal (𝓞 E))⁰) ^ (-s) ≤
      g₁ (below P) + g₂ (below P) + g₃ (below P) := by
    intro P _
    have h1 := two_le_nrm P.2
    have hp := hpos (below P)
    have h2 : nrm (P : (Ideal (𝓞 E))⁰) ^ (-s) ≤ (nrm (P : (Ideal (𝓞 E))⁰))⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 := hg₁ (below P)
    have h4 := hg₂ (below P)
    have h5 := hg₃ (below P)
    have hle : nrm (below (K := K) P : (Ideal (𝓞 K))⁰) ≤ nrm (P : (Ideal (𝓞 E))⁰) := by
      have hP : (P : Ideal (𝓞 E)).IsPrime := Ideal.isPrime_of_prime P.2
      have hlies : (P : Ideal (𝓞 E)).LiesOver
        ((below (K := K) P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := ⟨rfl⟩
      have h6 := Ideal.absNorm_pow_inertiaDeg
        ((below (K := K) P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) (P : Ideal (𝓞 E))
      have h7 := Ideal.inertiaDeg_pos (P : Ideal (𝓞 E)) (𝓞 K)
      have h8 : nrm (P : (Ideal (𝓞 E))⁰) = nrm (below (K := K) P : (Ideal (𝓞 K))⁰) ^
          (P : Ideal (𝓞 E)).inertiaDeg (𝓞 K) := by
        simp only [nrm]; rw [← h6]; push_cast; rfl
      rw [h8]
      exact le_self_pow₀ (one_le_nrm _) h7.ne'
    rcases trichotomy_below (K := K) hj' P with h | h | h
    · have : g₁ (below P) = (nrm (below (K := K) P : (Ideal (𝓞 K))⁰))⁻¹ := ite_eq_left h
      have h6 : (nrm (P : (Ideal (𝓞 E))⁰))⁻¹ ≤ (nrm (below (K := K) P : (Ideal (𝓞 K))⁰))⁻¹ := by
        gcongr
      linarith
    · have : g₂ (below P) = 1 := ite_eq_left h
      have h6 : (nrm (P : (Ideal (𝓞 E))⁰))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have : g₃ (below P) = (nrm (below (K := K) P : (Ideal (𝓞 K))⁰) ^ 2)⁻¹ := by
        simp only [g₃]; rw [Real.rpow_neg hp.le]; norm_cast
      have h6 : (nrm (P : (Ideal (𝓞 E))⁰))⁻¹ ≤
          (nrm (below (K := K) P : (Ideal (𝓞 K))⁰) ^ 2)⁻¹ := by gcongr
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comp (fun p ↦ g₁ p + g₂ p + g₃ p) below]
  refine le_trans (Finset.sum_le_sum (g := fun p ↦ 2 * (g₁ p + g₂ p + g₃ p)) fun p _ ↦ ?_) ?_
  · rw [nsmul_eq_mul]
    have h1 : ((S.filter fun P ↦ below P = p).card : ℝ) ≤ 2 := by
      exact_mod_cast (card_fiber S p).trans hdeg
    exact mul_le_mul_of_nonneg_right h1 (by linarith [hg₁ p, hg₂ p, hg₃ p])
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbound _) two_pos.le

end QuinticSquares
