import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirichlet series over the nonzero ideals of a number field
-/

namespace QuinticSquares

open NumberField Filter Topology nonZeroDivisors Module

section Monoid

variable {M : Type*} [CommMonoid M]

/-- The Euler product of a completely multiplicative absolutely summable function, in the form
`(∑ F(a)) ∏_{p ∈ S} (1 - F(p)) → 1`. -/
theorem euler_limit (F : M →* ℝ) (hF : Summable fun a ↦ ‖F a‖) (P : Set M)
    (inj : ∀ p ∈ P, Function.Injective (p * ·))
    (hprime : ∀ p ∈ P, ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hdis : ∀ p ∈ P, ∀ q ∈ P, p ∣ q → p = q)
    (hunit : ∀ a, (∀ p ∈ P, ¬ p ∣ a) ↔ a = 1) :
    Tendsto (fun S : Finset P ↦ (∑' a, F a) * ∏ p ∈ S, (1 - F p)) atTop (𝓝 1) := by
  classical
  let R : Finset P → M → ℝ := fun S a ↦ if ∀ p ∈ S, ¬ (p : M) ∣ a then F a else 0
  have hsum : ∀ T : M → Prop, [DecidablePred T] → Summable fun a ↦ if T a then F a else 0 := by
    intro T _
    refine Summable.of_norm_bounded hF fun a ↦ ?_
    split_ifs
    · exact le_rfl
    · simp
  have key : ∀ S : Finset P, (∑' a, F a) * ∏ p ∈ S, (1 - F p) = ∑' a, R S a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [R]
    | insert q S hq ih =>
      rw [Finset.prod_insert hq, mul_left_comm, ih]
      have h1 : ∀ a, R S a = R (insert q S) a +
          if (q : M) ∣ a ∧ ∀ p ∈ S, ¬ (p : M) ∣ a then F a else 0 := by
        intro a
        simp only [R, Finset.forall_mem_insert]
        by_cases h : (q : M) ∣ a <;> simp [h]
      have h2 : (∑' a, if (q : M) ∣ a ∧ ∀ p ∈ S, ¬ (p : M) ∣ a then F a else 0) =
          F q * ∑' a, R S a := by
        rw [← tsum_mul_left, ← (inj q q.2).tsum_eq]
        · refine tsum_congr fun b ↦ ?_
          have h3 : (∀ p ∈ S, ¬ (p : M) ∣ q * b) ↔ ∀ p ∈ S, ¬ (p : M) ∣ b := by
            refine forall₂_congr fun p hp ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ h.mul_left _⟩
            rcases hprime p p.2 _ _ h with h | h
            · exact absurd (Subtype.ext (hdis p p.2 q q.2 h)) fun e ↦ hq (e ▸ hp)
            · exact h
          simp only [R, h3, dvd_mul_right, true_and, map_mul, mul_ite, mul_zero]
        · intro a ha
          have h4 : (q : M) ∣ a := by
            by_contra h; exact ha (by simp [h])
          obtain ⟨b, rfl⟩ := h4
          exact ⟨b, rfl⟩
      have h3 : ∑' a, R S a = ∑' a, R (insert q S) a + F q * ∑' a, R S a := by
        rw [← h2, ← (hsum _).tsum_add (hsum _)]
        exact tsum_congr h1
      linear_combination h3
  simp_rw [key]
  have hlim : ∑' a : M, (if a = 1 then F a else 0) = 1 := by
    rw [tsum_ite_eq]; simp
  rw [← hlim]
  refine tendsto_tsum_of_dominated_convergence hF (fun a ↦ ?_) (Eventually.of_forall fun S a ↦ ?_)
  · by_cases ha : a = 1
    · subst ha
      refine tendsto_const_nhds.congr fun S ↦ ?_
      have : ∀ p ∈ S, ¬ (p : M) ∣ 1 := fun p _ ↦ (hunit 1).2 rfl p p.2
      simp only [R, ite_true]
      rw [ite_eq_left this]
    · have : ∃ p ∈ P, p ∣ a := by
        by_contra h; push Not at h; exact ha ((hunit a).1 h)
      obtain ⟨p, hp, hpa⟩ := this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {⟨p, hp⟩}] with S hS
      simp only [R]
      rw [ite_eq_right ha, ite_eq_right]
      intro h
      exact h ⟨p, hp⟩ (hS (Finset.mem_singleton_self _)) hpa
  · simp only [R]
    split_ifs
    · exact le_rfl
    · simp

end Monoid

section Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- The norm of a nonzero ideal, as a real number. -/
noncomputable def nrm {K : Type*} [Field K] [NumberField K] (I : (Ideal (𝓞 K))⁰) : ℝ :=
  Ideal.absNorm (I : Ideal (𝓞 K))

variable {K}

set_option linter.unusedSectionVars false

theorem one_le_nrm (I : (Ideal (𝓞 K))⁰) : 1 ≤ nrm I := by
  have : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  rw [nrm]; exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem nrm_mul (I J : (Ideal (𝓞 K))⁰) : nrm (I * J) = nrm I * nrm J := by
  simp [nrm]

variable (K)

theorem count_eq {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} := by
  refine Nat.card_congr ⟨fun I ↦ ⟨⟨I, ?_⟩, I.2⟩, fun I ↦ ⟨I.1, I.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  have := I.2
  rw [h] at this
  exact hn (by simpa using this.symm)

theorem hasSum_fiber (s : ℝ) (n : ℕ) :
    HasSum (fun I : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} ↦ nrm I.1 ^ (-s))
      (if n = 0 then 0 else Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} *
        (n : ℝ) ^ (-s)) := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = 0} :=
      ⟨fun I ↦ Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1 I.2⟩
    simp
  · rw [ite_eq_right hn, count_eq K hn]
    have hfin : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} := by
      have := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
      exact Finite.of_injective
        (fun I ↦ (⟨I.1, I.2⟩ : {I : Ideal (𝓞 K) | Ideal.absNorm I = n}))
        fun I J h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h))
    have := Fintype.ofFinite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n}
    convert hasSum_fintype _ using 1
    rw [Nat.card_eq_fintype_card, Finset.sum_congr rfl fun I _ ↦ by rw [nrm, I.2],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem term_eq (s : ℝ) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s n =
      ((if n = 0 then 0 else Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} *
        (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg]
    simp [div_eq_mul_inv]

theorem summable_iff (s : ℝ) : (Summable fun I : (Ideal (𝓞 K))⁰ ↦ nrm I ^ (-s)) ↔
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  let e := Equiv.sigmaFiberEquiv fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))
  rw [← e.summable_iff, summable_sigma_of_nonneg (f := (fun I ↦ nrm I ^ (-s)) ∘ e) fun _ ↦
    Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _]
  have h1 : LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s =
      fun n ↦ _ := funext (term_eq K s)
  rw [LSeriesSummable, h1, Complex.summable_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun n ↦ (hasSum_fiber K s n).summable, ?_⟩⟩
  · exact h.2.congr fun n ↦ (hasSum_fiber K s n).tsum_eq
  · exact h.congr fun n ↦ (hasSum_fiber K s n).tsum_eq.symm

theorem zeta_eq {s : ℝ} (h : Summable fun I : (Ideal (𝓞 K))⁰ ↦ nrm I ^ (-s)) :
    dedekindZeta K s = ((∑' I : (Ideal (𝓞 K))⁰, nrm I ^ (-s) : ℝ) : ℂ) := by
  let e := Equiv.sigmaFiberEquiv fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))
  have h0 := (e.summable_iff.2 h).tsum_sigma' fun n ↦ (hasSum_fiber K s n).summable
  rw [← e.tsum_eq]
  erw [h0]
  rw [Complex.ofReal_tsum, dedekindZeta, LSeries]
  refine tsum_congr fun n ↦ ?_
  rw [term_eq]
  exact congrArg _ (hasSum_fiber K s n).tsum_eq.symm

/-- Absolute convergence for `s > 1`, and divergence at the pole. -/
theorem summable_nrm {s : ℝ} (hs : 1 < s) : Summable fun I : (Ideal (𝓞 K))⁰ ↦ nrm I ^ (-s) := by
  have h1 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (b₂ := 0) (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨t, ht, ht1, hts⟩ := (h1.and (Ioo_mem_nhdsGT hs)).exists
  have h2 : dedekindZeta K t ≠ 0 := right_ne_zero_of_mul ht
  have h3 : LSeriesSummable
      (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) t := by
    by_contra h
    exact h2 (tsum_eq_zero_of_not_summable h)
  refine Summable.of_nonneg_of_le (fun I ↦ Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _)
    (fun I ↦ ?_) ((summable_iff K t).2 h3)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_nrm I) (by linarith)

/-- The Dirichlet series of a function on ideals. -/
noncomputable def idealL {K : Type*} [Field K] [NumberField K] (ψ : (Ideal (𝓞 K))⁰ → ℝ)
    (s : ℝ) : ℝ := ∑' I, ψ I * nrm I ^ (-s)

theorem not_bounded_zeta (B : ℝ) : ¬ ∀ s : ℝ, 1 < s → s ≤ 2 →
    idealL (K := K) (fun _ ↦ 1) s ≤ B := by
  intro h
  have h1 := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have h2 : Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ ↦ (s - 1) * B) (𝓝[>] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ (s - 1) * B) (𝓝 1) (𝓝 ((1 - 1) * B)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
      rw [sub_self, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Ioo_mem_nhdsGT (one_lt_two (α := ℝ))] with s hs
    have h4 := summable_nrm K hs.1
    rw [zeta_eq K h4, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have := h s hs.1 hs.2.le
      simp only [idealL, one_mul] at this
      exact mul_le_mul_of_nonneg_left this (by linarith [hs.1])
    · exact mul_nonneg (by linarith [hs.1])
        (tsum_nonneg fun I ↦ Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _)
  have := tendsto_nhds_unique h1 h2
  exact dedekindZeta_residue_ne_zero K (by exact_mod_cast this)

/-- The set of nonzero prime ideals. -/
def primes : Set (Ideal (𝓞 K))⁰ := {p | Prime (p : Ideal (𝓞 K))}

variable {K}


theorem dvd_coe {I J : (Ideal (𝓞 K))⁰} : I ∣ J ↔ (I : Ideal (𝓞 K)) ∣ J :=
  nonZeroDivisors_dvd_iff_dvd_coe

/-- Euler products over the prime ideals. -/
theorem euler_ideal (ψ : (Ideal (𝓞 K))⁰ →* ℝ) (hψ : ∀ I, |ψ I| ≤ 1) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S : Finset (primes K) ↦
      idealL ψ s * ∏ p ∈ S, (1 - ψ p * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s))) atTop (𝓝 1) := by
  let F : (Ideal (𝓞 K))⁰ →* ℝ :=
    { toFun := fun I ↦ ψ I * nrm I ^ (-s)
      map_one' := by simp [nrm]
      map_mul' := fun I J ↦ by
        rw [map_mul, nrm_mul, Real.mul_rpow (zero_le_one.trans (one_le_nrm _))
          (zero_le_one.trans (one_le_nrm _))]; ring }
  refine euler_limit F ?_ (primes K) ?_ ?_ ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_) (summable_nrm K hs)
    have h0 : 0 ≤ nrm I ^ (-s) := Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _
    change ‖ψ I * nrm I ^ (-s)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (hψ I)
  · intro p _ a b h
    have : (p : Ideal (𝓞 K)) * a = p * b := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero p.2) this)
  · intro p hp a b h
    rw [dvd_coe, dvd_coe]; rw [dvd_coe] at h
    exact hp.dvd_or_dvd h
  · intro p hp q hq h
    rw [dvd_coe] at h
    exact Subtype.ext (associated_iff_eq.1 (hp.associated_of_dvd hq h))
  · intro a
    constructor
    · intro h
      by_contra ha
      have h1 : ¬ IsUnit (a : Ideal (𝓞 K)) := by
        rw [Ideal.isUnit_iff]; intro h2; exact ha (Subtype.ext (by simpa using h2))
      obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor h1 (nonZeroDivisors.ne_zero a.2)
      exact h ⟨p, mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩ hp.prime (dvd_coe.2 hpa)
    · rintro rfl p hp h
      rw [dvd_coe] at h
      exact hp.not_isUnit (isUnit_of_dvd_one h)

end Ideals

end QuinticSquares
