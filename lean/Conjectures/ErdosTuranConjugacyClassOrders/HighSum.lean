import Conjectures.ErdosTuranConjugacyClassOrders.Asymp
import Conjectures.ErdosTuranConjugacyClassOrders.PrimeSums

/-!
# The sum of `1 - D(tp)` over the primes from `C` on
-/

open Real Filter Topology MeasureTheory intervalIntegral

namespace ErdosTuranConjugacyClassOrders

/-- The approximate tail integral of `e^{-tu} / log u`. -/
noncomputable def highJ (t u : ℝ) : ℝ := exp (-(t * u)) / (t * log u)

section
variable {t : ℝ} (ht : 0 < t)
include ht

omit ht in
lemma hasDeriv_e (u : ℝ) : HasDerivAt (fun u => exp (-(t * u))) (-(t * exp (-(t * u)))) u :=
  (((hasDerivAt_id' u).const_mul t).fun_neg.exp).congr_deriv (by ring)

lemma hasDeriv_highJ {u : ℝ} (hu : 2 ≤ u) : HasDerivAt (fun u => -highJ t u)
    (exp (-(t * u)) / log u * (1 + 1 / (t * u * log u))) u := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < log u := log_pos (by linarith)
  refine (show HasDerivAt (fun u => -highJ t u) _ u from
    ((hasDeriv_e u).fun_div ((hasDerivAt_log hu0.ne').const_mul t)
      (by positivity)).fun_neg).congr_deriv ?_
  field_simp
  ring

/-- `∑_{C ≤ p ≤ R} (1 - D(tp))` against the approximate tail integral. -/
lemma high_sum_compare {A R L K : ℝ} (hK : 0 ≤ K) (hA : 2 ≤ A) (hAR : A ≤ R) (hL : 8 ≤ L)
    (h1 : L / 4 ≤ t * A) (h2 : L / 4 ≤ log A) (h3 : exp (-(t * A)) ≤ 1 / L) (h4 : t * R = 4 * L)
    (h5 : exp (-(t * R)) / t ≤ 1 / L)
    (hM : ∀ u ∈ Set.Icc 2 R, |pntErr u| ≤ K * R / log R ^ 3) :
    |∑ p ∈ (primesR R).filter (fun p : ℕ => A ≤ p), (1 - eulerD (t * p)) - highJ t A| ≤
      (10 + 400 * K) * (1 + highJ t A) / L := by
  have hL0 : 0 < L := by linarith
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hlA : 0 < log A := by linarith
  have hlR : L / 4 ≤ log R := h2.trans (log_le_log hA0 hAR)
  have hlR0 : 0 < log R := by linarith
  have hJ : 0 < highJ t A := by unfold highJ; positivity
  have hce : Continuous fun u => exp (-(t * u)) := by fun_prop
  have hanti : ∀ u v : ℝ, u ≤ v → exp (-(t * v)) ≤ exp (-(t * u)) := fun u v h =>
    exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left h ht.le; linarith)
  have hAb := prime_sum_compare hA hAR (fun u _ => hasDeriv_e (t := t) u)
    (by fun_prop : Continuous fun u => -(t * exp (-(t * u)))).continuousOn (exp_pos _).le
    (exp_pos _).le (Or.inr fun u _ => by have := exp_pos (-(t * u)); nlinarith)
    fun u hu => hM u ⟨hA.trans hu.1, hu.2⟩
  have hr : ∀ u ∈ Set.Icc A R, 0 ≤ 1 / (t * u * log u) ∧ 1 / (t * u * log u) ≤ 2 / L := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hlu : L / 4 ≤ log u := h2.trans (log_le_log hA0 hu.1)
    have hlu0 : 0 < log u := by linarith
    refine ⟨by positivity, ?_⟩
    have h6 : L / 4 ≤ t * u := h1.trans (by gcongr; exact hu.1)
    calc _ ≤ 1 / (L / 4 * (L / 4)) := by gcongr
      _ = 16 / L / L := by field_simp; norm_num
      _ ≤ 2 / L := by gcongr; rw [div_le_iff₀ hL0]; linarith
  have hcr : ContinuousOn (fun u => 1 / (t * u * log u)) (Set.Icc A R) := by
    refine continuousOn_const.div ?_ fun u hu => ?_
    · refine ContinuousOn.mul (by fun_prop) (continuousOn_log.mono fun u hu => ?_)
      have : 0 < u := by linarith [hu.1]
      exact this.ne'
    · have hu0 : 0 < u := by linarith [hu.1]
      have : 0 < log u := log_pos (by linarith [hu.1])
      positivity
  have hI := integral_near hA hAR (ρ := 2 / L) (by positivity) hce.continuousOn
    (fun u _ => (exp_pos _).le) (fun u hu => hasDeriv_highJ ht (hA.trans hu.1)) hcr hr
  have hJR : 0 ≤ highJ t R ∧ highJ t R ≤ 1 / L := by
    refine ⟨by unfold highJ; positivity, ?_⟩
    unfold highJ
    rw [← div_div]
    exact (div_le_self (by positivity) (by linarith)).trans h5
  have hE : 2 * (K * R / log R ^ 3) * (exp (-(t * A)) + exp (-(t * R))) ≤
      256 * K * highJ t A / L := by
    have e : exp (-(t * A)) = highJ t A * (t * log A) := by unfold highJ; field_simp
    calc _ ≤ 2 * (K * R / log R ^ 3) * (exp (-(t * A)) + exp (-(t * A))) := by
          have := hanti A R hAR
          gcongr
      _ = 4 * (K * R / log R ^ 3) * (highJ t A * (t * log A)) := by rw [← e]; ring
      _ ≤ 4 * (K * R / log R ^ 3) * (highJ t A * (t * log R)) := by gcongr
      _ = 4 * K * highJ t A * (t * R) / log R ^ 2 := by field_simp
      _ ≤ 4 * K * highJ t A * (4 * L) / (L / 4) ^ 2 := by rw [h4]; gcongr
      _ = _ := by field_simp; ring
  set T := (primesR R).filter (fun p : ℕ => A ≤ p) with hT
  set S1 := ∑ p ∈ primesIoc A R, exp (-(t * p)) with hS1
  set S0 := ∑ p ∈ T, exp (-(t * p)) with hS0
  have hS01 : S1 ≤ S0 ∧ S0 ≤ S1 + 1 / L := by
    have hsub : primesIoc A R ⊆ T := fun p hp => by
      rw [mem_primesIoc hA0.le] at hp
      rw [hT, Finset.mem_filter, mem_primesR]
      exact ⟨hp.2, hp.1.le⟩
    have hsub2 : T ⊆ insert ⌊A⌋₊ (primesIoc A R) := fun p hp => by
      rw [hT, Finset.mem_filter, mem_primesR] at hp
      rw [Finset.mem_insert, mem_primesIoc hA0.le]
      rcases hp.2.eq_or_lt with h | h
      · left; rw [h, Nat.floor_natCast]
      · exact Or.inr ⟨h, hp.1⟩
    refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (exp_pos _).le, ?_⟩
    by_cases hin : ⌊A⌋₊ ∈ T
    · have hfl : A ≤ (⌊A⌋₊ : ℝ) := (Finset.mem_filter.1 hin).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => (exp_pos _).le).trans ?_
      rw [Finset.sum_insert (by
        rw [mem_primesIoc hA0.le]; rintro ⟨h, -⟩; linarith [Nat.floor_le hA0.le])]
      have := (hanti _ _ hfl).trans h3
      linarith
    · have : S0 ≤ S1 := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        rcases Finset.mem_insert.1 (hsub2 hp) with h | h
        · exact absurd (h ▸ hp) hin
        · exact h) fun _ _ _ => (exp_pos _).le
      have : 0 < 1 / L := by positivity
      linarith
  have hD : |∑ p ∈ T, (1 - eulerD (t * p)) - S0| ≤ 2 / L * S0 := by
    rw [hS0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hpA : A ≤ p := (Finset.mem_filter.1 hp).2
    have h6 : 1 ≤ t * p := by
      have : t * A ≤ t * p := by gcongr
      linarith
    have h7 := one_sub_eulerD_near h6
    have h8 := (hanti _ _ hpA).trans h3
    have h9 := exp_pos (-(t * (p : ℝ)))
    rw [abs_of_nonneg (by linarith [h7.1])]
    calc _ ≤ 2 * exp (-(t * p)) * exp (-(t * p)) := by linarith [h7.2]
      _ ≤ 2 * (1 / L) * exp (-(t * p)) := by gcongr
      _ = _ := by ring
  set h := highJ t A with hh
  have hLinv : 0 < 1 / L := by positivity
  have hb3 : 2 / L * (-highJ t R - -h) ≤ 2 * h / L := by
    rw [div_mul_eq_mul_div]; gcongr; linarith [hJR.1]
  have hT1 : |S0 - h| ≤ (2 + 2 * h + 256 * K * h) / L := by
    have a1 := (abs_le.1 (hAb.trans hE))
    have a2 := (abs_le.1 (hI.trans hb3))
    have e : (2 + 2 * h + 256 * K * h) / L = 1 / L + 1 / L + 2 * h / L +
        256 * K * h / L := by ring
    rw [e, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hJR.1, hJR.2, hS01.1, hS01.2]
  have hS0le : S0 ≤ h + (2 + 2 * h + 256 * K * h) / 8 := by
    have a1 := (abs_le.1 hT1).2
    have : (2 + 2 * h + 256 * K * h) / L ≤ (2 + 2 * h + 256 * K * h) / 8 := by gcongr
    linarith
  calc _ ≤ |∑ p ∈ T, (1 - eulerD (t * p)) - S0| + |S0 - h| := abs_sub_le _ _ _
    _ ≤ 2 / L * (h + (2 + 2 * h + 256 * K * h) / 8) + (2 + 2 * h + 256 * K * h) / L := by
        refine add_le_add (hD.trans ?_) hT1
        gcongr
    _ = (5 / 2 + 9 / 2 * h + 320 * K * h) / L := by ring
    _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg hK hJ.le]

end

end ErdosTuranConjugacyClassOrders
