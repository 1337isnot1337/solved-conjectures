import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Erdos301Density.Bounds

/-!
# Erdős 301 density: the upper limit and the logarithmic mean (Sections 1–3)
-/

namespace Erdos301Density

open Finset Filter Topology

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

include hP in
/-- The comparison inequality between a finite divisor bound and a compatible larger one. -/
theorem gap (M M' : ℕ) (hM : 0 < M) (hM' : 0 < M') (T : Finset ℕ)
    (hT : ∀ b ∈ T, IsBase M b ∧ b ≠ 0)
    (hmul : ∀ b ∈ T, ∀ a ∈ M.divisors, b * a ∣ M')
    (hcov : ∀ n, 1 ≤ n → n ∣ M' → ∃ b ∈ T, b ∣ n ∧ (n / b) ∣ M) (Z : ℕ) :
    Dfac M' * ∑ t ∈ Finset.Icc 1 Z,
        ((∑ b ∈ T, (gM P M (t / b) : ℝ)) - gM P M' t) / ((t : ℝ) * (t + 1)) ≤
      Bbound P M - Bbound P M' := by
  set X := M * M' + Z + 1 with hX
  set W : ℕ → ℝ := fun t => ∑ b ∈ T, (gM P M (t / b) : ℝ) with hW
  have hTdvd : ∀ b ∈ T, b ∣ M' := by
    intro b hb
    have := hmul b hb 1 (Nat.mem_divisors.2 ⟨one_dvd _, hM.ne'⟩)
    rwa [mul_one] at this
  have hnonneg : ∀ t, 0 ≤ W t - gM P M' t := by
    intro t
    have h := G_le_sum hP (· ∣ M) (· ∣ M') T
      (fun b hb => Nat.pos_of_ne_zero (hT b hb).2) hcov t
    have h' : (gM P M' t : ℝ) ≤ W t := by
      simp only [hW, gM]; exact_mod_cast h
    linarith
  have hW0 : W 0 - gM P M' 0 = 0 := by
    simp [hW, gM, G_zero]
  have hPsi : Psi X (fun t => W t - gM P M' t) =
      (∑ b ∈ T, 1 / (b : ℝ)) * PhiM P M - PhiM P M' := by
    rw [Psi_sub, hW, Psi_sum, Psi_gM hP M' hM' (by rw [hX]; nlinarith)]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 : 0 < b := Nat.pos_of_ne_zero (hT b hb).2
    rw [Psi_div (fun t => (gM P M t : ℝ)) hb0]
    rw [Psi_gM hP M hM]
    · ring
    · rw [Nat.le_div_iff_mul_le hb0]
      have := Nat.le_of_dvd hM' (hTdvd b hb)
      rw [hX]; nlinarith
  have hsum := sum_le_Psi (fun t => W t - gM P M' t) hW0 hnonneg
    (show Z < X by rw [hX]; omega)
  rw [hPsi] at hsum
  have hD' := Dfac_pos M'
  have hcompat := compat M M' hM.ne' hM'.ne' T hT hmul
  have hPhi := PhiM_nonneg hP M
  calc Dfac M' * ∑ t ∈ Finset.Icc 1 Z, (W t - gM P M' t) / ((t : ℝ) * (t + 1))
      ≤ Dfac M' * ((∑ b ∈ T, 1 / (b : ℝ)) * PhiM P M - PhiM P M') := by gcongr
    _ = (Dfac M' * ∑ b ∈ T, 1 / (b : ℝ)) * PhiM P M - Bbound P M' := by
        unfold Bbound PhiM; ring
    _ ≤ Dfac M * PhiM P M - Bbound P M' := by gcongr
    _ = Bbound P M - Bbound P M' := by unfold Bbound PhiM; ring

/-- The larger modulus `M'` used for a cutoff `Z`. -/
noncomputable def Mbig (M Z : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE Z, p ^ ((M.factorization p + 1) * (Z + 1) - 1)

theorem Mbig_ne_zero (M Z : ℕ) : Mbig M Z ≠ 0 := by
  unfold Mbig
  apply Finset.prod_ne_zero_iff.2
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

theorem Mbig_factorization (M Z p : ℕ) :
    (Mbig M Z).factorization p =
      if p ∈ Nat.primesLE Z then (M.factorization p + 1) * (Z + 1) - 1 else 0 := by
  unfold Mbig
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  rw [Finset.sum_apply']
  by_cases hp : p ∈ Nat.primesLE Z
  · rw [ite_eq_left hp, Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primesLE hp).factorization_pow]; simp
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primesLE hq).factorization_pow]
      simp [hqp]
    · intro h; exact absurd hp h
  · rw [ite_eq_right hp, Finset.sum_eq_zero]
    intro q hq
    rw [(Nat.prime_of_mem_primesLE hq).factorization_pow]
    have : q ≠ p := fun h => hp (h ▸ hq)
    simp [this]

theorem dvd_Mbig (M Z n : ℕ) (hn : 1 ≤ n) (hnZ : n ≤ Z) : n ∣ Mbig M Z := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (Mbig_ne_zero M Z)]
  intro p
  rw [Mbig_factorization]
  by_cases hpn : p.Prime ∧ p ∣ n
  · have hpZ : p ∈ Nat.primesLE Z :=
      Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd (by omega) hpn.2).trans hnZ, hpn.1⟩
    rw [ite_eq_left hpZ]
    have h1 := Nat.factorization_lt p (by omega : n ≠ 0)
    have : Z ≤ (M.factorization p + 1) * (Z + 1) - 1 := by
      have : Z + 1 ≤ (M.factorization p + 1) * (Z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  · have : n.factorization p = 0 := by
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hpn ⟨hp, h⟩)
      · exact Nat.factorization_eq_zero_of_not_prime n hp
    rw [this]; exact Nat.zero_le _

theorem mul_dvd_Mbig {M Z b a : ℕ} (hM : 0 < M) (hMZ : M ≤ Z) (hb : IsBase M b)
    (hbd : b ∣ Mbig M Z) (ha : a ∣ M) : b * a ∣ Mbig M Z := by
  have hb0 : b ≠ 0 := fun h => Mbig_ne_zero M Z (by rw [h] at hbd; exact Nat.eq_zero_of_zero_dvd hbd)
  have ha0 : a ≠ 0 := fun h => hM.ne' (by rw [h] at ha; exact Nat.eq_zero_of_zero_dvd ha)
  have hfb := (Nat.factorization_le_iff_dvd hb0 (Mbig_ne_zero M Z)).2 hbd
  have hfa := (Nat.factorization_le_iff_dvd ha0 hM.ne').2 ha
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hb0 ha0) (Mbig_ne_zero M Z)]
  intro p
  rw [Nat.factorization_mul hb0 ha0, Finsupp.coe_add, Pi.add_apply]
  have h1 := hfb p
  have h2 := hfa p
  rw [Mbig_factorization] at h1 ⊢
  by_cases hp : p ∈ Nat.primesLE Z
  · rw [ite_eq_left hp] at h1 ⊢
    obtain ⟨k, hk⟩ := hb p
    set e := M.factorization p
    rw [hk] at h1 ⊢
    have hw : (e + 1) * (Z + 1) = (e + 1) * Z + e + 1 := by ring
    have hk' : k ≤ Z := by
      have h3 : (e + 1) * k < (e + 1) * (Z + 1) := by
        have : 0 < (e + 1) * (Z + 1) := by positivity
        omega
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    have h4 : (e + 1) * k ≤ (e + 1) * Z := Nat.mul_le_mul_left _ hk'
    generalize (e + 1) * k = u at *
    generalize (e + 1) * Z = v at *
    generalize (e + 1) * (Z + 1) = w at *
    omega
  · rw [ite_eq_right hp] at h1 ⊢
    have : M.factorization p = 0 := by
      by_contra hc
      have hpM : p ∈ M.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hc
      apply hp
      exact Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hpM).trans hMZ,
        Nat.prime_of_mem_primeFactors hpM⟩
    omega

theorem primeFactors_Mbig (M Z : ℕ) (hZ : 1 ≤ Z) : (Mbig M Z).primeFactors = Nat.primesLE Z := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Mbig_factorization]
  by_cases hp : p ∈ Nat.primesLE Z
  · rw [ite_eq_left hp]
    simp only [hp, iff_true]
    have : Z + 1 ≤ (M.factorization p + 1) * (Z + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rw [ite_eq_right hp]; simp [hp]

include hP in
/-- The key inequality of Sections 2–3: for `Z ≥ max(M, 2)`,
`∑_{t ≤ Z} (F_M(t) - f(t)) / (t (t+1)) ≤ (B_M - C) e⁴ (1 + log Z)`. -/
theorem main_ineq (M : ℕ) (hM : 0 < M) (Z : ℕ) (hMZ : M ≤ Z) (hZ : 2 ≤ Z) :
    ∑ t ∈ Finset.Icc 1 Z, (FM P M t - fmax P t) / ((t : ℝ) * (t + 1)) ≤
      (Bbound P M - Cinf P) * (Real.exp 4 * (1 + Real.log Z)) := by
  classical
  set M' := Mbig M Z
  have hM' : 0 < M' := Nat.pos_of_ne_zero (Mbig_ne_zero M Z)
  set T := (M'.divisors).filter (IsBase M)
  have hT : ∀ b ∈ T, IsBase M b ∧ b ≠ 0 := by
    intro b hb
    simp only [T, Finset.mem_filter, Nat.mem_divisors] at hb
    refine ⟨hb.2, fun h => ?_⟩
    rw [h] at hb; exact hM'.ne' (Nat.eq_zero_of_zero_dvd hb.1.1)
  have hmul : ∀ b ∈ T, ∀ a ∈ M.divisors, b * a ∣ M' := by
    intro b hb a ha
    simp only [T, Finset.mem_filter, Nat.mem_divisors] at hb
    exact mul_dvd_Mbig hM hMZ hb.2 hb.1.1 (Nat.mem_divisors.1 ha).1
  have hcov : ∀ n, 1 ≤ n → n ∣ M' → ∃ b ∈ T, b ∣ n ∧ (n / b) ∣ M := by
    intro n hn hnd
    obtain ⟨a, haM, han, hb⟩ := decomp_exists M n hM.ne' (by omega)
    refine ⟨n / a, ?_, Nat.div_dvd_of_dvd han, ?_⟩
    · simp only [T, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨(Nat.div_dvd_of_dvd han).trans hnd, hM'.ne'⟩, hb⟩
    · rw [Nat.div_div_self han (by omega)]; exact haM
  have hg := gap hP M M' hM hM' T hT hmul hcov Z
  have heq : ∀ t ∈ Finset.Icc 1 Z, ((∑ b ∈ T, (gM P M (t / b) : ℝ)) - gM P M' t) =
      FM P M t - fmax P t := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    congr 1
    · unfold FM
      symm
      apply Finset.sum_subset
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        simp only [T, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨dvd_Mbig M Z b hb.1.1 (hb.1.2.trans ht.2), hM'.ne'⟩, hb.2⟩
      · intro b hb hnb
        simp only [T, Finset.mem_filter, Nat.mem_divisors] at hb
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnb
        have hb0 : 1 ≤ b := Nat.pos_of_ne_zero (hT b (by simp [T, hb])).2
        have hbt : t < b := by
          by_contra hc
          exact hnb ⟨hb0, by omega⟩ hb.2
        rw [Nat.div_eq_of_lt hbt, gM, G_zero, Nat.cast_zero]
    · rw [fmax_eq_G, gM]
      congr 1
      apply G_congr
      intro n hn hnt
      simp only [iff_true]
      exact dvd_Mbig M Z n hn (hnt.trans ht.2)
  rw [Finset.sum_congr rfl (fun t ht => by rw [heq t ht])] at hg
  have hC := Cinf_le hP M' hM'
  have hD : Real.exp (-4) / (1 + Real.log Z) ≤ Dfac M' := by
    have h1 := prod_ge Z hZ
    have h2 := prod_le_Dfac M'
    rw [primeFactors_Mbig M Z (by omega)] at h2
    linarith
  have hL : 0 < 1 + Real.log Z := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z) : (1 : ℝ) ≤ Z)
    linarith
  have hd0 : 0 < Real.exp (-4) / (1 + Real.log Z) := by positivity
  set S := ∑ t ∈ Finset.Icc 1 Z, (FM P M t - fmax P t) / ((t : ℝ) * (t + 1))
  have hBC : 0 ≤ Bbound P M - Cinf P := by have := Cinf_le hP M hM; linarith
  have hinv : Real.exp 4 * (1 + Real.log Z) = 1 / (Real.exp (-4) / (1 + Real.log Z)) := by
    rw [one_div_div, Real.exp_neg]; field_simp
  rw [hinv, mul_one_div, le_div_iff₀ hd0]
  rcases le_or_gt S 0 with hS | hS
  · nlinarith
  · calc S * (Real.exp (-4) / (1 + Real.log Z)) ≤ S * Dfac M' := by gcongr
      _ = Dfac M' * S := by ring
      _ ≤ Bbound P M - Bbound P M' := hg
      _ ≤ Bbound P M - Cinf P := by linarith

/-- If `a n → 0` with `a ≥ 0`, then `(∑_{n ≤ N} a n / n) / log N → 0`. -/
theorem log_cesaro {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a n / n) / Real.log N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 ha) (η / 4) (by positivity)
  set C₀ := ∑ n ∈ Finset.range n₀, a n
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 <| (tendsto_atTop.1 hlog) (max 1 (4 * (C₀ + 1) / η + 1))
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hlN := hN₁ N hN1
  have hlogpos : 1 ≤ Real.log N := le_of_max_le_left hlN
  have hlogC : 4 * (C₀ + 1) / η < Real.log N := by
    have := le_of_max_le_right hlN; linarith
  have hlogpos' : 0 < Real.log N := by linarith
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, a n / n :=
    Finset.sum_nonneg (fun n _ => div_nonneg (ha0 n) (Nat.cast_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nonneg hlogpos'.le),
    div_lt_iff₀ hlogpos']
  have hsplit : ∀ n ∈ Finset.Icc 1 N, a n / n ≤
      (if n < n₀ then a n else 0) + (η / 4) * (1 / (n : ℝ)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    split_ifs with h
    · have : a n / n ≤ a n := div_le_self (ha0 n) hn'
      have : 0 ≤ (η / 4) * (1 / (n : ℝ)) := by positivity
      linarith
    · have h1 : a n < η / 4 := by
        have := hn₀ n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] at this
        exact this
      have : a n / n ≤ (η / 4) / n := div_le_div_of_nonneg_right h1.le (by positivity)
      rw [zero_add, mul_one_div]; exact this
  have h1 := Finset.sum_le_sum hsplit
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : ∑ n ∈ Finset.Icc 1 N, (if n < n₀ then a n else 0) ≤ C₀ := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_range.2 hn.2
    · intro n _ _; exact ha0 n
  have h3 : ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg (fun n _ => ha0 n)
  have h4 : C₀ < η / 4 * Real.log N := by
    rw [div_lt_iff₀ hη] at hlogC; nlinarith
  nlinarith

include hP in
theorem fmax_le_self (x : ℕ) : fmax P x ≤ x := by
  rw [fmax_eq_G]; exact G_le hP _ x

include hP in
/-- The logarithmic mean of `|f(n)/n - C|` tends to zero. -/
theorem log_mean_tendsto :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n) /
      Real.log N) atTop (𝓝 0) := by
  set K := 2 * Real.exp 4 + 1 with hK
  have hKpos : 0 < K := by positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M, hM, hMB⟩ := exists_Bbound_lt (P := P) (ε := η / (8 * K)) (by positivity)
  set δ := Bbound P M - Cinf P
  have hδ0 : 0 ≤ δ := by have := Cinf_le hP M hM; simp only [δ]; linarith
  have hδ : δ < η / (8 * K) := by simp only [δ]; linarith
  -- the Cesàro part
  have hconv : Tendsto (fun n : ℕ => |FM P M n / n - Bbound P M|) atTop (𝓝 0) := by
    have := (FM_tendsto hP M hM).sub_const (Bbound P M)
    rw [sub_self] at this
    simpa using this.abs
  have hces := log_cesaro (fun n => abs_nonneg _) hconv
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hces) (η / 2) (by positivity)
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 <| (tendsto_atTop.1 hlog) 1
  refine ⟨max (max N₀ N₁) (max M 3), fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hNM : M ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
  have hlog1 : 1 ≤ Real.log N := hN₁ N hNN₁
  have hlogpos : 0 < Real.log N := by linarith
  have hces' := hN₀ N hNN₀
  rw [Real.dist_eq, sub_zero] at hces'
  have hces'' : (∑ n ∈ Finset.Icc 1 N, |FM P M n / n - Bbound P M| / n) / Real.log N < η / 2 := by
    have := le_abs_self ((∑ n ∈ Finset.Icc 1 N, |FM P M n / n - Bbound P M| / n) / Real.log N)
    linarith
  rw [div_lt_iff₀ hlogpos] at hces''
  have hmain := main_ineq hP M hM N hNM (by omega)
  -- pointwise bound
  have hpt : ∀ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n ≤
      2 * ((FM P M n - fmax P n) / ((n : ℝ) * (n + 1))) +
      |FM P M n / n - Bbound P M| / n + δ * (1 / (n : ℝ)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hFf : (fmax P n : ℝ) ≤ FM P M n := fmax_le_FM hP M hM n
    have htri : |(fmax P n : ℝ) / n - Cinf P| ≤
        (FM P M n - fmax P n) / n + |FM P M n / n - Bbound P M| + δ := by
      have e : (fmax P n : ℝ) / n - Cinf P =
          -((FM P M n - fmax P n) / n) + (FM P M n / n - Bbound P M) + δ := by
        simp only [δ]; field_simp; ring
      rw [e]
      have h1 : 0 ≤ (FM P M n - fmax P n) / n := div_nonneg (by linarith) hn0.le
      calc |-((FM P M n - fmax P n) / n) + (FM P M n / n - Bbound P M) + δ|
          ≤ |-((FM P M n - fmax P n) / n) + (FM P M n / n - Bbound P M)| + |δ| := abs_add_le _ _
        _ ≤ |-((FM P M n - fmax P n) / n)| + |FM P M n / n - Bbound P M| + |δ| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg, abs_of_nonneg h1, abs_of_nonneg hδ0]
    have hw : (FM P M n - fmax P n) / n / n ≤ 2 * ((FM P M n - fmax P n) / ((n : ℝ) * (n + 1))) := by
      have hnn : 0 ≤ FM P M n - fmax P n := by linarith
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
      have e1 : (FM P M n - fmax P n) / n / n = (FM P M n - fmax P n) * (1 / ((n : ℝ) * n)) := by
        field_simp
      have e2 : 2 * ((FM P M n - fmax P n) / ((n : ℝ) * (n + 1))) =
          (FM P M n - fmax P n) * (2 / ((n : ℝ) * (n + 1))) := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ hnn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc |(fmax P n : ℝ) / n - Cinf P| / n
        ≤ ((FM P M n - fmax P n) / n + |FM P M n / n - Bbound P M| + δ) / n :=
          div_le_div_of_nonneg_right htri hn0.le
      _ = (FM P M n - fmax P n) / n / n + |FM P M n / n - Bbound P M| / n + δ * (1 / n) := by
          field_simp
      _ ≤ _ := by linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hharm : ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hlhs0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n :=
    Finset.sum_nonneg (fun n _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlhs0 hlogpos.le), div_lt_iff₀ hlogpos]
  have hA : 2 * ∑ t ∈ Finset.Icc 1 N, (FM P M t - fmax P t) / ((t : ℝ) * (t + 1)) ≤
      2 * (δ * (Real.exp 4 * (1 + Real.log N))) := by linarith
  have hB : δ * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ≤ δ * (1 + Real.log N) :=
    mul_le_mul_of_nonneg_left hharm hδ0
  have hlog2 : 1 + Real.log N ≤ 2 * Real.log N := by linarith
  have hC : 2 * (δ * (Real.exp 4 * (1 + Real.log N))) + δ * (1 + Real.log N) ≤
      2 * K * δ * Real.log N := by
    have : 2 * (δ * (Real.exp 4 * (1 + Real.log N))) + δ * (1 + Real.log N) =
        K * δ * (1 + Real.log N) := by simp only [hK]; ring
    rw [this]
    have : 0 ≤ K * δ := by positivity
    nlinarith
  have hD : 2 * K * δ * Real.log N ≤ η / 4 * Real.log N := by
    have : 2 * K * δ ≤ η / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hδ; nlinarith
    exact mul_le_mul_of_nonneg_right this hlogpos.le
  nlinarith

include hP in
/-- Theorem (i): `limsup f(n)/n = C`, in elementary form. -/
theorem eventually_le_and_frequently_ge {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, (fmax P n : ℝ) / n ≤ Cinf P + ε) ∧
      (∃ᶠ n : ℕ in atTop, Cinf P - ε ≤ (fmax P n : ℝ) / n) := by
  constructor
  · obtain ⟨M, hM, hMB⟩ := exists_Bbound_lt (P := P) (ε := ε / 2) (by positivity)
    filter_upwards [eventually_fmax_le hP M hM (ε := ε / 2) (by positivity)] with n hn
    linarith
  · rw [Filter.frequently_iff_neBot]
    by_contra hcon
    rw [Filter.not_neBot] at hcon
    have hev : ∀ᶠ n : ℕ in atTop, (fmax P n : ℝ) / n < Cinf P - ε := by
      have : {n : ℕ | Cinf P - ε ≤ (fmax P n : ℝ) / n}ᶜ ∈ atTop := by
        rw [← Filter.inf_principal_eq_bot]; exact hcon
      filter_upwards [this] with n hn
      have hn' : ¬ (Cinf P - ε ≤ (fmax P n : ℝ) / n) := hn
      exact lt_of_not_ge hn'
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
    set C₀ := ∑ n ∈ Finset.range n₀, ε / (n : ℝ)
    have hlm := log_mean_tendsto hP
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hlm) (ε / 2) (by positivity)
    have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 <| (tendsto_atTop.1 hlog) (max 1 (2 * (|C₀| + 1) / ε + 1))
    set N := max N₀ (max N₁ 3)
    have hNN₀ : N₀ ≤ N := le_max_left _ _
    have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have hl := hN₁ N hNN₁
    have hlog1 : 1 ≤ Real.log N := le_of_max_le_left hl
    have hlogC : 2 * (|C₀| + 1) / ε < Real.log N := by have := le_of_max_le_right hl; linarith
    have hlogpos : 0 < Real.log N := by linarith
    have h1 := hN₀ N hNN₀
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : ∑ n ∈ Finset.Icc 1 N, ε / (n : ℝ) - C₀ ≤
        ∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n := by
      have : ∀ n ∈ Finset.Icc 1 N, ε / (n : ℝ) - (if n < n₀ then ε / (n : ℝ) else 0) ≤
          |(fmax P n : ℝ) / n - Cinf P| / n := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
        split_ifs with h
        · rw [sub_self]; positivity
        · rw [sub_zero]
          apply div_le_div_of_nonneg_right _ hn0.le
          have := hn₀ n (by omega)
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      have h3 := Finset.sum_le_sum this
      rw [Finset.sum_sub_distrib] at h3
      have h4 : ∑ n ∈ Finset.Icc 1 N, (if n < n₀ then ε / (n : ℝ) else 0) ≤ C₀ := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          exact Finset.mem_range.2 hn.2
        · intro n _ _; positivity
      linarith
    have hH : Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by
      have := log_add_one_le_harmonic N
      rw [harmonic_eq_sum_Icc] at this
      push_cast at this
      have h5 : Real.log N ≤ Real.log (N + 1) :=
        Real.log_le_log (by have : (3 : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _) : 3 ≤ N)
                            linarith) (by linarith)
      simpa [one_div] using h5.trans this
    have h6 : ε * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, ε / (n : ℝ) := by
      rw [show ∑ n ∈ Finset.Icc 1 N, ε / (n : ℝ) = ε * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) by
        rw [Finset.mul_sum]; congr 1; ext; ring]
      exact mul_le_mul_of_nonneg_left hH hε.le
    have h7 : (∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n) / Real.log N < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) h1
    rw [div_lt_iff₀ hlogpos] at h7
    have h8 : |C₀| + 1 < ε / 2 * Real.log N := by
      rw [div_lt_iff₀ hε] at hlogC; nlinarith
    have := le_abs_self C₀
    nlinarith

include hP in
/-- Theorem (i): `limsup_{n → ∞} f(n)/n = C`. -/
theorem limsup_eq : Filter.limsup (fun n : ℕ => (fmax P n : ℝ) / n) atTop = Cinf P := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (fmax P n : ℝ) / n) := by
    refine ⟨1, ?_⟩
    simp only [eventually_map]
    filter_upwards with n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : (fmax P n : ℝ) ≤ n := by exact_mod_cast fmax_le_self hP n
      rw [div_le_one (by exact_mod_cast h)]; exact this
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (fmax P n : ℝ) / n) := by
    apply Filter.isCoboundedUnder_le_of_le atTop (x := 0)
    intro n; positivity
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact Filter.limsup_le_of_le hcobdd (eventually_le_and_frequently_ge hP hε).1
  · apply le_of_forall_pos_le_add
    intro ε hε
    have := Filter.le_limsup_of_frequently_le (eventually_le_and_frequently_ge hP hε).2 hbdd
    linarith

end Erdos301Density
