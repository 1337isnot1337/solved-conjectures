import Conjectures.BrownCameronStability.Threshold
import Mathlib.Analysis.SpecificLimits.Normed

/-! Eventual estimates along the tuned orders `n_k`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset Filter Topology

namespace BrownCameronStability

variable {ρ lam : ℝ}

/-- The polynomial-times-geometric sequence `k^3 ρ^k`. -/
noncomputable def uSeq (ρ : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ 3 * ρ ^ k

lemma uSeq_tendsto (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Tendsto (uSeq ρ) atTop (𝓝 0) := by
  have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := ρ)
    (by rw [abs_of_pos hρ0]; exact hρ1)
  exact this

lemma ev_uSeq_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, uSeq ρ k ≤ δ :=
  (uSeq_tendsto hρ0 hρ1).eventually (ge_mem_nhds hδ)

lemma pow_le_uSeq (hρ0 : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) : ρ ^ k ≤ uSeq ρ k := by
  unfold uSeq
  have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  nlinarith [pow_pos hρ0 k]

lemma pow_shift (hρ0 : 0 < ρ) {a k : ℕ} (hak : a ≤ k) : ρ ^ (k - a) = ρ ^ k / ρ ^ a := by
  rw [eq_div_iff (pow_pos hρ0 a).ne', ← pow_add, Nat.sub_add_cancel hak]

/-- `ρ^{2(k-1)} ρ^2 = ρ^{2k}`. -/
lemma R_mul_sq (ρ : ℝ) {k : ℕ} (hk : 1 ≤ k) : ρ ^ (2 * (k - 1)) * ρ ^ 2 = ρ ^ (2 * k) := by
  rw [← pow_add]; congr 1; omega

lemma R_le (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ρ ^ (2 * (k - 1)) ≤ uSeq ρ k / ρ ^ 2 := by
  rw [le_div_iff₀ (by positivity), R_mul_sq ρ hk]
  calc ρ ^ (2 * k) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    _ ≤ uSeq ρ k := pow_le_uSeq hρ0 hk

/-- Eventually `R = ρ^{2(k-1)}` is at most any positive constant. -/
lemma ev_R_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ρ ^ (2 * (k - 1)) ≤ δ := by
  filter_upwards [ev_uSeq_le hρ0 hρ1 (show 0 < δ * ρ ^ 2 by positivity),
    eventually_ge_atTop 1] with k hk hk1
  calc ρ ^ (2 * (k - 1)) ≤ uSeq ρ k / ρ ^ 2 := R_le hρ0 hρ1.le hk1
    _ ≤ δ * ρ ^ 2 / ρ ^ 2 := div_le_div_of_nonneg_right hk (by positivity)
    _ = δ := by field_simp

/-- Constants of the two-sided threshold estimate. -/
noncomputable def cLo (lam : ℝ) : ℝ := min 1 lam / Real.exp 1
noncomputable def cHi (lam : ℝ) : ℝ := max 1 lam + 1

lemma cLo_pos (hlam : 0 < lam) : 0 < cLo lam := by
  unfold cLo; apply div_pos (lt_min one_pos hlam) (Real.exp_pos 1)

lemma cHi_pos : 0 < cHi lam := by
  unfold cHi; have := le_max_left 1 lam; linarith

/-- The basic eventual facts about `n_k`. -/
lemma ev_basic (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) :
    ∀ᶠ k : ℕ in atTop, 12 ≤ k ∧ k < nk (ρ ^ 4) lam k ∧
      cLo lam * k ≤ nk (ρ ^ 4) lam k * ρ ^ (2 * (k - 1)) ∧
      (nk (ρ ^ 4) lam k : ℝ) * ρ ^ (2 * (k - 1)) ≤ cHi lam * k ∧
      2 * k ≤ nk (ρ ^ 4) lam k := by
  have hc := cLo_pos hlam
  filter_upwards [eventually_ge_atTop 12, ev_R_le hρ0 hρ1 (show 0 < lam / 2 by positivity),
    ev_R_le hρ0 hρ1 (show 0 < cLo lam / 2 by positivity),
    ev_R_le hρ0 hρ1 (show (0 : ℝ) < 1 by norm_num)] with k hk12 hRlam hRc hR1
  have hk1 : 1 ≤ k := by omega
  set N := nk (ρ ^ 4) lam k with hN
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 < R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨hkN, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1
  -- lower estimate
  have hlow : cLo lam * k ≤ N * R := by
    have := nk_lower hρ0 hρ1.le hlam hk1
    rw [← hN, ← hR] at this
    unfold cLo
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
    linarith
  -- k < N
  have hlt : k < N := by
    rcases Nat.lt_or_eq_of_le hkN with h | h
    · exact h
    · exfalso
      rw [← h] at hmu
      unfold mu at hmu
      rw [Nat.choose_self, Nat.cast_one, one_mul, pow_choose_two_eq, ← hR] at hmu
      have : R ^ k ≤ R := by
        calc R ^ k ≤ R ^ 1 := pow_le_pow_of_le_one hR0.le (by linarith) hk1
          _ = R := pow_one R
      linarith
  refine ⟨hk12, hlt, hlow, ?_, ?_⟩
  · have := nk_upper hρ0 hρ1.le hlam hk1 hlt
    rw [← hN, ← hR] at this
    unfold cHi
    nlinarith
  · have h2 : cLo lam * k ≤ N * (cLo lam / 2) := le_trans hlow
      (mul_le_mul_of_nonneg_left hRc (by positivity))
    have : (2 * k : ℝ) ≤ N := by nlinarith
    exact_mod_cast this

lemma ev_ratios (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      (nk (ρ ^ 4) lam k : ℝ) ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k) ∧
      (k : ℝ) ≤ (1 + η) * ((k : ℝ) - 2) ∧ (k : ℝ) ≤ (1 + η) * ((k : ℝ) - 1) ∧
      (nk (ρ ^ 4) lam k : ℝ) - k + 3 ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k + 1) ∧
      (nk (ρ ^ 4) lam k : ℝ) - k + 2 ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k + 1) := by
  have hc := cLo_pos hlam
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (1 + η) / η)
  filter_upwards [ev_basic hρ0 hρ1 hlam, eventually_ge_atTop K,
    ev_R_le hρ0 hρ1 (show 0 < η * cLo lam / (1 + η) by positivity)] with k hb hkK hR
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1))
  have hR0 : 0 < R := by positivity
  have hkK' : (K : ℝ) ≤ k := by exact_mod_cast hkK
  have hkge : 2 * (1 + η) ≤ η * k := by
    have := le_trans hK hkK'
    rw [div_le_iff₀ hη] at this; linarith
  have h2k' : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
  have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1+η) k ≤ η N
    have h1 : (1 + η) * (k : ℝ) * cLo lam ≤ (1 + η) * (N * R) := by
      have := mul_le_mul_of_nonneg_left hlow (show (0:ℝ) ≤ 1 + η by linarith)
      linarith
    have h2 : (1 + η) * (N * R) ≤ N * (η * cLo lam) := by
      have := mul_le_mul_of_nonneg_left hR (show (0:ℝ) ≤ N by positivity)
      rw [mul_div_assoc', le_div_iff₀ (by linarith)] at this
      linarith
    have : (1 + η) * (k : ℝ) ≤ η * N := by
      have := le_trans h1 h2
      have h3 : ((1 + η) * k - η * N) * cLo lam ≤ 0 := by linarith
      by_contra hcon
      push Not at hcon
      have : 0 < ((1 + η) * k - η * N) * cLo lam := mul_pos (by linarith) hc
      linarith
    linarith
  · nlinarith
  · nlinarith
  · have : (2 : ℝ) ≤ η * ((N : ℝ) - k + 1) := by nlinarith
    linarith
  · have : (1 : ℝ) ≤ η * ((N : ℝ) - k + 1) := by nlinarith
    linarith

/-- Shorthand for the means at the tuned order. -/
noncomputable def mk (ρ lam : ℝ) (k h : ℕ) : ℝ := mu (nk (ρ ^ 4) lam k) h (ρ ^ 4)

lemma mk_nonneg (ρ lam : ℝ) (hρ0 : 0 < ρ) (k h : ℕ) : 0 ≤ mk ρ lam k h := by
  unfold mk mu; positivity

lemma ev_mu_k (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, lam ≤ mk ρ lam k k ∧ mk ρ lam k k ≤ lam * (1 + η) := by
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hη] with k hb hr
  obtain ⟨hk12, hlt, -, -, -⟩ := hb
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1
  refine ⟨hmu, ?_⟩
  have hmin := nk_min (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1 hlt
  have hpred := mu_pred_n (nk (ρ ^ 4) lam k) k (ρ ^ 4) hlt
  unfold mk
  set N := nk (ρ ^ 4) lam k
  have hNk : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hlt
    linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h1 : mu N k (ρ ^ 4) * ((N : ℝ) - k) ≤ lam * N := by
    rw [hpred]; exact mul_le_mul_of_nonneg_right hmin.le hN0
  have h2 := hr.1
  have hm0 : 0 ≤ mu N k (ρ ^ 4) := by unfold mu; positivity
  nlinarith

lemma ev_mu_succ (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, mk ρ lam k (k + 1) ≤ δ := by
  have hC := cHi_pos (lam := lam)
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_mu_k hρ0 hρ1 hlam one_pos,
    ev_uSeq_le hρ0 hρ1 (show 0 < δ / (2 * lam * cHi lam) by positivity)] with k hb hmk hu
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  have hk1 : 1 ≤ k := by omega
  have hrat := mu_ratio N (k + 1) (ρ ^ 4) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hrat
  unfold mk
  set R := ρ ^ (2 * (k - 1)) with hR
  have hpow : (ρ ^ 4) ^ k = ρ ^ (2 * k + 2) * R := by
    rw [hR, ← pow_mul, ← pow_add]; congr 1; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hNk : (N : ℝ) - (k + 1 : ℕ) + 1 ≤ N := by push_cast; linarith
  have hm0 : 0 ≤ mu N k (ρ ^ 4) := by unfold mu; positivity
  have hmk' : mu N k (ρ ^ 4) ≤ 2 * lam := by
    have := hmk.2; unfold mk at this; linarith
  have hρk : ρ ^ (2 * k + 2) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have hρku : ρ ^ k ≤ uSeq ρ k := pow_le_uSeq hρ0 hk1
  -- μ_{k+1} (k+1) = μ_k q^k (N-k) ≤ 2λ ρ^{2k+2} (N R) ≤ 2 λ ρ^k C k
  have hNk0 : (0 : ℝ) ≤ (N : ℝ) - (k + 1 : ℕ) + 1 := by
    have : (k : ℝ) < N := by exact_mod_cast hlt
    push_cast; linarith
  have key : mu N (k + 1) (ρ ^ 4) * (k + 1 : ℕ) ≤ 2 * lam * cHi lam * k * uSeq ρ k := by
    rw [← hrat, hpow]
    calc mu N k (ρ ^ 4) * (ρ ^ (2 * k + 2) * R) * ((N : ℝ) - (k + 1 : ℕ) + 1)
        ≤ (2 * lam) * (ρ ^ (2 * k + 2) * R) * N := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmk' (by positivity)) hNk hNk0
            (by positivity)
      _ = 2 * lam * ρ ^ (2 * k + 2) * (N * R) := by ring
      _ ≤ 2 * lam * ρ ^ (2 * k + 2) * (cHi lam * k) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ 2 * lam * uSeq ρ k * (cHi lam * k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left (hρk.trans hρku) (by positivity)
      _ = 2 * lam * cHi lam * k * uSeq ρ k := by ring
  have hm1 : 0 ≤ mu N (k + 1) (ρ ^ 4) := by unfold mu; positivity
  have hk' : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  rw [hk'] at key
  have hu' : 2 * lam * cHi lam * uSeq ρ k ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at hu; linarith
  nlinarith

lemma ev_mu_chain (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ k : ℕ in atTop, M ≤ mk ρ lam k (k - 1) ∧ mk ρ lam k (k - 1) ≤ mk ρ lam k (k - 2) ∧
      mk ρ lam k (k - 2) ≤ mk ρ lam k (k - 3) := by
  have hC := cHi_pos (lam := lam)
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_mu_k hρ0 hρ1 hlam one_pos,
    ev_R_le hρ0 hρ1 (show 0 < lam / (cHi lam * M) by positivity),
    ev_uSeq_le hρ0 hρ1 (show 0 < ρ ^ 10 / (2 * cHi lam) by positivity)] with k hb hmk hR hu
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hRdef
  have hR0 : 0 < R := by positivity
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkN : (k : ℝ) < N := by exact_mod_cast hlt
  unfold mk
  have hm : ∀ h, 0 ≤ mu N h (ρ ^ 4) := fun h => by unfold mu; positivity
  -- a small factor: C1 ρ^{2k-6} ≤ 1/2 and C1 ρ^{2k-10} ≤ 1/2
  have hρk : ρ ^ k ≤ uSeq ρ k := pow_le_uSeq hρ0 hk1
  have hsmall : ∀ a, a ≤ 10 → cHi lam * ρ ^ (2 * k - a) ≤ 1 / 2 := by
    intro a ha
    have h1 : ρ ^ (2 * k - a) ≤ ρ ^ (k - 10) := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    rw [pow_shift hρ0 (by omega : 10 ≤ k)] at h1
    have h2 : ρ ^ k / ρ ^ 10 ≤ 1 / (2 * cHi lam) := by
      rw [div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hu
      have : ρ ^ k * (2 * cHi lam) ≤ ρ ^ 10 := by nlinarith
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    have := le_trans h1 h2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- (1) lower bound for μ_{k-1}
  have r1 := mu_ratio N k (ρ ^ 4) hk1 hlt.le
  have hq1 : (ρ ^ 4) ^ (k - 1) = R * R := by rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
  have hmuk := hmk.1
  unfold mk at hmuk
  refine ⟨?_, ?_, ?_⟩
  · -- μ_{k-1} R R (N-k+1) = μ_k k ≥ λ k and R (N-k+1) ≤ C k
    have hb1 : R * ((N : ℝ) - k + 1) ≤ cHi lam * k := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : R * ((N : ℝ) - k + 1) ≤ R * N :=
        mul_le_mul_of_nonneg_left (by linarith) hR0.le
      linarith
    have h1 : lam * k ≤ mu N (k - 1) (ρ ^ 4) * R * (cHi lam * k) := by
      calc lam * k ≤ mu N k (ρ ^ 4) * k := mul_le_mul_of_nonneg_right hmuk hkpos.le
        _ = mu N (k - 1) (ρ ^ 4) * R * (R * ((N : ℝ) - k + 1)) := by rw [← r1, hq1]; ring
        _ ≤ mu N (k - 1) (ρ ^ 4) * R * (cHi lam * k) :=
            mul_le_mul_of_nonneg_left hb1 (mul_nonneg (hm _) hR0.le)
    have h2 : lam ≤ mu N (k - 1) (ρ ^ 4) * R * cHi lam := by
      have : lam * k ≤ (mu N (k - 1) (ρ ^ 4) * R * cHi lam) * k := by linarith
      exact le_of_mul_le_mul_right this hkpos
    have h3 : R * (cHi lam * M) ≤ lam := by
      rw [le_div_iff₀ (by positivity)] at hR; linarith
    by_contra hcon
    push Not at hcon
    have : mu N (k - 1) (ρ ^ 4) * R * cHi lam < M * R * cHi lam := by
      apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcon hR0) hC
    nlinarith
  · -- μ_{k-2} q^{k-2} (N-k+2) = μ_{k-1} (k-1), and q^{k-2}(N-k+2) ≤ k-1
    have r2 := mu_ratio N (k - 1) (ρ ^ 4) (by omega) (by omega)
    have e2 : k - 1 - 1 = k - 2 := by omega
    rw [e2] at r2
    have hq2 : (ρ ^ 4) ^ (k - 2) = R * ρ ^ (2 * k - 6) := by
      rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hc1] at r2
    have hbr : (ρ ^ 4) ^ (k - 2) * ((N : ℝ) - ((k : ℝ) - 1) + 1) ≤ (k : ℝ) - 1 := by
      rw [hq2]
      have hs := hsmall 6 (by norm_num)
      have hN' : (N : ℝ) - ((k : ℝ) - 1) + 1 ≤ N := by
        have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
        linarith
      have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      calc R * ρ ^ (2 * k - 6) * ((N : ℝ) - ((k : ℝ) - 1) + 1) ≤ R * ρ ^ (2 * k - 6) * N := by
            apply mul_le_mul_of_nonneg_left hN' (by positivity)
        _ = ρ ^ (2 * k - 6) * (N * R) := by ring
        _ ≤ ρ ^ (2 * k - 6) * (cHi lam * k) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (cHi lam * ρ ^ (2 * k - 6)) * k := by ring
        _ ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hs hkpos.le
        _ ≤ (k : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have : mu N (k - 1) (ρ ^ 4) * ((k : ℝ) - 1) ≤ mu N (k - 2) (ρ ^ 4) * ((k : ℝ) - 1) := by
      rw [← r2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbr (hm _)
    exact le_of_mul_le_mul_right this hpos
  · have r3 := mu_ratio N (k - 2) (ρ ^ 4) (by omega) (by omega)
    have e3 : k - 2 - 1 = k - 3 := by omega
    rw [e3] at r3
    have hq3 : (ρ ^ 4) ^ (k - 3) = R * ρ ^ (2 * k - 10) := by
      rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; simp
    rw [hc2] at r3
    have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
    have hbr : (ρ ^ 4) ^ (k - 3) * ((N : ℝ) - ((k : ℝ) - 2) + 1) ≤ (k : ℝ) - 2 := by
      rw [hq3]
      have hs := hsmall 10 (by norm_num)
      have hN' : (N : ℝ) - ((k : ℝ) - 2) + 1 ≤ N := by linarith
      calc R * ρ ^ (2 * k - 10) * ((N : ℝ) - ((k : ℝ) - 2) + 1) ≤ R * ρ ^ (2 * k - 10) * N := by
            apply mul_le_mul_of_nonneg_left hN' (by positivity)
        _ = ρ ^ (2 * k - 10) * (N * R) := by ring
        _ ≤ ρ ^ (2 * k - 10) * (cHi lam * k) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (cHi lam * ρ ^ (2 * k - 10)) * k := by ring
        _ ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hs hkpos.le
        _ ≤ (k : ℝ) - 2 := by linarith
    have hpos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    have : mu N (k - 2) (ρ ^ 4) * ((k : ℝ) - 2) ≤ mu N (k - 3) (ρ ^ 4) * ((k : ℝ) - 2) := by
      rw [← r3, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbr (hm _)
    exact le_of_mul_le_mul_right this hpos

/-- Small-overlap parameter. -/
noncomputable def Ak (ρ lam : ℝ) (k : ℕ) : ℝ := 2 / (cLo lam * ρ ^ 2) * k * ρ ^ k
/-- Large-overlap parameter. -/
noncomputable def Bk (ρ lam : ℝ) (k : ℕ) : ℝ := cHi lam / ρ ^ 9 * (k : ℝ) ^ 2 * ρ ^ k

lemma ev_D (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (∀ h, k - 3 ≤ h → h ≤ k → D (1 - ρ ^ 4) (nk (ρ ^ 4) lam k) h ≤
        k * (mk ρ lam k h ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k h * Bk ρ lam k)) ∧
      (k : ℝ) * Ak ρ lam k ^ 2 ≤ δ ∧ (k : ℝ) * Bk ρ lam k ≤ δ := by
  have hc := cLo_pos hlam
  have hC := cHi_pos (lam := lam)
  set ε := min (min 1 δ) (min (δ * (cLo lam ^ 2 * ρ ^ 4) / 4) (δ * ρ ^ 9 / cHi lam)) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam,
    ev_uSeq_le hρ0 hρ1 (show 0 < ε * (cLo lam * ρ ^ 2) / 2 by positivity),
    ev_uSeq_le hρ0 hρ1 (show 0 < ε * ρ ^ 9 / cHi lam by positivity),
    ev_uSeq_le hρ0 hρ1 hε0] with k hb hu1 hu2 hu3
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hRdef
  have hR0 : 0 < R := by positivity
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hu0 : (k : ℝ) * ρ ^ k ≤ uSeq ρ k := by
    unfold uSeq
    have : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1' (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hu0' : (k : ℝ) ^ 2 * ρ ^ k ≤ uSeq ρ k := by
    unfold uSeq
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1' (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hε1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεA : ε ≤ δ * (cLo lam ^ 2 * ρ ^ 4) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεB : ε ≤ δ * ρ ^ 9 / cHi lam := le_trans (min_le_right _ _) (min_le_right _ _)
  -- bounds on A and B
  have hA0 : 0 ≤ Ak ρ lam k := by unfold Ak; positivity
  have hAle : Ak ρ lam k ≤ 2 / (cLo lam * ρ ^ 2) * uSeq ρ k := by
    unfold Ak; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu0 (by positivity)
  have hAsmall : Ak ρ lam k ≤ ε := by
    refine le_trans hAle ?_
    rw [le_div_iff₀ (by positivity)] at hu1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hBle : Bk ρ lam k = cHi lam / ρ ^ 9 * ((k : ℝ) ^ 2 * ρ ^ k) := by unfold Bk; ring
  have hBsmall' : (k : ℝ) * Bk ρ lam k ≤ ε := by
    have : (k : ℝ) * Bk ρ lam k = cHi lam / ρ ^ 9 * uSeq ρ k := by unfold Bk uSeq; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hu2
    linarith
  have hB0 : 0 ≤ Bk ρ lam k := by unfold Bk; positivity
  have hBsmall : Bk ρ lam k ≤ ε := by
    have : Bk ρ lam k ≤ (k : ℝ) * Bk ρ lam k := le_mul_of_one_le_left hB0 hk1'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h hh3 hhk
    have hhN : h ≤ N := by omega
    have hN2 : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
    have hhpos : (h : ℝ) ≤ k := by exact_mod_cast hhk
    -- the A-condition
    have hA : (h : ℝ) ^ 2 / (ρ ^ h * ((N : ℝ) - h + 1)) ≤ Ak ρ lam k := by
      have hden1 : 0 < ρ ^ k * ((N : ℝ) - k + 1) := by
        have : (k : ℝ) < N := by exact_mod_cast hlt
        apply mul_pos (by positivity); linarith
      have hden2 : ρ ^ k * ((N : ℝ) - k + 1) ≤ ρ ^ h * ((N : ℝ) - h + 1) := by
        apply mul_le_mul (pow_le_pow_of_le_one hρ0.le hρ1.le hhk) (by linarith)
          (by have : (k : ℝ) < N := by exact_mod_cast hlt
              linarith) (by positivity)
      have h1 : (h : ℝ) ^ 2 / (ρ ^ h * ((N : ℝ) - h + 1)) ≤
          (k : ℝ) ^ 2 / (ρ ^ k * ((N : ℝ) - k + 1)) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhpos 2) hden1 hden2
      refine le_trans h1 ?_
      rw [div_le_iff₀ hden1]
      have hρ2k : ρ ^ k * ρ ^ k = R * ρ ^ 2 := by
        rw [← pow_add, hRdef, ← pow_add]; congr 1; omega
      have e : Ak ρ lam k * (ρ ^ k * ((N : ℝ) - k + 1)) =
          2 / cLo lam * k * R * ((N : ℝ) - k + 1) := by
        unfold Ak
        field_simp
        rw [show (ρ ^ k) ^ 2 = R * ρ ^ 2 by rw [sq, hρ2k]]
        ring
      rw [e]
      have hNk : (N : ℝ) / 2 ≤ (N : ℝ) - k + 1 := by linarith
      calc (k : ℝ) ^ 2 = k * k := by ring
        _ ≤ k * (N * R / cLo lam) := by
            apply mul_le_mul_of_nonneg_left _ hkpos.le
            rw [le_div_iff₀ hc]; linarith
        _ = 2 / cLo lam * k * R * ((N : ℝ) / 2) := by field_simp
        _ ≤ 2 / cLo lam * k * R * ((N : ℝ) - k + 1) :=
            mul_le_mul_of_nonneg_left hNk (by positivity)
    -- the B-condition
    have hB : (h : ℝ) * N * ρ ^ (3 * h - 2) ≤ Bk ρ lam k := by
      have hexp : ρ ^ (3 * h - 2) ≤ R * (ρ ^ k / ρ ^ 9) := by
        rw [← pow_shift hρ0 (by omega : 9 ≤ k), hRdef, ← pow_add]
        exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      calc (h : ℝ) * N * ρ ^ (3 * h - 2) ≤ k * N * (R * (ρ ^ k / ρ ^ 9)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hhpos (by positivity)) hexp
              (by positivity) (by positivity)
        _ = k * (N * R) * (ρ ^ k / ρ ^ 9) := by ring
        _ ≤ k * (cHi lam * k) * (ρ ^ k / ρ ^ 9) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hup hkpos.le
        _ = Bk ρ lam k := by unfold Bk; field_simp
    have hD := D_le_simple hρ0 hρ1.le N h hhN hA (hAsmall.trans hε1) hB (hBsmall.trans hε1)
    unfold mk
    refine le_trans hD ?_
    apply mul_le_mul_of_nonneg_right hhpos
    have : 0 ≤ mu N h (ρ ^ 4) := by unfold mu; positivity
    positivity
  · -- k A² ≤ δ
    have e : (k : ℝ) * Ak ρ lam k ^ 2 = 4 / (cLo lam ^ 2 * ρ ^ 4) * ((k : ℝ) ^ 3 * (ρ ^ k) ^ 2) := by
      unfold Ak; field_simp; ring
    rw [e]
    have h1 : (k : ℝ) ^ 3 * (ρ ^ k) ^ 2 ≤ uSeq ρ k := by
      unfold uSeq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]; exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have h2 : uSeq ρ k ≤ δ * (cLo lam ^ 2 * ρ ^ 4) / 4 := by
      have : uSeq ρ k ≤ ε := hu3
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by norm_num)] at h2
    nlinarith
  · linarith

end BrownCameronStability
