import Mathlib.Topology.MetricSpace.Thickening
import Conjectures.VolterraValues.Series

/-!
# Families of polynomials in `u` with holomorphic coefficients

`Fam D c` says that `c z` is the coefficient sequence of a polynomial in `u` with constant term `1`
whose coefficients are holomorphic in `z ∈ D` and whose degree is bounded. This file has the
estimates that are uniform on compact subsets of `D`, and the analytic half of the modification
step: multiplying by the exponential of a small series and cutting off.
-/

open Set Metric Filter Topology

namespace VolterraValues

/-- Polynomials in `u` with constant term `1` and coefficients holomorphic on `D`. -/
structure Fam (D : Set ℂ) (c : ℂ → ℕ → ℂ) : Prop where
  zero : ∀ z, c z 0 = 1
  diff : ∀ n, DifferentiableOn ℂ (fun z => c z n) D
  fin : ∃ T : ℕ, ∀ z n, T ≤ n → c z n = 0

variable {D : Set ℂ} {c : ℂ → ℕ → ℂ}

lemma differentiableOn_logSeq (hc : ∀ n, DifferentiableOn ℂ (fun z => c z n) D) (n : ℕ) :
    DifferentiableOn ℂ (fun z => logSeq (c z) n) D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp only [logSeq]; exact differentiableOn_const _
    · have e : ∀ z, logSeq (c z) (n + 1) = _ := fun z => by rw [logSeq]
      simp only [e]
      refine (hc _).sub ((DifferentiableOn.fun_sum fun k _ => ?_).const_mul _)
      exact ((ih _ (by omega)).const_mul _).mul (hc _)

lemma differentiableOn_expSeq (hc : ∀ n, DifferentiableOn ℂ (fun z => c z n) D) (n : ℕ) :
    DifferentiableOn ℂ (fun z => expSeq (c z) n) D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp only [expSeq]; exact differentiableOn_const _
    · simp only [expSeq]
      refine (DifferentiableOn.fun_sum fun k _ => ?_).const_mul _
      exact ((hc _).const_mul _).mul (ih _ (by omega))

lemma Fam.ev_eq (hc : Fam D c) : ∃ T : ℕ, ∀ z u, ev (c z) u = ∑ n ∈ Finset.range T, c z n * u ^ n := by
  obtain ⟨T, hT⟩ := hc.fin
  exact ⟨T, fun z u => tsum_eq_sum fun n hn => by
    rw [hT z n (by simpa using hn), zero_mul]⟩

lemma Fam.differentiableOn_ev (hc : Fam D c) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => ev (c p.1) p.2) (D ×ˢ univ) := by
  obtain ⟨T, hT⟩ := hc.ev_eq
  simp only [hT]
  refine DifferentiableOn.fun_sum fun n _ => DifferentiableOn.mul ?_ (by fun_prop)
  exact (hc.diff n).comp (by fun_prop) fun p hp => hp.1

lemma Fam.bound (hc : Fam D c) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) {τ : ℝ} (hτ : 0 < τ) :
    ∃ A, 0 ≤ A ∧ ∀ z ∈ K, ∀ n, ‖c z n‖ ≤ A * τ ^ n := by
  obtain ⟨T, hT⟩ := hc.fin
  choose B hB using fun n => hK.exists_bound_of_continuousOn ((hc.diff n).continuousOn.mono hKD)
  refine ⟨∑ n ∈ Finset.range T, |B n| / τ ^ n, Finset.sum_nonneg fun n _ => by positivity,
    fun z hz n => ?_⟩
  by_cases hn : n < T
  · have h1 : |B n| / τ ^ n ≤ ∑ n ∈ Finset.range T, |B n| / τ ^ n :=
      Finset.single_le_sum (f := fun n => |B n| / τ ^ n) (fun n _ => by positivity)
        (Finset.mem_range.2 hn)
    rw [div_le_iff₀ (by positivity)] at h1
    exact (hB n z hz).trans ((le_abs_self _).trans h1)
  · rw [hT z n (not_lt.1 hn), norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun n _ => by positivity) (by positivity)

/-- If the polynomials have no zeros with `|u| ≤ R₀` for `z` in a compact set, the coefficients of
the logarithms decrease faster than `R₀ ^ (-n)`, uniformly. -/
lemma Fam.log_bound (hc : Fam D c) (hD : IsOpen D) {S : Set ℂ} (hS : IsCompact S) (hSD : S ⊆ D)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hne : ∀ z ∈ S, ∀ u, ‖u‖ ≤ R₀ → ev (c z) u ≠ 0) :
    ∃ C σ, 0 ≤ C ∧ 0 < σ ∧ σ * R₀ < 1 ∧ ∀ z ∈ S, ∀ n, ‖logSeq (c z) n‖ ≤ C * σ ^ n := by
  have hcont := hc.differentiableOn_ev.continuousOn
  have hopen : IsOpen ((D ×ˢ univ) ∩ (fun p : ℂ × ℂ => ev (c p.1) p.2) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage (hD.prod isOpen_univ) isOpen_compl_singleton
  have hcomp : IsCompact (S ×ˢ closedBall (0 : ℂ) R₀) := hS.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_cthickening_subset_open hopen fun p hp =>
    ⟨⟨hSD hp.1, trivial⟩, hne p.1 hp.1 p.2 (mem_closedBall_zero_iff.1 hp.2)⟩
  set s := R₀ + δ with hs
  have hs0 : 0 < s := by linarith
  have hnes : ∀ z ∈ S, ∀ u ∈ closedBall (0 : ℂ) s, ev (c z) u ≠ 0 := by
    intro z hz u hu
    have hu' : ‖u‖ ≤ s := mem_closedBall_zero_iff.1 hu
    refine (hsub (mem_cthickening_of_dist_le (z, u) (z, (R₀ / s : ℝ) • u) δ _
      ⟨hz, ?_⟩ ?_) : (z, u) ∈ _).2
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R₀ / s * ‖u‖ ≤ R₀ / s * s := mul_le_mul_of_nonneg_left hu' (by positivity)
        _ = R₀ := div_mul_cancel₀ _ hs0.ne'
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have h1 : u - (R₀ / s : ℝ) • u = (δ / s : ℝ) • u := by
        rw [← one_smul ℝ u, smul_smul, mul_one, ← sub_smul, one_smul]
        congr 1; field_simp; rw [hs]; ring
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc δ / s * ‖u‖ ≤ δ / s * s := mul_le_mul_of_nonneg_left hu' (by positivity)
        _ = δ := div_mul_cancel₀ _ hs0.ne'
  set τ := 1 / (4 * s) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨A, hA, hAb⟩ := hc.bound hS hSD hτ0
  obtain ⟨A', hA', hD'⟩ := exists_shiftD_bound hA hτ0 (by linarith : τ < 2 * τ)
  -- the modulus is bounded below
  have hcompS : IsCompact (S ×ˢ closedBall (0 : ℂ) s) := hS.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hcompS.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ => (ev (c p.1) p.2)⁻¹) (ContinuousOn.inv₀
      (hcont.mono fun p hp => ⟨hSD hp.1, trivial⟩) fun p hp => hnes p.1 hp.1 p.2 hp.2)
  have hτs : τ * s = 1 / 4 := by rw [hτ]; field_simp
  refine ⟨(A' * (1 - 2 * τ * s)⁻¹ * |B|) * s, 1 / s, ?_, by positivity, ?_, fun z hz n => ?_⟩
  · have : 0 < 1 - 2 * τ * s := by linarith [mul_assoc 2 τ s]
    positivity
  · rw [one_div, inv_mul_lt_iff₀ hs0]; linarith
  · refine norm_logSeq_le (hc.zero z) (hAb z hz) hτ0 hs0 (by rw [hτs]; norm_num) (hnes z hz)
      (fun u hu => ?_) n
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (norm_ev_le (hD' _ (hAb z hz)) (by positivity) (by linarith [mul_assoc 2 τ s])
      (mem_closedBall_zero_iff.1 hu)) ((hB (z, u) ⟨hz, hu⟩).trans (le_abs_self _)) (norm_nonneg _)
      (mul_nonneg hA' (inv_nonneg.2 (by linarith [mul_assoc 2 τ s])))

/-- The modifying series: `-b k z` for `k > m`, and `0` for `k ≤ m`. -/
def modSeq (b : ℕ → ℂ → ℂ) (m : ℕ) (z : ℂ) (k : ℕ) : ℂ := if k ≤ m then 0 else -b k z

/-- The new coefficients before the cut-off. -/
noncomputable def newSeq (c : ℂ → ℕ → ℂ) (b : ℕ → ℂ → ℂ) (m : ℕ) (z : ℂ) : ℕ → ℂ :=
  conv (c z) (expSeq (modSeq b m z))

/-- The new coefficients. -/
noncomputable def cutSeq (c : ℂ → ℕ → ℂ) (b : ℕ → ℂ → ℂ) (m T : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if n < T then newSeq c b m z n else 0

lemma ev_cutSeq (b : ℕ → ℂ → ℂ) (m T : ℕ) (z u : ℂ) :
    ev (cutSeq c b m T z) u = ∑ n ∈ Finset.range T, newSeq c b m z n * u ^ n := by
  rw [ev, tsum_eq_sum (s := Finset.range T) fun n hn => by
    rw [cutSeq, ite_eq_right (by simpa using hn), zero_mul]]
  exact Finset.sum_congr rfl fun n hn => by rw [cutSeq, ite_eq_left (Finset.mem_range.1 hn)]

lemma fam_cutSeq (hc : Fam D c) {b : ℕ → ℂ → ℂ} (hb : ∀ k, DifferentiableOn ℂ (b k) D) (m : ℕ)
    {T : ℕ} (hT : 0 < T) : Fam D (cutSeq c b m T) := by
  refine ⟨fun z => ?_, fun n => ?_, T, fun z n hn => by rw [cutSeq, ite_eq_right (not_lt.2 hn)]⟩
  · rw [cutSeq, ite_eq_left hT]
    simp [newSeq, conv, expSeq, hc.zero z]
  · unfold cutSeq
    split_ifs
    · simp only [newSeq, conv]
      refine DifferentiableOn.fun_sum fun p _ => (hc.diff _).mul (differentiableOn_expSeq ?_ _)
      intro k
      unfold modSeq
      split_ifs
      · exact differentiableOn_const _
      · exact (hb k).neg
    · exact differentiableOn_const _

lemma norm_modSeq_le {b : ℕ → ℂ → ℂ} {C τ : ℝ} {z : ℂ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (h : ∀ k, ‖b k z‖ ≤ C * τ ^ k) (m k : ℕ) : ‖modSeq b m z k‖ ≤ C * τ ^ k := by
  unfold modSeq
  split_ifs
  · rw [norm_zero]; positivity
  · rw [norm_neg]; exact h k

/-- Where the modifying series is small, the family changes little. -/
lemma approx_step (hc : Fam D c) {K K' : Set ℂ} (hK' : IsCompact K') (hK'D : K' ⊆ D) (hKK : K ⊆ K')
    {b : ℕ → ℂ → ℂ} {C τ R : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hR : 0 < R) (hτR : τ * R < 1)
    (hb : ∀ z ∈ K, ∀ k, ‖b k z‖ ≤ C * τ ^ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ z ∈ K, ∀ u, ‖u‖ ≤ R →
      ‖ev (cutSeq c b m T z) u - ev (c z) u‖ ≤ ε := by
  obtain ⟨A, hA, hAb⟩ := hc.bound hK' hK'D hτ
  obtain ⟨τ', hττ, hτR'⟩ := exists_rate hR.le hτR
  have hτ' : 0 < τ' := hτ.trans hττ
  have hpos : 0 < 1 - τ * R := by linarith
  have hpos' : 0 < 1 - τ' * R := by linarith
  set M := A * (1 - τ * R)⁻¹ with hM
  have hM0 : 0 ≤ M := by positivity
  have hcu : ∀ z ∈ K, ∀ u, ‖u‖ ≤ R → ‖ev (c z) u‖ ≤ M := fun z hz u hu =>
    norm_ev_le (hAb z (hKK hz)) hτ hτR hu
  obtain ⟨E, hE, hEb⟩ := exists_expSeq_bound hC hτ hττ
  obtain ⟨B, hB, hBb⟩ := exists_conv_bound hA hE hτ hττ
  -- the size of the exponent
  have hlim : Tendsto (fun m : ℕ => C * (τ * R) ^ (m + 1) * (1 - τ * R)⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ τ * R) hτR).comp
      (tendsto_add_atTop_nat 1)
    simpa using (h1.const_mul C).mul_const (1 - τ * R)⁻¹
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_le_const
    (by positivity : 0 < min 1 (ε / (4 * (M + 1)))))
  refine ⟨m₀, fun m hm => ?_⟩
  have hlim2 : Tendsto (fun T : ℕ => B * (τ' * R) ^ T * (1 - τ' * R)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ τ' * R) hτR'
    simpa using (h1.const_mul B).mul_const (1 - τ' * R)⁻¹
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim2.eventually_le_const (by positivity : 0 < ε / 2))
  refine ⟨T₀, fun T hT z hz u hu => ?_⟩
  have hu1 : τ * ‖u‖ < 1 := (mul_le_mul_of_nonneg_left hu hτ.le).trans_lt hτR
  have hu2 : τ' * ‖u‖ < 1 := (mul_le_mul_of_nonneg_left hu hτ'.le).trans_lt hτR'
  have ha := norm_modSeq_le hC hτ (hb z hz) m
  have ha0 : modSeq b m z 0 = 0 := by simp [modSeq]
  have hcz := hAb z (hKK hz)
  have hcz' : ∀ n, ‖c z n‖ ≤ A * τ' ^ n := fun n => (hcz n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hττ.le _) hA)
  have hexp : ‖ev (modSeq b m z) u‖ ≤ min 1 (ε / (4 * (M + 1))) := by
    have h1 := norm_ev_sub_sum_le ha hτ hτR hu (m + 1)
    rw [Finset.sum_eq_zero fun n hn => by
      rw [modSeq, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), zero_mul], sub_zero] at h1
    exact h1.trans (hm₀ m hm)
  have hnew : ev (newSeq c b m z) u = ev (c z) u * Complex.exp (ev (modSeq b m z) u) := by
    rw [newSeq, ev_conv hcz' (hEb _ ha) hτ' hu2, ev_expSeq ha0 ha hτ hu1]
  have h2 : ‖ev (newSeq c b m z) u - ev (c z) u‖ ≤ ε / 2 := by
    rw [hnew, ← mul_sub_one, norm_mul]
    have h3 := Complex.norm_exp_sub_one_le (hexp.trans (min_le_left _ _))
    have h4 := hexp.trans (min_le_right _ _)
    calc _ ≤ M * (2 * (ε / (4 * (M + 1)))) := mul_le_mul (hcu z hz u hu)
          (h3.trans (by linarith)) (norm_nonneg _) hM0
      _ = ε / 2 * (M / (M + 1)) := by field_simp; ring
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2
          (by linarith))
  have h5 := norm_ev_sub_sum_le (hBb _ _ hcz (hEb _ ha)) hτ' hτR' hu T
  rw [ev_cutSeq]
  calc _ ≤ ‖ev (newSeq c b m z) u - ev (c z) u‖ + ‖ev (newSeq c b m z) u -
        ∑ n ∈ Finset.range T, newSeq c b m z n * u ^ n‖ := by
        rw [norm_sub_rev (ev (newSeq c b m z) u) (∑ n ∈ _, _), add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 (h5.trans (hT₀ T hT))
    _ = ε := add_halves ε

/-- Where the modifying series cancels the logarithm, the new family has no zeros. -/
lemma zero_free_step (hc : Fam D c) (hD : IsOpen D) {K K' : Set ℂ} (hK' : IsCompact K')
    (hK'D : K' ⊆ D) (hKK : K ⊆ K') {b : ℕ → ℂ → ℂ} {C τ R : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hR : 0 < R) (hτR : τ * R < 1) (hb : ∀ z ∈ K, ∀ k, ‖logSeq (c z) k - b k z‖ ≤ C * τ ^ k)
    (m : ℕ) : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ z ∈ K, ∀ u, ‖u‖ ≤ R → ev (cutSeq c b m T z) u ≠ 0 := by
  obtain ⟨C₀, κ, hC₀, hκ, -, hlog⟩ := hc.log_bound hD hK' hK'D le_rfl fun z _ u hu => by
    rw [norm_le_zero_iff.1 hu, ev_zero, hc.zero]; exact one_ne_zero
  set B := max 1 (κ / τ) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  set C' := C + C₀ * B ^ m with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hsum : ∀ z ∈ K, ∀ k, ‖(logSeq (c z) + modSeq b m z) k‖ ≤ C' * τ ^ k := by
    intro z hz k
    rw [Pi.add_apply, modSeq]
    split_ifs with hk
    · rw [add_zero]
      calc _ ≤ C₀ * κ ^ k := hlog z (hKK hz) k
        _ = C₀ * (κ / τ) ^ k * τ ^ k := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hτ.ne']
        _ ≤ C₀ * B ^ m * τ ^ k := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₀) (by positivity)
            exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
              (pow_le_pow_right₀ hB1 hk)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [← sub_eq_add_neg]
      exact (hb z hz k).trans (mul_le_mul_of_nonneg_right (by
        have : 0 ≤ C₀ * B ^ m := by positivity
        linarith) (by positivity))
  obtain ⟨τ', hττ, hτR'⟩ := exists_rate hR.le hτR
  have hτ' : 0 < τ' := hτ.trans hττ
  have hpos : 0 < 1 - τ * R := by linarith
  have hpos' : 0 < 1 - τ' * R := by linarith
  obtain ⟨E, hE, hEb⟩ := exists_expSeq_bound hC'0 hτ hττ
  set W := C' * (1 - τ * R)⁻¹ with hW
  have hlim2 : Tendsto (fun T : ℕ => E * (τ' * R) ^ T * (1 - τ' * R)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ τ' * R) hτR'
    simpa using (h1.const_mul E).mul_const (1 - τ' * R)⁻¹
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim2.eventually_lt_const (Real.exp_pos (-W)))
  refine ⟨T₀, fun T hT z hz u hu h0 => ?_⟩
  have hu1 : τ * ‖u‖ < 1 := (mul_le_mul_of_nonneg_left hu hτ.le).trans_lt hτR
  have hnew : newSeq c b m z = expSeq (logSeq (c z) + modSeq b m z) := by
    rw [newSeq, ← conv_expSeq, expSeq_logSeq (hc.zero z)]
  have h1 : ev (newSeq c b m z) u = Complex.exp (ev (logSeq (c z) + modSeq b m z) u) := by
    rw [hnew, ev_expSeq (by simp [logSeq, modSeq]) (hsum z hz) hτ hu1]
  have h2 : Real.exp (-W) ≤ ‖ev (newSeq c b m z) u‖ := by
    rw [h1, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h3 := (Complex.abs_re_le_norm _).trans (norm_ev_le (hsum z hz) hτ hτR hu)
    exact (abs_le.1 h3).1
  have h5 := norm_ev_sub_sum_le (c := newSeq c b m z) (by rw [hnew]; exact hEb _ (hsum z hz))
    hτ' hτR' hu T
  rw [ev_cutSeq] at h0
  rw [h0, sub_zero] at h5
  exact absurd (h2.trans h5) (not_le.2 (hT₀ T hT))

end VolterraValues
