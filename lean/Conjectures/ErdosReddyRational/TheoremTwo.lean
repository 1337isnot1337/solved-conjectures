import Conjectures.ErdosReddyRational.Upper

/-!
# Theorem 2: the upper bound (4)

`theorem2_upper`: for an entire `f`, with real part on the ray as target,
`‖f z‖ ≤ exp (A (1 + ‖z‖ ^ ρ))` and `f - L = O(x ^ (-α))` on the
ray, whose `k`-th derivative keeps one weak sign far out when `k ≥ 1`, the rational errors are
`O(n ^ (-(k + α / ρ)))`, and so are those of `1 / f` when `f` is bounded away from zero.
-/

open Set MeasureTheory Polynomial Finset Filter Asymptotics
open scoped ContDiff Topology ENNReal

namespace ErdosReddyRational

set_option maxHeartbeats 1000000 in
-- the dyadic summation is one long computation
/-- The smoothly cut off function is approximated to order `R ^ (-(α + k ρ))` by a rational
function of degree `O(R ^ ρ)`. -/
lemma exists_cutoff_approx {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ α L A C0 X0 x0 : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) {k : ℕ} (hk : k ≠ 0) (hA : 0 ≤ A)
    (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)))
    (hlim : ∀ x : ℝ, X0 ≤ x → |(f x).re - L| ≤ C0 * x ^ (-α))
    (hsign : (∀ x : ℝ, x0 ≤ x → 0 ≤ iteratedDeriv k (fun t : ℝ => (f t).re) x) ∨
      (∀ x : ℝ, x0 ≤ x → iteratedDeriv k (fun t : ℝ => (f t).re) x ≤ 0)) :
    ∃ C7 C8 R0 : ℝ, 0 < C7 ∧ 0 < C8 ∧ 1 ≤ R0 ∧ ∀ R : ℝ, R0 ≤ R →
      ∃ (n : ℕ) (S : ℝ → ℝ), IsRat univ n S ∧ (n : ℝ) ≤ C7 * R ^ ρ ∧
        ∀ x : ℝ, 0 ≤ x → |((f x).re - L) * chi (x / R) - S x| ≤ C8 * R ^ (-(α + k * ρ)) := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hkρ : 0 < k * ρ := mul_pos hkr hρ
  set lo := max (1 / ((k : ℝ) + 1)) (ρ / (k * ρ + α / 2)) with hlo
  have hlohi : lo < 1 / k := by
    refine max_lt (one_div_lt_one_div_of_lt hkr (by linarith)) ?_
    rw [div_lt_div_iff₀ (by positivity) hkr]
    nlinarith [mul_pos hα hkr]
  set p := (lo + 1 / k) / 2 with hp
  have hp1 : 1 / ((k : ℝ) + 1) < p := by
    have := le_max_left (1 / ((k : ℝ) + 1)) (ρ / (k * ρ + α / 2))
    rw [hp]; linarith
  have hp2 : p < 1 / k := by rw [hp]; linarith
  have hp3 : ρ / (k * ρ + α / 2) < p := by
    have := le_max_right (1 / ((k : ℝ) + 1)) (ρ / (k * ρ + α / 2))
    rw [hp]; linarith
  have hp0 : 0 < p := lt_trans (by positivity) hp1
  set β := ρ * (1 - k * p) - α * p / 2 with hβ
  have hβ0 : β < 0 := by
    rw [div_lt_iff₀ (by positivity)] at hp3
    rw [hβ]
    linarith
  have hkp : (k : ℝ) * p < 1 := by
    rw [lt_div_iff₀ hkr] at hp2
    linarith
  obtain ⟨Ckp, hCkp0, hL3⟩ := lemma3 hk1 hp1 hp2
  obtain ⟨C, T1, hC0, hT1, hD⟩ :=
    exists_deriv_bounds hf hρ hα hk hA hgrowth hlim hsign
  choose Ψ hΨ0 hΨ using exists_psi_bound
  set Sb : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * Ψ i with hSb
  have hSb0 : ∀ n, 0 ≤ Sb n := fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hΨ0 i)
  set CV := (Ψ 0 + Sb k + 1) * C with hCV
  have hCV0 : 0 < CV := by
    have := hΨ0 0
    have := hSb0 k
    rw [hCV]; positivity
  set W0 := max 1 (Sb (k + 1) * C / CV) with hW0
  have hW01 : 1 ≤ W0 := le_max_left _ _
  have hW00 : 0 < W0 := by linarith
  set q : ℝ := 2 ^ β with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβ0
  set qe : ℝ := 2 ^ (-(α / 2)) with hqe
  have hqe0 : 0 < qe := by positivity
  have hqe1 : qe < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have h1qe : 0 < 1 - qe := by linarith
  set Kc := Ckp * W0 ^ (1 - k * p) * CV ^ p with hKc
  have hKc0 : 0 < Kc := by positivity
  refine ⟨Kc * (1 - q)⁻¹, (1 - qe)⁻¹ + 1, T1,
    mul_pos hKc0 (inv_pos.2 h1q), add_pos (inv_pos.2 h1qe) one_pos, hT1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hT1.trans hR
  have hR0 : 0 < R := by linarith
  set E := R ^ (-(α + k * ρ)) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hR0 _
  set F : ℝ → ℝ := fun t => (f t).re with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_re hf
  have hTj : ∀ j : ℕ, T1 ≤ 2 ^ j * R := fun j =>
    hR.trans (le_mul_of_one_le_left hR0.le (one_le_pow₀ one_le_two))
  -- the pieces
  have hpiece : ∀ j : ℕ, ∃ (n : ℕ) (r : ℝ → ℝ), IsRat univ n r ∧
      (n : ℝ) ≤ Kc * R ^ ρ * q ^ j ∧
      ∀ s : ℝ, |psi s * (F (2 ^ j * R * s) - L) - r s| ≤ E * qe ^ j := by
    intro j
    set T : ℝ := 2 ^ j * R with hT
    have hT0 : 0 < T := by positivity
    have hT1' : 1 ≤ T := hT1.trans (hTj j)
    obtain ⟨h1, h2, h3⟩ := hD T (hTj j)
    set u : ℝ → ℝ := fun t => F (T * t) - L with hu
    have hus : ContDiff ℝ ∞ u :=
      (hFs.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
    set g : ℝ → ℝ := fun s => psi s * u s with hg
    have hgs : ContDiff ℝ ∞ g := contDiff_psi.mul hus
    set Ta := T ^ (-α) with hTa
    have hTa0 : 0 < Ta := Real.rpow_pos_of_pos hT0 _
    set V := CV * Ta with hV
    set W := W0 * T ^ ρ with hW
    have hTρ : 1 ≤ T ^ ρ := Real.one_le_rpow hT1' hρ.le
    have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hW01 hTρ
    have hg0 : ∀ s, (s < 1 / 2 ∨ 3 / 2 < s) → g =ᶠ[𝓝 s] fun _ => 0 := by
      intro s hs
      rcases hs with hs | hs
      · filter_upwards [Iio_mem_nhds hs] with y hy
        simp only [hg, psi_of_le (le_of_lt hy), zero_mul]
      · filter_upwards [Ioi_mem_nhds hs] with y hy
        simp only [hg, psi_of_ge (le_of_lt hy), zero_mul]
    have hgz : ∀ (i : ℕ) (s : ℝ), s ∉ Icc (1 / 2 : ℝ) (3 / 2) → iteratedDeriv i g s = 0 := by
      intro i s hs
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rw [(hg0 s hs).iteratedDeriv_eq i, iteratedDeriv_const]
      simp
    have hgi : ∀ i, Integrable (iteratedDeriv i g) := by
      intro i
      exact (continuous_iteratedDeriv' hgs i).integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_Icc (hgz i))
    have hgV : ∀ s, |g s| ≤ V := by
      intro s
      by_cases hs : s ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · have h4 := h1 s ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩
        have h5 := hΨ 0 s
        rw [iteratedDeriv_zero] at h5
        have h6 : |g s| ≤ Ψ 0 * (C * Ta) := by
          simp only [hg, abs_mul]
          exact mul_le_mul h5 h4 (abs_nonneg _) (hΨ0 0)
        refine h6.trans ?_
        rw [← mul_assoc, hV]
        refine mul_le_mul_of_nonneg_right ?_ hTa0.le
        rw [hCV]
        exact mul_le_mul_of_nonneg_right (by linarith [hSb0 k]) hC0.le
      · have h4 := hgz 0 s hs
        rw [iteratedDeriv_zero] at h4
        rw [h4, abs_zero]
        positivity
    have hgL : ∀ (n : ℕ) (B : ℝ),
        (∀ i ≤ n, ∫ s in (1 / 2 : ℝ)..2, |iteratedDeriv i u s| ≤ B) →
        ∫ t, |iteratedDeriv n g t| ≤ Sb n * B := by
      intro n B hB
      have e1 : ∫ t, |iteratedDeriv n g t| = ∫ t in (1 / 2 : ℝ)..2, |iteratedDeriv n g t| := by
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
        rw [hgz n t fun h => ht ⟨h.1, h.2.trans (by norm_num)⟩, abs_zero]
      have hpt : ∀ t, |iteratedDeriv n g t| ≤ ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) * Ψ i * |iteratedDeriv (n - i) u t| := by
        intro t
        have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
          (f := psi) (g := u) contDiff_psi hus t (n := n) (by exact_mod_cast le_top)
        simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΨ i t) (Nat.cast_nonneg _)) (abs_nonneg _)
      have hii : ∀ i ∈ range (n + 1), IntervalIntegrable
          (fun t => (n.choose i : ℝ) * Ψ i * |iteratedDeriv (n - i) u t|) volume (1 / 2) 2 :=
        fun i _ => ((continuous_iteratedDeriv' hus _).abs.const_mul _).intervalIntegrable _ _
      rw [e1]
      refine (intervalIntegral.integral_mono_on (by norm_num)
        (hgi n).abs.intervalIntegrable
        ((continuous_finsetSum _ fun i _ => (continuous_iteratedDeriv' hus
          (n - i)).abs.const_mul _).intervalIntegrable _ _) fun t _ => hpt t).trans ?_
      rw [intervalIntegral.integral_finsetSum hii, hSb, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB _ (Nat.sub_le _ _))
        (mul_nonneg (Nat.cast_nonneg _) (hΨ0 i))
    have hgk : ∫ t, |iteratedDeriv k g t| ≤ V := by
      refine (hgL k (C * Ta) fun i hi => h2 i hi).trans ?_
      rw [← mul_assoc, hV]
      refine mul_le_mul_of_nonneg_right ?_ hTa0.le
      rw [hCV]
      exact mul_le_mul_of_nonneg_right (by linarith [hΨ0 0]) hC0.le
    have hgk1 : ∫ t, |iteratedDeriv (k + 1) g t| ≤ W * V := by
      have hB : ∀ i ≤ k + 1, ∫ s in (1 / 2 : ℝ)..2, |iteratedDeriv i u s|
          ≤ C * T ^ (ρ - α) := by
        intro i hi
        rcases Nat.of_le_succ hi with hi | rfl
        · exact (h2 i hi).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)) hC0.le)
        · exact h3
      refine (hgL (k + 1) _ hB).trans ?_
      have e : T ^ (ρ - α) = T ^ ρ * Ta := by rw [sub_eq_add_neg, Real.rpow_add hT0]
      have h4 : Sb (k + 1) * C ≤ W0 * CV :=
        (div_le_iff₀ hCV0).1 (le_max_right _ _)
      have h5 := mul_le_mul_of_nonneg_right h4
        (mul_nonneg (le_trans zero_le_one hTρ) hTa0.le)
      rw [e, hW, hV]
      linarith
    have hsupp : ∀ s : ℝ, 2 ≤ |s| → g s = 0 := by
      intro s hs
      have h4 : s ∉ Icc (1 / 2 : ℝ) (3 / 2) := by
        intro h
        rw [abs_of_nonneg (le_trans (by norm_num) h.1)] at hs
        linarith [h.2]
      simpa using hgz 0 s h4
    have he0 : 0 < E * qe ^ j := by positivity
    obtain ⟨n, r, hr, hn, happ⟩ := hL3 g V W (E * qe ^ j)
      (hgs.of_le (by exact_mod_cast le_top)) hsupp hgV hgk hgk1 hW1 he0
    refine ⟨n, r, hr, hn.trans (le_of_eq ?_), happ⟩
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have e2j : ∀ y : ℝ, ((2 : ℝ) ^ j) ^ y = 2 ^ ((j : ℝ) * y) := fun y => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    have eqe : qe ^ j = 2 ^ (-(α / 2) * j) := by
      rw [hqe, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    have eq' : q ^ j = 2 ^ (β * j) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    have eVe : V / (E * qe ^ j) = CV * R ^ (k * ρ) * 2 ^ (-((j : ℝ) * (α / 2))) := by
      have e1 : Ta = 2 ^ (-((j : ℝ) * α)) * R ^ (-α) := by
        rw [hTa, hT, Real.mul_rpow h2j.le hR0.le, e2j, mul_neg]
      have e2 : E = R ^ (-α) * (R ^ (k * ρ))⁻¹ := by
        rw [hE, neg_add, Real.rpow_add hR0, Real.rpow_neg hR0.le (k * ρ)]
      have e3 : (2 : ℝ) ^ (-((j : ℝ) * α))
          = 2 ^ (-((j : ℝ) * (α / 2))) * 2 ^ (-(α / 2) * j) := by
        rw [← Real.rpow_add two_pos]
        congr 1; ring
      have : (0 : ℝ) < R ^ (-α) := Real.rpow_pos_of_pos hR0 _
      have : (0 : ℝ) < R ^ (k * ρ) := Real.rpow_pos_of_pos hR0 _
      have : (0 : ℝ) < 2 ^ (-(α / 2) * j) := by positivity
      rw [hV, e1, e2, e3, eqe]
      field_simp
    have eW : W ^ (1 - k * p)
        = W0 ^ (1 - k * p) * (2 ^ ((j : ℝ) * (ρ * (1 - k * p))) * R ^ (ρ * (1 - k * p))) := by
      rw [hW, Real.mul_rpow hW00.le (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le, hT,
        Real.mul_rpow h2j.le hR0.le, e2j]
    have eV : (V / (E * qe ^ j)) ^ p
        = CV ^ p * R ^ (k * ρ * p) * 2 ^ (-((j : ℝ) * (α / 2)) * p) := by
      rw [eVe, Real.mul_rpow (mul_nonneg hCV0.le (Real.rpow_nonneg hR0.le _)) (by positivity),
        Real.mul_rpow hCV0.le (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le,
        ← Real.rpow_mul two_pos.le, neg_mul]
    have eR : R ^ (ρ * (1 - k * p)) * R ^ (k * ρ * p) = R ^ ρ := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    have e2 : (2 : ℝ) ^ ((j : ℝ) * (ρ * (1 - k * p))) * 2 ^ (-((j : ℝ) * (α / 2)) * p)
        = 2 ^ (β * j) := by
      rw [← Real.rpow_add two_pos, hβ]; congr 1; ring
    rw [eW, eV, eq', hKc, ← eR, ← e2]
    ring
  choose nj rj hrj hnj herr using hpiece
  -- the tail
  set C0' := max C0 0 with hC0'
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  have htend : Tendsto (fun J : ℕ => C0' * (2 ^ J * R / 2) ^ (-α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => (2 : ℝ) ^ J * R / 2) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR0).atTop_div_const two_pos
    simpa using ((tendsto_rpow_neg_atTop hα).comp h1).const_mul C0'
  have h1 : Tendsto (fun J : ℕ => (2 : ℝ) ^ J * R / 2) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR0).atTop_div_const two_pos
  obtain ⟨J, hJ1, hJ2⟩ := ((htend.eventually (ge_mem_nhds hE0)).and
    (h1.eventually (eventually_ge_atTop X0))).exists
  have hgeom : ∀ r : ℝ, 0 ≤ r → r < 1 → ∑ j ∈ range J, r ^ j ≤ (1 - r)⁻¹ := by
    intro r h0 h1
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _
  refine ⟨∑ j ∈ range J, nj j, fun x => ∑ j ∈ range J, rj j ((2 ^ j * R)⁻¹ * x + 0),
    IsRat.sum _ fun j _ => (hrj j).comp_affine _ _ fun _ _ => mem_univ _, ?_, fun x hx => ?_⟩
  · push_cast
    refine (Finset.sum_le_sum fun j _ => hnj j).trans ?_
    rw [← Finset.mul_sum]
    have h2 : 0 ≤ Kc * R ^ ρ := mul_nonneg hKc0.le (Real.rpow_nonneg hR0.le _)
    refine (mul_le_mul_of_nonneg_left (hgeom q hq0.le hq1) h2).trans (le_of_eq (by ring))
  · set b := (f x).re - L with hb
    have hsum : ∑ j ∈ range J, psi (x / (2 ^ j * R)) * (F (2 ^ j * R * (x / (2 ^ j * R))) - L)
        = b * chi (x / R) - b * chi (x / (2 ^ J * R)) := by
      rw [← mul_sub, ← sum_psi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (2 : ℝ) ^ j * R ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ this, mul_comm]
    have htail : |b * chi (x / (2 ^ J * R))| ≤ E := by
      rcases le_or_gt (x / (2 ^ J * R)) (1 / 2) with h | h
      · rw [chi_of_le h, mul_zero, abs_zero]
        exact hE0.le
      · have hT0 : (0 : ℝ) < 2 ^ J * R := by positivity
        rw [lt_div_iff₀ hT0] at h
        have hx' : 2 ^ J * R / 2 ≤ x := by linarith
        have h2 := hlim x (hJ2.trans hx')
        have h3 : |chi (x / (2 ^ J * R))| ≤ 1 := by
          rw [chi, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have h4 : x ^ (-α) ≤ (2 ^ J * R / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx' (by linarith)
        rw [abs_mul]
        refine le_trans (mul_le_of_le_one_right (abs_nonneg _) h3) (h2.trans ?_)
        refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C0 0)
          (Real.rpow_nonneg hx _)) (le_trans ?_ hJ1)
        exact mul_le_mul_of_nonneg_left h4 hC0'0
    have e : b * chi (x / R) - ∑ j ∈ range J, rj j ((2 ^ j * R)⁻¹ * x + 0)
        = b * chi (x / (2 ^ J * R)) + ∑ j ∈ range J,
          (psi (x / (2 ^ j * R)) * (F (2 ^ j * R * (x / (2 ^ j * R))) - L)
            - rj j (x / (2 ^ j * R))) := by
      rw [Finset.sum_sub_distrib, hsum]
      have : ∀ j : ℕ, (2 ^ j * R)⁻¹ * x + 0 = x / (2 ^ j * R) := fun j => by
        rw [add_zero, inv_mul_eq_div]
      simp only [this]
      ring
    rw [e]
    have h2 : |∑ j ∈ range J,
        (psi (x / (2 ^ j * R)) * (F (2 ^ j * R * (x / (2 ^ j * R))) - L)
          - rj j (x / (2 ^ j * R)))| ≤ E * (1 - qe)⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => herr j _).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hgeom qe hqe0.le hqe1) hE0.le
    refine (abs_add_le _ _).trans ((add_le_add htail h2).trans (le_of_eq (by ring)))

/-- The rational cutoff `1 / (1 + (x / R) ^ (2 N))`. -/
noncomputable def cut (R : ℝ) (N : ℕ) (x : ℝ) : ℝ := (1 + (x / R) ^ (2 * N))⁻¹

lemma isRat_cut (R : ℝ) (N : ℕ) : IsRat (Ici 0) (2 * N) (cut R N) := by
  have h := IsRat.poly (S := Ici 0) (n := 2 * N) (1 + (C R⁻¹ * X) ^ (2 * N)) (by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_pow_le.trans ?_
    have : (C R⁻¹ * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ this).trans (by omega))
  have e : (fun x => (1 + (C R⁻¹ * X) ^ (2 * N) : ℝ[X]).eval x)
      = fun x => 1 + (x / R) ^ (2 * N) := by
    funext x
    simp [div_eq_inv_mul]
  rw [e] at h
  refine h.inv fun x _ => ?_
  have : 0 ≤ (x / R) ^ (2 * N) := by rw [pow_mul]; positivity
  positivity

/-- The errors of `f` itself. -/
lemma upper_self {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ α L : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (k : ℕ) (hgrowth : ∃ A : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)))
    (hlim : (fun x : ℝ => (f x).re - L) =O[atTop] fun x : ℝ => x ^ (-α))
    (hsign : k ≠ 0 →
      (∀ᶠ x : ℝ in atTop, 0 ≤ iteratedDeriv k (fun t : ℝ => (f t).re) x) ∨
      (∀ᶠ x : ℝ in atTop, iteratedDeriv k (fun t : ℝ => (f t).re) x ≤ 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      R n (fun x => (f x).re) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ))) := by
  -- constants
  obtain ⟨A, hA0, hg⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)) := by
    obtain ⟨A, h⟩ := hgrowth
    refine ⟨max A 0, le_max_right _ _, fun z => (h z).trans (Real.exp_le_exp.2 ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨C0, hC0⟩ := hlim.bound
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (hC0.and (eventually_gt_atTop 0))
  have hl : ∀ x : ℝ, X1 ≤ x → |(f x).re - L| ≤ C0 * x ^ (-α) := by
    intro x hx
    obtain ⟨h, h0⟩ := hX1 x hx
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  set F : ℝ → ℝ := fun t => (f t).re with hF
  have hFc : Continuous F := (contDiff_re hf).continuous
  -- `F - L` is bounded on the ray
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → |F x - L| ≤ K := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max X1 1)).exists_bound_of_continuousOn
      (f := fun x => F x - L) (hFc.sub continuous_const).continuousOn
    refine ⟨max B 0 + max C0 0 + 1, by
      have := le_max_right B 0
      have := le_max_right C0 0
      positivity, fun x hx => ?_⟩
    have hb0 := le_max_right B 0
    have hc0 := le_max_right C0 0
    rcases le_total x (max X1 1) with h | h
    · have h2 := hB x ⟨hx, h⟩
      rw [Real.norm_eq_abs] at h2
      linarith [le_max_left B 0]
    · have h1 : 1 ≤ x := le_trans (le_max_right _ _) h
      have h2 := hl x (le_trans (le_max_left _ _) h)
      have h3 : x ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have h4 : C0 * x ^ (-α) ≤ max C0 0 :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx _)).trans
          (mul_le_of_le_one_right hc0 h3)
      exact h2.trans (h4.trans (by linarith))
  set s : ℝ := k + α / ρ with hs
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hα hρ)
  -- the correction term
  obtain ⟨C7, C8, R0, hC7, hC8, hR0, hS⟩ : ∃ C7 C8 R0 : ℝ, 0 < C7 ∧ 0 < C8 ∧ 1 ≤ R0 ∧
      ∀ (N : ℕ) (R : ℝ), R0 ≤ R → ∃ (n : ℕ) (S : ℝ → ℝ), IsRat (Ici 0) n S ∧
        (n : ℝ) ≤ C7 * R ^ ρ ∧ ∀ x : ℝ, 0 ≤ x →
          (1 - cut R N x) * |F x - L - S x|
            ≤ C8 * R ^ (-(α + k * ρ)) + K * (9 / 16) ^ N := by
    have hU : ∀ (R : ℝ) (N : ℕ) (x : ℝ), 0 < R → 0 ≤ x →
        0 ≤ 1 - cut R N x ∧ 1 - cut R N x ≤ 1 ∧ 1 - cut R N x ≤ (x / R) ^ (2 * N) := by
      intro R N x hR hx
      have h0 : 0 ≤ (x / R) ^ (2 * N) := pow_nonneg (div_nonneg hx hR.le) _
      have h1 : cut R N x ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ cut R N x := inv_nonneg.2 (by linarith)
      refine ⟨by linarith, by linarith, ?_⟩
      have e : 1 - cut R N x = (x / R) ^ (2 * N) * cut R N x := by
        have : (1 + (x / R) ^ (2 * N)) ≠ 0 := by positivity
        unfold cut
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_right h0 h1
    rcases eq_or_ne k 0 with hk | hk
    · set C8 := max C0 0 * 2 ^ α + 1 with hC8
      have hC80 : 0 < C8 := by
        have := le_max_right C0 0
        positivity
      refine ⟨1, C8, max 1 (2 * X1), one_pos, hC80, le_max_left _ _, fun N R hR => ?_⟩
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hR0 : 0 < R := by linarith
      refine ⟨0, fun _ => 0, IsRat.const 0, by
        rw [Nat.cast_zero, one_mul]; exact Real.rpow_nonneg hR0.le _, fun x hx => ?_⟩
      obtain ⟨u0, u1, u2⟩ := hU R N x hR0 hx
      rw [sub_zero, hk, Nat.cast_zero, zero_mul, add_zero]
      have hRα : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR0.le _
      rcases le_total x (R / 2) with h | h
      · have h1 : (x / R) ^ (2 * N) ≤ (9 / 16) ^ N := by
          rw [pow_mul]
          refine pow_le_pow_left₀ (sq_nonneg _) ?_ N
          have : x / R ≤ 3 / 4 := by rw [div_le_iff₀ hR0]; linarith
          have := div_nonneg hx hR0.le
          nlinarith
        have h2 := mul_le_mul (u2.trans h1) (hK x hx) (abs_nonneg _) (by positivity)
        refine h2.trans ?_
        rw [mul_comm]
        exact le_add_of_nonneg_left (mul_nonneg hC80.le hRα)
      · have h1 : X1 ≤ x := by linarith [le_trans (le_max_right _ _) hR]
        have h2 : x ^ (-α) ≤ (R / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
        have h3 : (R / 2) ^ (-α) = 2 ^ α * R ^ (-α) := by
          rw [Real.div_rpow hR0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
        have h4 : |F x - L| ≤ max C0 0 * (2 ^ α * R ^ (-α)) :=
          (hl x h1).trans (mul_le_mul (le_max_left _ _) (h2.trans h3.le)
            (Real.rpow_nonneg hx _) (le_max_right _ _))
        have h5 := (mul_le_of_le_one_left (abs_nonneg (F x - L)) u1).trans h4
        have h6 : (0 : ℝ) ≤ K * (9 / 16) ^ N := by positivity
        have h7 : C8 * R ^ (-α) = max C0 0 * (2 ^ α * R ^ (-α)) + R ^ (-α) := by
          rw [hC8]; ring
        linarith
    · obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, (∀ x : ℝ, x0 ≤ x → 0 ≤ iteratedDeriv k F x) ∨
          (∀ x : ℝ, x0 ≤ x → iteratedDeriv k F x ≤ 0) := by
        rcases hsign hk with h | h
        · obtain ⟨x0, h⟩ := eventually_atTop.1 h
          exact ⟨x0, Or.inl h⟩
        · obtain ⟨x0, h⟩ := eventually_atTop.1 h
          exact ⟨x0, Or.inr h⟩
      obtain ⟨C7, C8, R0, hC7, hC8, hR0, h⟩ :=
        exists_cutoff_approx hf hρ hα hk hA0 hg hl hx0
      refine ⟨C7, C8, R0, hC7, hC8, hR0, fun N R hR => ?_⟩
      have hR00 : 0 < R := by linarith
      obtain ⟨n, S, hSr, hn, happ⟩ := h R hR
      refine ⟨n, S, hSr.mono_set (subset_univ _), hn, fun x hx => ?_⟩
      obtain ⟨u0, u1, u2⟩ := hU R N x hR00 hx
      have e : F x - L - S x
          = ((F x - L) * chi (x / R) - S x) + (F x - L) * (1 - chi (x / R)) := by ring
      have h1 := happ x hx
      have h2 : (1 - cut R N x) * |(F x - L) * (1 - chi (x / R))| ≤ K * (9 / 16) ^ N := by
        rcases le_or_gt (3 / 4) (x / R) with h3 | h3
        · rw [chi_of_ge h3, sub_self, mul_zero, abs_zero, mul_zero]
          positivity
        · have h4 : (x / R) ^ (2 * N) ≤ (9 / 16) ^ N := by
            rw [pow_mul]
            refine pow_le_pow_left₀ (sq_nonneg _) ?_ N
            have := div_nonneg hx hR00.le
            nlinarith
          have h5 : |1 - chi (x / R)| ≤ 1 := by
            have a := Real.smoothTransition.nonneg (4 * (x / R) - 2)
            have b := Real.smoothTransition.le_one (4 * (x / R) - 2)
            rw [chi, abs_of_nonneg (by linarith)]
            linarith
          rw [abs_mul, mul_comm K]
          exact mul_le_mul (u2.trans h4) ((mul_le_of_le_one_right (abs_nonneg _) h5).trans
            (hK x hx)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      rw [e]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) u0).trans ?_
      rw [mul_add]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) u1).trans h1) h2
  -- the radius
  set c : ℝ := (Real.log 2 / (4 * (A + 1))) ^ ρ⁻¹ / 8 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcA : A * (8 * c) ^ ρ ≤ Real.log 2 / 4 := by
    have e : (8 * c) ^ ρ = Real.log 2 / (4 * (A + 1)) := by
      rw [hc, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0),
        Real.rpow_inv_rpow (by positivity) hρ.ne']
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set D : ℕ := ⌈5 + C7 * c ^ ρ⌉₊ with hD
  have hD5 : 5 + C7 * c ^ ρ ≤ (D : ℝ) := Nat.le_ceil _
  have hD0 : 0 < D := Nat.ceil_pos.2 (by positivity)
  set Cf : ℝ := (C8 * c ^ (-(α + k * ρ)) + (2 * K + 2)) * (2 * D) ^ s with hCf
  have hCf0 : 0 < Cf := by
    have : (0 : ℝ) < D := Nat.cast_pos.2 hD0
    rw [hCf]; positivity
  refine ⟨Cf, hCf0, ?_⟩
  have hNev : ∀ᶠ N : ℕ in atTop, R0 ≤ c * (N : ℝ) ^ ρ⁻¹ ∧
      Real.exp (A * (1 + (8 * (c * (N : ℝ) ^ ρ⁻¹)) ^ ρ)) + |L| ≤ 2 ^ N ∧
      (N : ℝ) ^ s * (1 / 2) ^ N ≤ 1 ∧ (N : ℝ) ^ s * (9 / 16) ^ N ≤ 1 ∧ 1 ≤ N := by
    have h1 : ∀ᶠ N : ℕ in atTop, R0 ≤ c * (N : ℝ) ^ ρ⁻¹ :=
      (((tendsto_rpow_atTop (inv_pos.2 hρ)).const_mul_atTop hc0).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R0)
    have h2 : ∀ᶠ N : ℕ in atTop,
        Real.exp (A * (1 + (8 * (c * (N : ℝ) ^ ρ⁻¹)) ^ ρ)) + |L| ≤ 2 ^ N := by
      have h3 : ∀ᶠ N : ℕ in atTop, A + |L| + 1 ≤ (N : ℝ) * (Real.log 2 / 2) :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hlog2)).eventually
          (eventually_ge_atTop _)
      filter_upwards [h3] with N hN
      have e1 : (8 * (c * (N : ℝ) ^ ρ⁻¹)) ^ ρ = (8 * c) ^ ρ * N := by
        rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          Real.rpow_inv_rpow (Nat.cast_nonneg _) hρ.ne']
      have e2 : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log two_pos]
      have h4 : A * (1 + (8 * c) ^ ρ * N) ≤ A + N * (Real.log 2 / 4) := by
        have := mul_le_mul_of_nonneg_right hcA (Nat.cast_nonneg (α := ℝ) N)
        nlinarith
      have h5 : Real.exp (A * (1 + (8 * c) ^ ρ * N)) + |L|
          ≤ Real.exp (A * (1 + (8 * c) ^ ρ * N) + |L|) := by
        rw [Real.exp_add]
        have a : 1 ≤ Real.exp (A * (1 + (8 * c) ^ ρ * N)) := Real.one_le_exp (by positivity)
        have b := Real.add_one_le_exp |L|
        nlinarith [abs_nonneg L]
      rw [e1, e2]
      refine h5.trans (Real.exp_le_exp.2 ?_)
      have : 0 ≤ (N : ℝ) * (Real.log 2 / 4) := by positivity
      nlinarith
    have hexp : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ s * r ^ N ≤ 1 := by
      intro r hr0 hr1
      have hb : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr1)
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ hb).comp
        tendsto_natCast_atTop_atTop
      filter_upwards [h.eventually (ge_mem_nhds one_pos)] with N hN
      refine le_trans (le_of_eq ?_) hN
      show _ = (N : ℝ) ^ s * Real.exp (- -Real.log r * N)
      rw [neg_neg, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log hr0]
    filter_upwards [h1, h2, hexp (1 / 2) (by norm_num) (by norm_num),
      hexp (9 / 16) (by norm_num) (by norm_num), eventually_ge_atTop 1] with N a b c d e
    exact ⟨a, b, c, d, e⟩
  have hdiv : Tendsto (fun n : ℕ => n / D) atTop atTop := Nat.tendsto_div_const_atTop hD0.ne'
  filter_upwards [hdiv.eventually hNev, eventually_ge_atTop D] with n hn hnD
  obtain ⟨hRN, hexpN, h12, h916, hN1⟩ := hn
  set N := n / D with hN
  set Rr := c * (N : ℝ) ^ ρ⁻¹ with hRr
  have hRr0 : 0 < Rr := lt_of_lt_of_le (lt_of_lt_of_le one_pos hR0) hRN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  set G : ℂ → ℂ := fun z => f z - L with hG
  have hGd : Differentiable ℂ G := hf.sub_const _
  have hGM : ∀ z : ℂ, ‖z‖ = 8 * Rr → ‖G z‖ ≤ 2 ^ N := by
    intro z hz
    refine (norm_sub_le _ _).trans (le_trans ?_ hexpN)
    rw [Complex.norm_real, Real.norm_eq_abs, ← hz]
    exact add_le_add (hg z) le_rfl
  obtain ⟨a, hcoef, htail⟩ := taylor_tail hGd (by positivity : (0 : ℝ) < 8 * Rr) hGM
  set P := truncPoly a N with hP
  obtain ⟨nS, S, hSr, hnS, hSe⟩ := hS N Rr hRN
  set ap : ℝ → ℝ := fun x => (L + P.eval x * cut Rr N x) - (cut Rr N x - 1) * S x with hap
  have hrat : IsRat (Ici 0) n ap := by
    have h1 := (IsRat.const (S := Ici 0) (n := 0) L).add
      ((IsRat.poly P (natDegree_truncPoly_le a N)).mul (isRat_cut Rr N))
    have h2 := ((isRat_cut Rr N).sub_const 1).mul hSr
    have h3 := h1.add h2.neg
    have h4 : IsRat (Ici 0) (0 + (N + 2 * N) + (2 * N + nS)) ap := by
      simpa only [hap, sub_eq_add_neg] using h3
    refine h4.mono ?_
    have h5 : (nS : ℝ) ≤ C7 * c ^ ρ * N := by
      have e : Rr ^ ρ = c ^ ρ * N := by
        rw [hRr, Real.mul_rpow hc0.le (Real.rpow_nonneg hN0.le _),
          Real.rpow_inv_rpow hN0.le hρ.ne']
      rw [e, ← mul_assoc] at hnS
      exact hnS
    have h6 : ((0 + (N + 2 * N) + (2 * N + nS) : ℕ) : ℝ) ≤ (D * N : ℕ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hD5 hN0.le]
    exact (Nat.cast_le.1 h6).trans (Nat.mul_div_le n D)
  have herr : ∀ x : ℝ, 0 ≤ x → |F x - ap x|
      ≤ C8 * Rr ^ (-(α + k * ρ)) + (K + 2) * (1 / 2) ^ N + K * (9 / 16) ^ N := by
    intro x hx
    set U := cut Rr N x with hU
    have h0 : 0 ≤ (x / Rr) ^ (2 * N) := pow_nonneg (div_nonneg hx hRr0.le) _
    have hU0 : 0 ≤ U := inv_nonneg.2 (by linarith)
    have hU1 : U ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htl : x ≤ 2 * Rr → |F x - L - P.eval x| ≤ (1 / 2) ^ N := by
      intro h
      have h1 := htail N x (by
        rw [Complex.norm_real, Real.norm_of_nonneg hx]; linarith)
      have h2 := (Complex.abs_re_le_norm _).trans h1
      rw [re_sub_truncPoly] at h2
      have e : (G x).re = F x - L := by simp [hG, hF]
      rw [e] at h2
      refine h2.trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    have hfirst : |(F x - L - P.eval x) * U| ≤ (K + 2) * (1 / 2) ^ N := by
      rw [abs_mul, abs_of_nonneg hU0]
      have hh : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
      rcases le_total x (2 * Rr) with h | h
      · refine (mul_le_of_le_one_right (abs_nonneg _) hU1).trans ((htl h).trans ?_)
        exact le_mul_of_one_le_left hh (by linarith)
      · set t := x / (2 * Rr) with ht
        have ht1 : 1 ≤ t := (one_le_div (by positivity)).2 h
        have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
        have hxR : x / Rr = 2 * t := by rw [ht]; field_simp
        have hUt : U ≤ (4 ^ N)⁻¹ * (t ^ (2 * N))⁻¹ := by
          have e : ((x / Rr) ^ (2 * N)) = 4 ^ N * t ^ (2 * N) := by
            rw [hxR, mul_pow, pow_mul]; norm_num
          rw [← mul_inv, ← e]
          have : 0 < (x / Rr) ^ (2 * N) := by rw [e]; positivity
          exact inv_anti₀ this (by linarith)
        have hPx : |P.eval x| ≤ 2 * 2 ^ N * t ^ N := by
          have h1 : |P.eval x| ≤ ∑ j ∈ range (N + 1), 2 ^ N * t ^ N * (1 / 4) ^ j := by
            rw [hP, truncPoly, eval_finsetSum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            rw [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow, abs_of_nonneg hx]
            have h2 : |(a j).re| ≤ 2 ^ N / (8 * Rr) ^ j :=
              (Complex.abs_re_le_norm _).trans (hcoef j)
            refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)).trans ?_
            have e : 2 ^ N / (8 * Rr) ^ j * x ^ j = 2 ^ N * t ^ j * (1 / 4) ^ j := by
              rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_assoc, ← mul_pow]
              congr 2
              rw [ht]; field_simp; ring
            rw [e]
            have h3 : t ^ j ≤ t ^ N :=
              pow_le_pow_right₀ ht1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
            gcongr
          refine h1.trans ?_
          rw [← Finset.mul_sum]
          have h2 : ∑ j ∈ range (N + 1), (1 / 4 : ℝ) ^ j ≤ 2 := by
            refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              fun _ _ => by positivity).trans ?_
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
          refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))
        have hPU : |P.eval x| * U ≤ 2 * (1 / 2) ^ N := by
          refine (mul_le_mul hPx hUt hU0 (by positivity)).trans ?_
          have e : 2 * 2 ^ N * t ^ N * ((4 ^ N)⁻¹ * (t ^ (2 * N))⁻¹)
              = 2 * (1 / 2) ^ N * (t ^ N)⁻¹ := by
            have e4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
            have e2 : (1 / 2 : ℝ) ^ N = (2 ^ N)⁻¹ := by rw [one_div, inv_pow]
            rw [e4, e2, two_mul N, pow_add]
            have : t ^ N ≠ 0 := (pow_pos ht0 N).ne'
            have : (2 : ℝ) ^ N ≠ 0 := by positivity
            field_simp
          rw [e]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ ht1))
        have hbU : |F x - L| * U ≤ K * (1 / 2) ^ N := by
          refine mul_le_mul (hK x hx) ?_ hU0 hK0.le
          refine hUt.trans ?_
          have h1 : ((4 : ℝ) ^ N)⁻¹ ≤ (1 / 2) ^ N := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
          exact (mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ (one_le_pow₀ ht1))).trans h1
        refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hU0).trans ?_
        rw [add_mul]
        linarith
    have e : F x - ap x = (F x - L - P.eval x) * U + (1 - U) * (F x - L - S x) := by
      simp only [hap, ← hU]; ring
    have h2 := hSe x hx
    rw [← hU] at h2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (1 - U), abs_of_nonneg (show 0 ≤ 1 - U by linarith)]
    linarith
  refine R_le_of_isRat hrat fun x hx => (herr x hx).trans ?_
  -- conversion from `N` to `n`
  have hNs : 0 < (N : ℝ) ^ s := Real.rpow_pos_of_pos hN0 _
  have hpow : ∀ r : ℝ, (N : ℝ) ^ s * r ^ N ≤ 1 → r ^ N ≤ (N : ℝ) ^ (-s) := by
    intro r h
    rw [Real.rpow_neg hN0.le, ← one_div, le_div_iff₀ hNs, mul_comm]
    exact h
  have hR1 : Rr ^ (-(α + k * ρ)) = c ^ (-(α + k * ρ)) * (N : ℝ) ^ (-s) := by
    rw [hRr, Real.mul_rpow hc0.le (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
    congr 2
    rw [hs]; field_simp; ring
  have hNn : (N : ℝ) ^ (-s) ≤ (2 * D) ^ s * (n : ℝ) ^ (-s) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (lt_of_lt_of_le hD0 hnD)
    have hD0' : (0 : ℝ) < D := Nat.cast_pos.2 hD0
    have h1 : n ≤ 2 * D * N := by
      have h2 := Nat.div_add_mod n D
      have h3 := Nat.mod_lt n hD0
      have h4 : D ≤ D * N := Nat.le_mul_of_pos_right D hN1
      rw [← hN] at h2
      rw [mul_assoc]; omega
    have h5 : (n : ℝ) / (2 * D) ≤ N := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast h1
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow hn0.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * D),
      div_inv_eq_mul, mul_comm]
  have hNs0 : 0 ≤ (N : ℝ) ^ (-s) := Real.rpow_nonneg hN0.le _
  have h1 := mul_le_mul_of_nonneg_left (hpow _ h12) (show 0 ≤ K + 2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left (hpow _ h916) hK0.le
  have h3 : 0 ≤ C8 * c ^ (-(α + k * ρ)) + (2 * K + 2) := by positivity
  rw [hR1, hCf, mul_assoc (_ + (2 * K + 2))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hNn h3)
  linarith

/-- **Theorem 2**, the upper bound (4). The target is the real part of `f` on the ray, which is `f`
itself when `f` is real. The second part applies when it is bounded away from zero. For `k = 0`
there is no sign assumption. The bound needs only `ρ > 0`. -/
theorem theorem2_upper {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ α L : ℝ} (hρ : 0 < ρ)
    (hα : 0 < α) (k : ℕ) (hgrowth : ∃ A : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)))
    (hlim : (fun x : ℝ => (f x).re - L) =O[atTop] fun x : ℝ => x ^ (-α))
    (hsign : k ≠ 0 →
      (∀ᶠ x : ℝ in atTop, 0 ≤ iteratedDeriv k (fun t : ℝ => (f t).re) x) ∨
      (∀ᶠ x : ℝ in atTop, iteratedDeriv k (fun t : ℝ => (f t).re) x ≤ 0)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      R n (fun x => (f x).re) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) ∧
    ((∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 ≤ x → m ≤ |(f x).re|) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        R n (fun x => ((f x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) := by
  have h := upper_self hf hρ hα k hgrowth hlim hsign
  refine ⟨h, fun ⟨m, hm, hmf⟩ => ?_⟩
  obtain ⟨C, hC, h⟩ := h
  set s : ℝ := k + α / ρ with hs
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hα hρ)
  refine ⟨2 / m ^ 2 * (2 * C), by positivity, ?_⟩
  have htend : Tendsto (fun n : ℕ => 2 * C * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop).const_mul (2 * C)
  filter_upwards [h, htend.eventually (ge_mem_nhds (half_pos hm)), eventually_ge_atTop 1]
    with n hn hsm hn1
  have hns : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn1) _
  have hlt : R n (fun x => (f x).re) < ENNReal.ofReal (2 * C * (n : ℝ) ^ (-s)) := by
    refine lt_of_le_of_lt hn ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    nlinarith
  refine (R_inv_le hm hmf hlt hsm).trans (le_of_eq ?_)
  congr 1; ring

end ErdosReddyRational
