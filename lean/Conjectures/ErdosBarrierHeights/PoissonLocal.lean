module

public import Conjectures.ErdosBarrierHeights.Root
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Poisson mass at the moving threshold

For a Poisson mean `λ = L + O(log L)` and integers `m = b + a (t + o(1))`, where `a` and `b` are
the barrier scale and center, `a ^ 2 P(P = m) → exp (-t)`. The file also proves the geometric
bound for the masses beyond the threshold which dominates the sums of this quantity.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set
open scoped Topology

/-- The Poisson mass `exp (-λ) λ ^ n / n!`. -/
noncomputable def pmass (lam : ℝ) (n : ℕ) : ℝ := Real.exp (-lam) * lam ^ n / n.factorial

theorem pmass_nonneg {lam : ℝ} (h : 0 ≤ lam) (n : ℕ) : 0 ≤ pmass lam n := by
  unfold pmass; positivity

theorem one_add_mul_log_bound {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |(1 + y) * Real.log (1 + y) - y - y ^ 2 / 2| ≤ 4 * |y| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  set e := Real.log (1 + y) - y + y ^ 2 / 2 with he
  have h1 : |e| ≤ 2 * |y| ^ 3 := by
    have e1 : -y + y ^ 2 / 2 + Real.log (1 + y) = e := by rw [he]; ring
    rw [e1] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |y| ^ 3 := by positivity
    nlinarith
  have e2 : (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2 = -(y ^ 3 / 2) + (1 + y) * e := by
    rw [he]; ring
  rw [e2]
  have h2 : |1 + y| ≤ 3 / 2 := by
    have := abs_le.1 hy
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ |-(y ^ 3 / 2)| + |(1 + y) * e| := abs_add_le _ _
    _ = |y| ^ 3 / 2 + |1 + y| * |e| := by
        rw [abs_neg, abs_div, abs_pow, abs_mul]; norm_num
    _ ≤ |y| ^ 3 / 2 + 3 / 2 * (2 * |y| ^ 3) := by gcongr
    _ ≤ _ := by have : 0 ≤ |y| ^ 3 := by positivity
                linarith

section

variable {ι : Type*} {l : Filter ι} {L lam : ι → ℝ}

theorem mean_error_mul_tendsto (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |lam i - L i| ≤ C * Real.log (L i)) (n : ℕ) :
    Tendsto (fun i => barrierRoot (L i) ^ n * (lam i - L i) / √(L i)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  have h := (root_pow_div_sqrt_tendsto hL (n + 2)).const_mul (|C| * 2)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hC, log_le_root_sq hL, hL.eventually_gt_atTop 1] with i h1 h2 h3
  have hu := (barrierRoot_spec (zero_lt_one.trans h3)).1
  have hs : 0 < √(L i) := Real.sqrt_pos.2 (by linarith)
  have hl := Real.log_nonneg h3.le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (pow_pos hu n)]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  calc _ ≤ barrierRoot (L i) ^ n * (|C| * (2 * barrierRoot (L i) ^ 2)) := by
        have : |lam i - L i| ≤ |C| * (2 * barrierRoot (L i) ^ 2) :=
          h1.trans (mul_le_mul (le_abs_self C) h2.1 hl (abs_nonneg _))
        gcongr
    _ = _ := by ring

theorem mean_ratio_tendsto (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |lam i - L i| ≤ C * Real.log (L i)) :
    Tendsto (fun i => lam i / L i) l (𝓝 1) := by
  have h1 := mean_error_mul_tendsto hL hC 0
  have h2 : Tendsto (fun i => (√(L i))⁻¹) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have h3 := (h1.mul h2).const_add 1
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i h0
  have hs := Real.mul_self_sqrt h0.le
  have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
  rw [pow_zero, one_mul, ← div_eq_mul_inv, div_div, hs]
  field_simp
  ring

/-- The local limit at the moving threshold, first half of (7) in `PRIME-FACTORS.md`. -/
theorem local_limit (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |lam i - L i| ≤ C * Real.log (L i)) {m : ι → ℕ} {t : ℝ}
    (hm : Tendsto (fun i => ((m i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 t)) :
    Tendsto (fun i => barrierScale (L i) ^ 2 * pmass (lam i) (m i)) l (𝓝 (Real.exp (-t))) := by
  set u : ι → ℝ := fun i => barrierRoot (L i) with hu
  have hut : Tendsto u l atTop := barrierRoot_tendsto hL
  have hui : Tendsto (fun i => (u i)⁻¹) l (𝓝 0) := hut.inv_tendsto_atTop
  have hst : Tendsto (fun i => (√(L i))⁻¹) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have hrat := mean_ratio_tendsto hL hC
  have hrat' : Tendsto (fun i => L i / lam i) l (𝓝 1) := by
    have := hrat.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun i => by rw [inv_div]
  -- the corrected coordinate
  set τ : ι → ℝ := fun i => ((m i : ℝ) - barrierCenter (L i)) / barrierScale (L i) -
    u i ^ 1 * (lam i - L i) / √(L i) with hτ
  have hτt : Tendsto τ l (𝓝 t) := by
    have := hm.sub (mean_error_mul_tendsto hL hC 1)
    rwa [sub_zero] at this
  set D : ι → ℝ := fun i => u i + τ i * (u i)⁻¹ with hD
  have hDe : ∀ᶠ i in l, (m i : ℝ) - lam i = √(L i) * D i := by
    filter_upwards [hL.eventually_gt_atTop 0] with i h0
    have hu0 : 0 < u i := (barrierRoot_spec h0).1
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    simp only [hD, hτ, barrierScale, barrierCenter, pow_one]
    change _ = √(L i) * (u i + (((m i : ℝ) - (L i + √(L i) * u i)) / (√(L i) / u i) -
      u i * (lam i - L i) / √(L i)) * (u i)⁻¹)
    field_simp
    ring
  have hq : Tendsto (fun i => 1 + τ i * (u i)⁻¹ * (u i)⁻¹) l (𝓝 1) := by
    have := ((hτt.mul hui).mul hui).const_add 1
    simpa using this
  have hD3 : Tendsto (fun i => D i ^ 3 * (√(L i))⁻¹) l (𝓝 0) := by
    have h := (root_pow_div_sqrt_tendsto hL 3).mul (hq.pow 3)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hut.eventually_gt_atTop 0] with i h0
    simp only [hD]
    change u i ^ 3 / √(L i) * _ = _
    field_simp
  have hD1 : Tendsto (fun i => D i * (√(L i))⁻¹) l (𝓝 0) := by
    have h := (root_pow_div_sqrt_tendsto hL 1).mul hq
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hut.eventually_gt_atTop 0] with i h0
    simp only [hD]
    change u i ^ 1 / √(L i) * _ = _
    field_simp
  set y : ι → ℝ := fun i => D i * (√(L i))⁻¹ * (L i / lam i) with hy
  have hyt : Tendsto y l (𝓝 0) := by simpa using hD1.mul hrat'
  have hlampos : ∀ᶠ i in l, 0 < lam i := by
    filter_upwards [hrat.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
      hL.eventually_gt_atTop 0] with i h1 h0
    exact (div_pos_iff_of_pos_right h0).1 h1
  have hmy : ∀ᶠ i in l, (m i : ℝ) = lam i * (1 + y i) := by
    filter_upwards [hDe, hlampos, hL.eventually_gt_atTop 0] with i h1 h2 h0
    have hs := Real.mul_self_sqrt h0.le
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    have : lam i * y i = √(L i) * D i := by
      simp only [hy]
      field_simp
      nlinarith
    linarith
  -- the exponent
  have hEx : Tendsto (fun i => u i ^ 2 / 2 - lam i * ((1 + y i) * Real.log (1 + y i) - y i)) l
      (𝓝 (-t)) := by
    have hcub : Tendsto (fun i => lam i * ((1 + y i) * Real.log (1 + y i) - y i - y i ^ 2 / 2)) l
        (𝓝 0) := by
      have h := ((hD3.norm).mul (hrat'.pow 2)).const_mul 4
      simp only [norm_zero, zero_mul, mul_zero] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hyt).eventually_le_const
        (show (0 : ℝ) < 1 / 2 by norm_num), hlampos, hL.eventually_gt_atTop 0] with i h1 h2 h0
      have hs := Real.sq_sqrt h0.le
      have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2]
      refine (mul_le_mul_of_nonneg_left (one_add_mul_log_bound h1) h2.le).trans (le_of_eq ?_)
      simp only [hy, Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, abs_div, abs_of_pos hs0,
        abs_of_pos h0, abs_of_pos h2]
      have hLe : L i = √(L i) ^ 2 := hs.symm
      generalize √(L i) = s at *
      rw [hLe]
      field_simp
    have hquad : Tendsto (fun i => u i ^ 2 / 2 - lam i * (y i ^ 2 / 2)) l (𝓝 (-t)) := by
      have h1 : Tendsto (fun i => -(τ i + (τ i * (u i)⁻¹) ^ 2 / 2) * (L i / lam i) +
          (u i ^ 2 * (lam i - L i) / √(L i)) * (√(L i))⁻¹ * (L i / lam i) / 2) l
          (𝓝 (-(t + (t * 0) ^ 2 / 2) * 1 + 0 * 0 * 1 / 2)) :=
        ((hτt.add (((hτt.mul hui).pow 2).div_const 2)).neg.mul hrat').add
          ((((mean_error_mul_tendsto hL hC 2).mul hst).mul hrat').div_const 2)
      have e0 : -(t + (t * 0) ^ 2 / 2) * 1 + 0 * 0 * 1 / 2 = -t := by ring
      rw [e0] at h1
      refine h1.congr' ?_
      filter_upwards [hlampos, hL.eventually_gt_atTop 0, hut.eventually_gt_atTop 0]
        with i h2 h0 hu0
      have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
      have hLe : L i = √(L i) ^ 2 := (Real.sq_sqrt h0.le).symm
      simp only [hy, hD]
      generalize τ i = w at *
      generalize u i = v at *
      generalize √(L i) = s at *
      rw [hLe]
      field_simp
      ring
    have h := hquad.sub hcub
    rw [sub_zero] at h
    exact h.congr fun i => by ring
  -- the prefactor
  have hmt : Tendsto m l atTop := by
    have h1 : Tendsto (fun i => lam i * (1 + y i)) l atTop := by
      have hlamt : Tendsto lam l atTop := by
        refine (hL.atTop_mul_pos one_pos hrat).congr' ?_
        filter_upwards [hL.eventually_gt_atTop 0] with i h0
        field_simp
      refine hlamt.atTop_mul_pos one_pos ?_
      simpa using hyt.const_add 1
    exact tendsto_natCast_atTop_iff.1 (h1.congr' (hmy.mono fun i h => h.symm))
  have hpre : Tendsto (fun i => √(2 * Real.pi) * √(L i / lam i * (1 + y i)⁻¹ / 2) /
      Stirling.stirlingSeq (m i)) l (𝓝 1) := by
    have h1 : Tendsto (fun i => √(L i / lam i * (1 + y i)⁻¹ / 2)) l (𝓝 √(1 * (1 + 0)⁻¹ / 2)) :=
      ((hrat'.mul ((hyt.const_add 1).inv₀ (by norm_num))).div_const 2).sqrt
    have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hmt
    have h3 := (h1.const_mul √(2 * Real.pi)).div h2 (by positivity)
    have e : √(2 * Real.pi) * √(1 * (1 + 0)⁻¹ / 2) / √Real.pi = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_eq_one_iff_eq (by positivity)]
      congr 1; ring
    rw [e] at h3
    exact h3
  have hfin := hpre.mul ((Real.continuous_exp.tendsto _).comp hEx)
  rw [one_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [hmy, hlampos, hL.eventually_gt_atTop 0, hmt.eventually_gt_atTop 0] with i h1 h2 h0
    hm0
  have hm0' : (0 : ℝ) < m i := by exact_mod_cast hm0
  have hy0 : 0 < 1 + y i := by
    by_contra! h
    nlinarith
  rw [barrierScale_sq h0]
  have hst : Stirling.stirlingSeq (m i) ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    rw [hk]; exact (Stirling.stirlingSeq'_pos k).ne'
  have hfac : ((m i).factorial : ℝ) = Stirling.stirlingSeq (m i) *
      (√(2 * m i) * (m i / Real.exp 1) ^ (m i)) := by
    unfold Stirling.stirlingSeq
    rw [div_mul_cancel₀ _ (by positivity)]
  have hsq : √(L i / lam i * (1 + y i)⁻¹ / 2) = √(L i) / √(2 * m i) := by
    rw [← Real.sqrt_div h0.le, h1]
    congr 1
    field_simp
  have hpow : Real.exp (-lam i) * lam i ^ m i / (m i / Real.exp 1) ^ m i =
      Real.exp (-(lam i * ((1 + y i) * Real.log (1 + y i) - y i))) := by
    have e1 : lam i ^ m i / (m i / Real.exp 1) ^ m i =
        Real.exp (m i * (1 - Real.log (1 + y i))) := by
      rw [← div_pow, mul_comm, Real.exp_mul, Real.rpow_natCast]
      congr 1
      rw [Real.exp_sub, Real.exp_log hy0, h1]
      field_simp
    rw [mul_div_assoc, e1, ← Real.exp_add, h1]
    congr 1
    ring
  simp only [Function.comp, pmass]
  rw [hsq, hfac, sub_eq_add_neg, Real.exp_add, ← hpow]
  change _ = √(L i) * (√(2 * Real.pi) * Real.exp (u i ^ 2 / 2)) * _
  have : 0 < √(2 * (m i : ℝ)) := by positivity
  field_simp

end

end ErdosBarrierHeights
