import Conjectures.KrooNonsymmetricBodies.Basic

/-!
# Limits vanish opposite to a kink of the gauge

The analytic part of Proposition 4 of the written proof. Let `v` be a boundary point of a convex
body `K` with the origin in its interior, and suppose that `-v` is not in `K`. If the gauge of `K`
has a kink at `v` along some line, and is linear on both sides of `v` on this line, then every limit
of sums `h k + g k` vanishes at the boundary point in the direction of `-v`.
-/

open Filter Topology Set

namespace KrooNonsymmetricBodies

variable {d : ℕ} {K : Set (Fin d → ℝ)}

/-- The polynomial `g + l h` on the line `t ↦ v + t w`, for a linear functional `l`. -/
private lemma exists_mixed_restriction {n : ℕ} {h g : MvPolynomial (Fin d) ℝ}
    (hh : h.IsHomogeneous n) (hg : g.IsHomogeneous (n + 1)) (l : (Fin d → ℝ) →L[ℝ] ℝ)
    (v w : Fin d → ℝ) : ∃ P : Polynomial ℝ, P.natDegree ≤ n + 1 ∧ ∀ t : ℝ, P.eval t =
      MvPolynomial.eval (v + t • w) g + l (v + t • w) * MvPolynomial.eval (v + t • w) h := by
  obtain ⟨P, hP, hPe⟩ := exists_line_restriction hh.totalDegree_le v w
  obtain ⟨Q, hQ, hQe⟩ := exists_line_restriction hg.totalDegree_le v w
  refine ⟨Q + (Polynomial.C (l w) * Polynomial.X + Polynomial.C (l v)) * P, ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_add_le_of_degree_le hQ (Polynomial.natDegree_mul_le.trans ?_)
    have := Polynomial.natDegree_linear_le (a := l w) (b := l v)
    omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hPe, hQe, map_add, map_smul, smul_eq_mul]
    ring

lemma IsPairLimit.continuousOn {S : Set (Fin d → ℝ)} {N : ℕ → ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsPairLimit S N f) : ContinuousOn f S := by
  obtain ⟨h, g, -, -, hu⟩ := hf
  exact hu.continuousOn (Frequently.of_forall fun k ↦
    ((MvPolynomial.continuous_eval _).add (MvPolynomial.continuous_eval _)).continuousOn)

/-- Let the gauge of `K` be `l₁` on the segment from `v - τ w` to `v` and `l₂` on the segment from
`v` to `v + τ w`, where `l₁` and `l₂` are linear functionals with `l₁ v = l₂ v = 1` and
`l₁ w < l₂ w`. If `-v` is not in `K`, then every limit of sums `h k + g k` along degrees that tend
to infinity vanishes at the boundary point `-v / p (-v)`, where `p` is the gauge. -/
theorem limit_eq_zero_of_kink (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) {v w : Fin d → ℝ} (hv' : -v ∉ K)
    {l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ} (h1 : l₁ v = 1) (h2 : l₂ v = 1) (hκ : l₁ w < l₂ w)
    {τ : ℝ} (hτ : 0 < τ) (hneg : ∀ t, -τ ≤ t → t ≤ 0 → gauge K (v + t • w) = l₁ (v + t • w))
    (hpos : ∀ t, 0 ≤ t → t ≤ τ → gauge K (v + t • w) = l₂ (v + t • w))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {f : (Fin d → ℝ) → ℝ}
    (hf : IsPairLimit (frontier K) N f) : f ((gauge K (-v))⁻¹ • -v) = 0 := by
  have hfc := hf.continuousOn
  obtain ⟨h, g, hh, hg, hu⟩ := hf
  have hp : Continuous (gauge K) := continuous_gauge hc (mem_interior_iff_mem_nhds.1 h0)
  have hv1 : gauge K v = 1 := by simpa [h1] using hneg 0 (by linarith) le_rfl
  have ha : 1 < gauge K (-v) := (one_lt_gauge_iff hc hK h0).2 hv'
  set a : ℝ := gauge K (-v) with hadef
  by_contra hne
  set c : ℝ := |f (a⁻¹ • -v)| / 3 with hcdef
  have hc0 : 0 < c := by have := abs_pos.2 hne; positivity
  set a₁ : ℝ := (2 + a) / 3 with ha₁
  set a₂ : ℝ := (1 + 2 * a) / 3 with ha₂
  have h01 : 0 < a₁ := by rw [ha₁]; linarith
  have h12 : a₁ < a₂ := by rw [ha₁, ha₂]; linarith
  -- a neighbourhood of `0` on the line
  have hx : Continuous fun t : ℝ ↦ v + t • w := by fun_prop
  have hne0 : ∀ x : Fin d → ℝ, 0 < gauge K (-x) → x ≠ 0 := by
    rintro x hx rfl; simp at hx
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), gauge K (v + t • w) < a₁ :=
    (hp.comp hx).continuousAt.eventually_lt_const (by simp [hv1, ha₁]; linarith)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), a₂ < gauge K (-(v + t • w)) :=
    (hp.comp hx.neg).continuousAt.eventually_const_lt (by simp [← hadef, ha₂]; linarith)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ),
      2 * c < |f ((gauge K (-(v + t • w)))⁻¹ • -(v + t • w))| := by
    have hφ : ContinuousAt (fun t : ℝ ↦ (gauge K (-(v + t • w)))⁻¹ • -(v + t • w)) 0 := by
      refine ContinuousAt.smul (ContinuousAt.inv₀ (hp.comp hx.neg).continuousAt ?_)
        hx.neg.continuousAt
      change gauge K (-(v + (0 : ℝ) • w)) ≠ 0
      rw [zero_smul, add_zero]
      exact (zero_lt_one.trans ha).ne'
    have hmem : a⁻¹ • -v ∈ frontier K :=
      inv_gauge_smul_mem_frontier hc hK h0 (neg_ne_zero.2 (hne0 v (by linarith)))
    have hφ' : Tendsto (fun t : ℝ ↦ (gauge K (-(v + t • w)))⁻¹ • -(v + t • w)) (𝓝 0)
        (𝓝[frontier K] (a⁻¹ • -v)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [ContinuousAt, ← hadef] using hφ, ?_⟩
      filter_upwards [e2] with t ht
      exact inv_gauge_smul_mem_frontier hc hK h0
        (neg_ne_zero.2 (hne0 _ (h01.trans (h12.trans ht))))
    have := ((hfc _ hmem).tendsto.comp hφ').abs
    exact this.eventually_const_lt (by rw [hcdef]; linarith [abs_pos.2 hne])
  obtain ⟨τ₁, hτ₁, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  set σ : ℝ := min τ (τ₁ / 2) with hσ
  have hσ0 : 0 < σ := by positivity
  have hστ : σ ≤ τ := min_le_left _ _
  have hσ1 : σ < τ₁ := (min_le_right _ _).trans_lt (by linarith)
  have hnear : ∀ t : ℝ, |t| ≤ σ → gauge K (v + t • w) < a₁ ∧ a₂ < gauge K (-(v + t • w)) ∧
      2 * c < |f ((gauge K (-(v + t • w)))⁻¹ • -(v + t • w))| := fun t ht ↦
    hball (by rw [Real.dist_eq, sub_zero]; linarith)
  -- the point `t` at which the two bounds are compared
  obtain ⟨t, ht0, htσ, htb⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ a₁ * Real.exp (2 * √(t / σ)) < a₂ := by
    have h3 : ContinuousAt (fun t : ℝ ↦ a₁ * Real.exp (2 * √(t / σ))) 0 := by fun_prop
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a₁ * Real.exp (2 * √(t / σ)) < a₂ :=
      (h3.eventually_lt_const (by simpa using h12)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, h5, h6⟩ := (h4.and (Ioc_mem_nhdsGT hσ0)).exists
    exact ⟨t, h6.1, h6.2, h5⟩
  set b : ℝ := a₁ * Real.exp (2 * √(t / σ)) with hb
  have hab : a₁ ≤ b := le_mul_of_one_le_right h01.le (Real.one_le_exp (by positivity))
  have hb0 : 0 < b := h01.trans_le hab
  obtain ⟨hpt, hPt, hft⟩ := hnear t (by rwa [abs_of_pos ht0])
  set P : ℝ := gauge K (-(v + t • w)) with hPdef
  have hbP : b < P := htb.trans hPt
  have hP0 : 0 < P := hb0.trans hbP
  -- a uniform bound for the approximating sums
  obtain ⟨C₀, hC₀⟩ := (hK.of_isClosed_subset isClosed_frontier
    hK.isClosed.frontier_subset).exists_bound_of_continuousOn hfc
  set C : ℝ := |C₀| + 1 with hCdef
  have hC : 0 < C := by positivity
  set κ : ℝ := l₂ w - l₁ w with hκdef
  have hκ0 : 0 < κ := sub_pos.2 hκ
  set D : ℝ := 2 * P * (2 * C / (κ * t)) + C with hD
  have hlim : Tendsto (fun k ↦ D * (b / P) ^ (N k + 1)) atTop (𝓝 0) := by
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb0.le hP0.le)
      ((div_lt_one hP0).2 hbP)).comp ((tendsto_add_atTop_nat 1).comp hN)
    simpa using h3.const_mul D
  obtain ⟨k, hk1, hk2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu (min c 1)
    (lt_min hc0 one_pos)).and (hlim.eventually_lt_const hc0)).exists
  set n := N k with hn
  set F : (Fin d → ℝ) → ℝ :=
    fun x ↦ MvPolynomial.eval x (h k) + MvPolynomial.eval x (g k) with hF
  have hFf : ∀ x ∈ frontier K, |f x - F x| < min c 1 := fun x hx ↦ hk1 x hx
  have hFC : ∀ x ∈ frontier K, |F x| ≤ C := by
    intro x hx
    have h3 := (hFf x hx).trans_le (min_le_right _ _)
    have h4 : |f x| ≤ C₀ := hC₀ x hx
    have h5 := abs_sub_abs_le_abs_sub (F x) (f x)
    rw [abs_sub_comm] at h5
    rw [hCdef]; linarith [le_abs_self C₀]
  have hbd : ∀ s : ℝ, |s| ≤ σ → |gauge K (v + s • w) ^ (n + 1) *
      F ((gauge K (v + s • w))⁻¹ • (v + s • w))| ≤ C * a₁ ^ (n + 1) := by
    intro s hs
    obtain ⟨h3, h4, -⟩ := hnear s hs
    have hx0 := hne0 _ (h01.trans (h12.trans h4))
    have h5 := hFC _ (inv_gauge_smul_mem_frontier hc hK h0 hx0)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (gauge_nonneg _) _), mul_comm]
    have h6 : gauge K (v + s • w) ^ (n + 1) ≤ a₁ ^ (n + 1) :=
      pow_le_pow_left₀ (gauge_nonneg _) h3.le _
    exact mul_le_mul h5 h6 (pow_nonneg (gauge_nonneg _) _) hC.le
  have hxt0 := hne0 _ hP0
  obtain ⟨q, hq, hqe⟩ := exists_mixed_restriction (hh k) (hg k) l₁ v w
  have hq1 : ∀ s, -σ ≤ s → s ≤ 0 → |q.eval s| ≤ C * a₁ ^ (n + 1) := by
    intro s hs hs0
    have hs' : |s| ≤ σ := by rw [abs_of_nonpos hs0]; linarith
    obtain ⟨h3, h4, -⟩ := hnear s hs'
    rw [hqe, ← hneg s (by linarith) hs0,
      gauge_identity hK h0 (hne0 _ (h01.trans (h12.trans h4))) (hh k) (hg k)]
    exact hbd s hs'
  have hq2 := abs_eval_le_exp hq (by positivity) hσ0 hq1 ht0.le
  have hq3 : C * a₁ ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (2 * √(t / σ))) =
      C * b ^ (n + 1) := by
    rw [Real.exp_nat_mul, hb, mul_pow]; ring
  rw [hq3] at hq2
  set H : ℝ := MvPolynomial.eval (v + t • w) (h k) with hHdef
  have hbd' : |gauge K (v + t • w) ^ (n + 1) * F ((gauge K (v + t • w))⁻¹ • (v + t • w))| ≤
      C * b ^ (n + 1) := (hbd t (by rwa [abs_of_pos ht0])).trans (by gcongr)
  -- the upper bound for `h`
  have hup : |H| ≤ 2 * C / (κ * t) * b ^ (n + 1) := by
    have h3 : κ * t * H = gauge K (v + t • w) ^ (n + 1) *
        F ((gauge K (v + t • w))⁻¹ • (v + t • w)) - q.eval t := by
      rw [hF, ← gauge_identity hK h0 hxt0 (hh k) (hg k), hqe,
        hpos t ht0.le (htσ.trans hστ)]
      simp only [map_add, map_smul, smul_eq_mul, h1, h2, hκdef, hHdef]
      ring
    have h4 : κ * t * |H| ≤ 2 * C * b ^ (n + 1) := by
      rw [← abs_of_pos (mul_pos hκ0 ht0), ← abs_mul, h3]
      exact (abs_sub _ _).trans (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- the lower bound for `h`
  have hlow : c * P ^ (n + 1) ≤ 2 * P * |H| + C * b ^ (n + 1) := by
    have h3 := gauge_identity_sub hK h0 hxt0 (hh k) (hg k)
    have hmem := inv_gauge_smul_mem_frontier hc hK h0 (neg_ne_zero.2 hxt0)
    have h4 : c ≤ |F (P⁻¹ • -(v + t • w))| := by
      have h5 := (hFf _ hmem).trans_le (min_le_left _ _)
      have h6 := abs_sub_abs_le_abs_sub (f (P⁻¹ • -(v + t • w))) (F (P⁻¹ • -(v + t • w)))
      linarith
    have h7 : (-1 : ℝ) ^ n * P ^ (n + 1) * F (P⁻¹ • -(v + t • w)) =
        (gauge K (v + t • w) + P) * H - gauge K (v + t • w) ^ (n + 1) *
          F ((gauge K (v + t • w))⁻¹ • (v + t • w)) := by
      rw [hPdef, hHdef, h3]; ring
    have h8 : |(-1 : ℝ) ^ n * P ^ (n + 1) * F (P⁻¹ • -(v + t • w))| =
        P ^ (n + 1) * |F (P⁻¹ • -(v + t • w))| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hP0 _)]
    have h9 : |(gauge K (v + t • w) + P) * H| ≤ 2 * P * |H| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (gauge_nonneg _) hP0.le)]
      gcongr; linarith
    calc c * P ^ (n + 1) ≤ P ^ (n + 1) * |F (P⁻¹ • -(v + t • w))| := by
          rw [mul_comm]; gcongr
      _ = _ := h8.symm
      _ ≤ _ := by rw [h7]; exact (abs_sub _ _).trans (by linarith)
  have hfin : c * P ^ (n + 1) ≤ D * b ^ (n + 1) := by
    refine hlow.trans ?_
    rw [hD, add_mul (2 * P * _), mul_assoc (2 * P)]
    gcongr
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hP0 _)] at hk2
  linarith

end KrooNonsymmetricBodies
