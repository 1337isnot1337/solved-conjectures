import Conjectures.HadamardGapLowerGrowth.Rescale
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of the rescaled series

The rescaled functions converge along a fixed nonprincipal ultrafilter on the index `m`. This
replaces the passage to a subsequence in Section 3 of the written proof. By the maximum principle
the limit is a single exponential function, which is (12), and the coefficients of the rescaled
series converge to those of the limit, which replaces (13) to (15).
-/

open MeasureTheory Real Complex Filter Topology

namespace HadamardGapLowerGrowth

/-- The ultrafilter along which all limits in `m` are taken. -/
noncomputable abbrev UF : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

lemma exists_lim {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (x : ℕ → E) (C : ℝ)
    (h : ∀ m, ‖x m‖ ≤ C) : ∃ y, Tendsto x UF (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
    ((hyperfilter ℕ).map x) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun m => by simpa using h m)
  exact ⟨y, hy⟩

/-- The parameter `p = m + 3`. -/
noncomputable def pm (m : ℕ) : ℝ := m + 3

lemma three_le_pm (m : ℕ) : 3 ≤ pm m := by unfold pm; linarith [m.cast_nonneg (α := ℝ)]

lemma tendsto_pm : Tendsto pm UF atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left
    Nat.hyperfilter_le_atTop

lemma tendsto_two_div_pm : Tendsto (fun m => 2 / pm m) UF (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_pm

/-- The limit function `ζ e^{iλw}`. -/
noncomputable def Lim (ζ : ℂ) (lam : ℝ) (w : ℂ) : ℂ := ζ * cexp (I * lam * w)

section
variable {q ℓ : ℝ} {b : ℕ → ℕ → ℂ} {l : ℕ → ℕ → ℝ} {ν : ℕ → ℕ} {B : ℕ → Set ℝ} {Y : ℕ → ℝ}

lemma Phi_bound (hℓ : 0 < ℓ) (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m)) (w : ℂ)
    (hw : -1 < w.im) : ∃ C, ∀ m, ‖Phi (b m) (l m) w‖ ≤ C := by
  obtain ⟨ρ, hρ0, h1, h2⟩ : ∃ ρ, 0 < ρ ∧ -1 + ρ ≤ w.im ∧ -1 + ρ ≤ 0 :=
    ⟨min (w.im + 1) 1, lt_min (by linarith) one_pos, by linarith [min_le_left (w.im + 1) 1],
      by linarith [min_le_right (w.im + 1) 1]⟩
  refine ⟨2 * ℓ + 2 * gc q / ρ * ‖w - 0‖, fun m => ?_⟩
  have h3 := (H m).Phi_lip hρ0 h1 (w' := 0) (by simpa using h2)
  have h4 : ‖Phi (b m) (l m) 0‖ ≤ 2 * ℓ := by
    refine ((H m).le_zero).trans ?_
    have h5 : 2 / pm m ≤ 1 := by
      rw [div_le_one (by linarith [three_le_pm m])]; linarith [three_le_pm m]
    nlinarith
  calc _ = ‖(Phi (b m) (l m) w - Phi (b m) (l m) 0) + Phi (b m) (l m) 0‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The limit (12) of the rescaled functions. The number `λ` is the limit of the frequencies of the
largest terms. -/
theorem exists_limit (hℓ : 0 < ℓ)
    (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m)) :
    ∃ (lam : ℝ) (ζ : ℂ), 0 ≤ lam ∧ lam ≤ 1 ∧ ‖ζ‖ = ℓ ∧
      Tendsto (fun m => l m (ν m)) UF (𝓝 lam) ∧
      ∀ K : Set ℂ, K ⊆ {w | -1 < w.im} → IsCompact K →
        TendstoUniformlyOn (fun m => Phi (b m) (l m)) (Lim ζ lam) UF K := by
  have hq := (H 0).freq.one_lt
  have hg := one_lt_gc hq
  obtain ⟨lam, hlam⟩ := exists_lim (fun m => l m (ν m)) 1 fun m => by
    rw [Real.norm_eq_abs, abs_of_pos ((H m).freq.pos _)]; exact (H m).top_lt
  have hlam0 : 0 ≤ lam := ge_of_tendsto' hlam fun m => ((H m).freq.pos _).le
  have hlam1 : lam ≤ 1 := le_of_tendsto' hlam fun m => (H m).top_lt
  have hex : ∀ w : ℂ, ∃ y, -1 < w.im → Tendsto (fun m => Phi (b m) (l m) w) UF (𝓝 y) := by
    intro w
    by_cases hw : -1 < w.im
    · obtain ⟨C, hC⟩ := Phi_bound hℓ H w hw
      obtain ⟨y, hy⟩ := exists_lim _ C hC
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose L hL using hex
  set P : Set ℂ := {w | -1 < w.im} with hP
  have hPo : IsOpen P := isOpen_lt continuous_const Complex.continuous_im
  have h0P : (0 : ℂ) ∈ P := by simp [hP]
  -- locally uniform convergence
  have hloc : TendstoLocallyUniformlyOn (fun m => Phi (b m) (l m)) L UF P := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε w hw
    obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ -1 + ρ < w.im :=
      ⟨(w.im + 1) / 2, by have : -1 < w.im := hw; linarith, by have : -1 < w.im := hw; linarith⟩
    set C := 2 * gc q / ρ with hCdef
    have hC : 0 < C := by positivity
    have ho : IsOpen {w : ℂ | -1 + ρ < w.im} := isOpen_lt continuous_const Complex.continuous_im
    refine ⟨{w | -1 + ρ < w.im} ∩ Metric.ball w (ε / (4 * C)), mem_nhdsWithin_of_mem_nhds
      (inter_mem (ho.mem_nhds hρ) (Metric.ball_mem_nhds _ (by positivity))), ?_⟩
    filter_upwards [(hL w hw).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))]
      with m hm v hv
    have hvP : -1 < v.im := by have : -1 + ρ < v.im := hv.1; linarith
    have hvw : C * ‖v - w‖ ≤ ε / 4 := by
      have : ‖v - w‖ < ε / (4 * C) := by simpa [dist_eq_norm] using hv.2
      calc _ ≤ C * (ε / (4 * C)) := by gcongr
        _ = _ := by field_simp
    have h1 : ∀ i, ‖Phi (b i) (l i) v - Phi (b i) (l i) w‖ ≤ ε / 4 := fun i =>
      ((H i).Phi_lip hρ0 (le_of_lt hv.1) hρ.le).trans hvw
    have h2 : ‖L v - L w‖ ≤ ε / 4 := le_of_tendsto' ((hL v hvP).sub (hL w hw)).norm h1
    have h3 : ‖Phi (b m) (l m) w - L w‖ < ε / 4 := by simpa [dist_eq_norm] using hm
    rw [dist_eq_norm]
    calc _ = ‖(L v - L w) - (Phi (b m) (l m) w - L w)
          - (Phi (b m) (l m) v - Phi (b m) (l m) w)‖ := by congr 1; ring
      _ ≤ ‖L v - L w‖ + ‖Phi (b m) (l m) w - L w‖
          + ‖Phi (b m) (l m) v - Phi (b m) (l m) w‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < _ := by linarith [h1 m]
  have hdiff : DifferentiableOn ℂ L P :=
    hloc.differentiableOn (Eventually.of_forall fun m => (H m).differentiableOn_Phi) hPo
  -- the lower bound for the limit
  have hlow : ∀ w ∈ P, ℓ * rexp (-(lam * w.im)) ≤ ‖L w‖ := by
    intro w hw
    have hw' : -1 < w.im := hw
    set ρ := w.im + 1
    have hρ0 : 0 < ρ := by simp only [ρ]; linarith
    have t1 : Tendsto (fun m => (1 - 2 / pm m) * ℓ * rexp (-(l m (ν m) * w.im))) UF
        (𝓝 ((1 - 0) * ℓ * rexp (-(lam * w.im)))) :=
      ((tendsto_const_nhds.sub tendsto_two_div_pm).mul_const _).mul
        ((Real.continuous_exp.tendsto _).comp (hlam.mul_const _).neg)
    have t2 : Tendsto (fun m => ‖Phi (b m) (l m) w‖ + 2 * gc q / ρ * (2 / pm m)) UF
        (𝓝 (‖L w‖ + 2 * gc q / ρ * 0)) :=
      (hL w hw).norm.add (tendsto_const_nhds.mul tendsto_two_div_pm)
    rw [sub_zero, one_mul] at t1
    rw [mul_zero, add_zero] at t2
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [tendsto_pm.eventually_ge_atTop (|w.re| + 1),
      tendsto_pm.eventually_ge_atTop w.im] with m h1 h2
    have h3 := three_le_pm m
    have h4 : 2 / pm m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    obtain ⟨u, hu, huB⟩ := (H m).exists_near h3 (u := w.re) (by linarith)
    have h5 := (H m).lower u w.im huB (by linarith [(H m).one_lt]) h2 (ν m)
    rw [c, (H m).top, one_mul] at h5
    have e : F (b m) (l m) w.im u = Phi (b m) (l m) (u + w.im * I) := by
      rw [Phi]; simp
    rw [e] at h5
    refine h5.trans ?_
    have h6 := (H m).Phi_lip hρ0 (w := u + w.im * I) (w' := w) (by simp [ρ]) (by simp [ρ])
    have h7 : ‖(u : ℂ) + w.im * I - w‖ ≤ 2 / pm m := by
      have : (u : ℂ) + w.im * I - w = ((u - w.re : ℝ) : ℂ) := by
        push_cast; linear_combination Complex.re_add_im w
      rw [this, Complex.norm_real]; exact hu
    calc _ = ‖Phi (b m) (l m) w + (Phi (b m) (l m) (u + w.im * I) - Phi (b m) (l m) w)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h6.trans (by gcongr))
  have hnorm0 : ‖L 0‖ = ℓ := by
    have t1 : Tendsto (fun m => (1 - 2 / pm m) * ℓ) UF (𝓝 ((1 - 0) * ℓ)) :=
      (tendsto_const_nhds.sub tendsto_two_div_pm).mul_const _
    have t2 : Tendsto (fun m => (1 + 2 / pm m) * ℓ) UF (𝓝 ((1 + 0) * ℓ)) :=
      (tendsto_const_nhds.add tendsto_two_div_pm).mul_const _
    have h1 := le_of_tendsto_of_tendsto' t1 (hL 0 h0P).norm fun m => (H m).ge_zero
    have h2 := le_of_tendsto_of_tendsto' (hL 0 h0P).norm t2 fun m => (H m).le_zero
    linarith
  -- the maximum principle
  have hLne : ∀ w ∈ P, L w ≠ 0 := fun w hw h => by
    have := hlow w hw
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have hquot : ∀ w ∈ P, cexp (I * lam * w) / L w = 1 / L 0 := by
    have hpre : IsPreconnected P := (convex_halfSpace_im_gt (-1)).isPreconnected
    have hd : DifferentiableOn ℂ (fun w => cexp (I * lam * w) / L w) P :=
      DifferentiableOn.div (by fun_prop) hdiff hLne
    have hmax : IsMaxOn (norm ∘ fun w => cexp (I * lam * w) / L w) P 0 := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Function.comp, norm_div, mul_zero, Complex.exp_zero, norm_one,
        hnorm0]
      have h1 : ‖cexp (I * lam * w)‖ = rexp (-(lam * w.im)) := by
        rw [Complex.norm_exp]; congr 1; simp
      rw [h1, div_le_div_iff₀ (norm_pos_iff.2 (hLne w hw)) hℓ]
      linarith [hlow w hw]
    intro w hw
    have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hpre hPo hd h0P hmax hw
    simpa using this
  have hLim : Set.EqOn L (Lim (L 0) lam) P := fun w hw => by
    have h1 := hquot w hw
    rw [div_eq_div_iff (hLne w hw) (hLne 0 h0P)] at h1
    rw [Lim]; linear_combination -h1
  refine ⟨lam, L 0, hlam0, hlam1, hnorm0, hlam, fun K hK hKc => ?_⟩
  exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact hPo).1 hloc K hK hKc).congr_right
    (hLim.mono hK)

/-! ### The coefficients -/

/-- The limit form of (13), with a mean value over `(-R, R]` in place of a Schwartz function. -/
lemma approx {lam : ℝ} {ζ : ℂ} (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m))
    (hconv : ∀ K : Set ℂ, K ⊆ {w | -1 < w.im} → IsCompact K →
        TendstoUniformlyOn (fun m => Phi (b m) (l m)) (Lim ζ lam) UF K)
    {R δ τ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ᶠ m in UF, ∀ k, δ ≤ l m k →
      ‖dif (b m) (l m) k - ζ * ((1 - rexp (-lam) : ℝ) : ℂ) * ∫ u, ex (lam - l m k) u ∂iv (-R) R‖
        ≤ 2 * gc q ^ 2 / (R * δ) + 2 * τ := by
  have hlt : -R < R := by linarith
  have := isProb_iv hlt
  set K₀ : Set ℂ := (fun u : ℝ => (u : ℂ)) '' Set.Icc (-R) R with hK₀
  set K₁ : Set ℂ := (fun u : ℝ => (u : ℂ) + I) '' Set.Icc (-R) R with hK₁
  have c0 : IsCompact K₀ := isCompact_Icc.image (by fun_prop)
  have c1 : IsCompact K₁ := isCompact_Icc.image (by fun_prop)
  have s0 : K₀ ⊆ {w | -1 < w.im} := by rintro _ ⟨u, -, rfl⟩; simp
  have s1 : K₁ ⊆ {w | -1 < w.im} := by
    rintro _ ⟨u, -, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.I_im]; norm_num
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv K₀ s0 c0) τ hτ,
    Metric.tendstoUniformlyOn_iff.1 (hconv K₁ s1 c1) τ hτ] with m h0 h1 k hk
  have h2 := (H m).extract hR hδ hk
  have e1 : ∀ u : ℝ, ζ * ((1 - rexp (-lam) : ℝ) : ℂ) * ex (lam - l m k) u
      = (Lim ζ lam u - Lim ζ lam (u + I)) * ex (-l m k) u := by
    intro u
    have e2 : Lim ζ lam u = ζ * ex lam u := by
      rw [Lim, ex]; congr 2; push_cast; ring
    have e3 : Lim ζ lam (u + I) = ζ * ((rexp (-lam) : ℝ) : ℂ) * ex lam u := by
      rw [Lim, ex, mul_assoc ζ, Complex.ofReal_exp, ← Complex.exp_add]; congr 2; push_cast
      linear_combination (lam : ℂ) * Complex.I_sq
    rw [e2, e3, sub_eq_add_neg lam, ← ex_mul]; push_cast; ring
  rw [← integral_const_mul]
  simp only [e1]
  have i1 : Integrable (fun u : ℝ => (Phi (b m) (l m) u - Phi (b m) (l m) (u + I))
      * ex (-l m k) u) (iv (-R) R) := by
    simp only [(H m).Phi_sub_eq]
    refine Integrable.of_bound (((continuous_G (H m).summ_dif _).mul
      (continuous_ex _)).aestronglyMeasurable) (∑' i, ‖dif (b m) (l m) i‖)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_ex, mul_one]; exact norm_G_le (H m).summ_dif _ u
  have i2 : Integrable (fun u : ℝ => (Lim ζ lam u - Lim ζ lam (u + I)) * ex (-l m k) u)
      (iv (-R) R) := by
    simp only [← e1]
    exact (HadamardGapDeficiency.integrable_ex _).const_mul _
  have h3 : ‖∫ u : ℝ, (Phi (b m) (l m) u - Phi (b m) (l m) (u + I)) * ex (-l m k) u ∂iv (-R) R
      - ∫ u : ℝ, (Lim ζ lam u - Lim ζ lam (u + I)) * ex (-l m k) u ∂iv (-R) R‖ ≤ 2 * τ := by
    rw [← integral_sub i1 i2]
    have := norm_integral_le_of_norm_le_const (μ := iv (-R) R) (C := 2 * τ)
      (f := fun u : ℝ => (Phi (b m) (l m) u - Phi (b m) (l m) (u + I)) * ex (-l m k) u
        - (Lim ζ lam u - Lim ζ lam (u + I)) * ex (-l m k) u) ?_
    · simpa using this
    · filter_upwards [ae_iv (-R) R] with u hu
      have hu' : u ∈ Set.Icc (-R) R := ⟨hu.1.le, hu.2⟩
      have a0 := h0 u ⟨u, hu', rfl⟩
      have a1 := h1 (u + I) ⟨u, hu', rfl⟩
      rw [dist_eq_norm, norm_sub_rev] at a0
      rw [dist_eq_norm] at a1
      rw [← sub_mul, norm_mul, norm_ex, mul_one]
      calc _ = ‖(Phi (b m) (l m) u - Lim ζ lam u)
            + (Lim ζ lam (u + I) - Phi (b m) (l m) (u + I))‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  rw [norm_sub_rev] at h2
  calc _ = ‖(dif (b m) (l m) k
        - ∫ u : ℝ, (Phi (b m) (l m) u - Phi (b m) (l m) (u + I)) * ex (-l m k) u ∂iv (-R) R)
        + (∫ u : ℝ, (Phi (b m) (l m) u - Phi (b m) (l m) (u + I)) * ex (-l m k) u ∂iv (-R) R
          - ∫ u : ℝ, (Lim ζ lam u - Lim ζ lam (u + I)) * ex (-l m k) u ∂iv (-R) R)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h3)

/-- Statement (i) of Section 3, for all indices other than that of the largest term. -/
lemma coef_small {lam : ℝ} {ζ : ℂ} (hlam0 : 0 ≤ lam)
    (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m))
    (hlam : Tendsto (fun m => l m (ν m)) UF (𝓝 lam))
    (hconv : ∀ K : Set ℂ, K ⊆ {w | -1 < w.im} → IsCompact K →
        TendstoUniformlyOn (fun m => Phi (b m) (l m)) (Lim ζ lam) UF K)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ m in UF, ∀ k, k ≠ ν m → δ ≤ l m k → ‖b m k‖ ≤ η := by
  have hg := one_lt_gc (H 0).freq.one_lt
  set g := gc q
  have hκ : 0 < 1 - rexp (-δ) := by linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)]
  set κ := 1 - rexp (-δ)
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * g ^ 2 / δ + ‖ζ‖ * (2 * g / δ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * A / (η * κ) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hAR : A / R = η * κ / 2 := by rw [hR]; field_simp
  filter_upwards [approx H hconv hR0 hδ (show 0 < η * κ / 4 by positivity),
    hlam.eventually (Metric.ball_mem_nhds _ (show 0 < δ / (2 * g) by positivity))]
    with m h1 h2 k hk hkδ
  have h3 := h1 k hkδ
  have h4 := (H m).freq.le_abs_sub (Ne.symm hk) hkδ
  rw [Real.dist_eq] at h2
  have hsum : δ / (2 * g) + δ / (2 * g) = δ / g := by field_simp; ring
  have h5 : δ / (2 * g) ≤ |lam - l m k| := by
    have := abs_sub_le (l m (ν m)) lam (l m k)
    linarith
  have hpos : 0 < δ / (2 * g) := by positivity
  have h6 : ‖∫ u, ex (lam - l m k) u ∂iv (-R) R‖ ≤ 2 * g / δ / R := by
    refine (decay_iv (by linarith) _ (abs_pos.1 (hpos.trans_le h5))).trans ?_
    calc _ ≤ 2 / (R - -R) / (δ / (2 * g)) := by
          have : 0 < R - -R := by linarith
          gcongr
      _ = _ := by field_simp; ring
  have h7 : ‖((1 - rexp (-lam) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · linarith [Real.exp_pos (-lam)]
    · linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hlam0)]
  have h8 : ‖dif (b m) (l m) k‖ ≤ η * κ := by
    calc _ = ‖(dif (b m) (l m) k
          - ζ * ((1 - rexp (-lam) : ℝ) : ℂ) * ∫ u, ex (lam - l m k) u ∂iv (-R) R)
          + ζ * ((1 - rexp (-lam) : ℝ) : ℂ) * ∫ u, ex (lam - l m k) u ∂iv (-R) R‖ := by
          congr 1; ring
      _ ≤ (2 * g ^ 2 / (R * δ) + 2 * (η * κ / 4)) + ‖ζ‖ * 1 * (2 * g / δ / R) := by
          refine (norm_add_le _ _).trans (add_le_add h3 ?_)
          rw [norm_mul, norm_mul]; gcongr
      _ = A / R + η * κ / 2 := by rw [hA]; field_simp; ring
      _ = _ := by rw [hAR]; ring
  have h9 : κ ≤ 1 - rexp (-l m k) := by simp only [κ]; gcongr
  rw [dif, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hκ.trans_le h9)] at h8
  have h10 : ‖b m k‖ * κ ≤ η * κ := le_trans (by gcongr) h8
  exact le_of_mul_le_mul_right h10 hκ

/-- Statement (ii) of Section 3: if `λ > 0`, then the coefficient of the largest term converges to
the coefficient of the limit function. -/
lemma top_tendsto {lam : ℝ} {ζ : ℂ} (hlam0 : 0 < lam)
    (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m))
    (hlam : Tendsto (fun m => l m (ν m)) UF (𝓝 lam))
    (hconv : ∀ K : Set ℂ, K ⊆ {w | -1 < w.im} → IsCompact K →
        TendstoUniformlyOn (fun m => Phi (b m) (l m)) (Lim ζ lam) UF K) :
    Tendsto (fun m => b m (ν m)) UF (𝓝 ζ) := by
  have hg := one_lt_gc (H 0).freq.one_lt
  set s : ℂ := ((1 - rexp (-lam) : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Complex.ofReal_ne_zero]
    linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos hlam0)]
  have hd : Tendsto (fun m => dif (b m) (l m) (ν m)) UF (𝓝 (ζ * s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ : ∃ R, R = 2 * gc q ^ 2 / (lam / 2) / (ε / 4) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; positivity
    have := isProb_iv (show -R < R by linarith)
    have hR1 : 2 * gc q ^ 2 / (R * (lam / 2)) = ε / 4 := by rw [hR]; field_simp
    have t1 : Tendsto (fun m => ‖ζ * s‖ * (|lam - l m (ν m)| * R)) UF (𝓝 0) := by
      have := ((tendsto_const_nhds (x := lam)).sub hlam).abs.mul_const R |>.const_mul ‖ζ * s‖
      simpa using this
    filter_upwards [approx H hconv hR0 (half_pos hlam0) (show 0 < ε / 8 by positivity),
      hlam.eventually_const_le (half_lt_self hlam0),
      t1.eventually_lt_const (show 0 < ε / 4 by positivity)] with m h1 h2 h3
    have h4 := h1 (ν m) h2
    rw [hR1] at h4
    have h5 : ‖∫ u, ex (lam - l m (ν m)) u ∂iv (-R) R - 1‖ ≤ |lam - l m (ν m)| * R := by
      have e : ∫ u, ex (lam - l m (ν m)) u ∂iv (-R) R - 1
          = ∫ u, (ex (lam - l m (ν m)) u - 1) ∂iv (-R) R := by
        rw [integral_sub (HadamardGapDeficiency.integrable_ex _) (integrable_const _)]; simp
      rw [e]
      have := norm_integral_le_of_norm_le_const (μ := iv (-R) R) (C := |lam - l m (ν m)| * R)
        (f := fun u => ex (lam - l m (ν m)) u - 1) ?_
      · simpa using this
      · filter_upwards [ae_iv (-R) R] with u hu
        have h6 := Core.norm_ex_sub_le (lam - l m (ν m)) u 0
        rw [show ex (lam - l m (ν m)) 0 = 1 by simp [ex], sub_zero] at h6
        refine h6.trans ?_
        gcongr
        exact abs_le.2 ⟨hu.1.le, hu.2⟩
    rw [dist_eq_norm]
    calc _ = ‖(dif (b m) (l m) (ν m) - ζ * s * ∫ u, ex (lam - l m (ν m)) u ∂iv (-R) R)
          + ζ * s * (∫ u, ex (lam - l m (ν m)) u ∂iv (-R) R - 1)‖ := by congr 1; ring
      _ ≤ (ε / 4 + 2 * (ε / 8)) + ‖ζ * s‖ * (|lam - l m (ν m)| * R) := by
          refine (norm_add_le _ _).trans (add_le_add h4 ?_)
          rw [norm_mul (ζ * s)]; gcongr
      _ < ε := by linarith
  have ht : Tendsto (fun m => ((1 - rexp (-l m (ν m)) : ℝ) : ℂ)) UF (𝓝 s) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp hlam.neg))
  have h1 := hd.div ht hs0
  rw [mul_div_cancel_right₀ _ hs0] at h1
  refine h1.congr fun m => ?_
  have h2 : ((1 - rexp (-l m (ν m)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos ((H m).freq.pos (ν m)))]
  rw [Pi.div_apply, dif, mul_div_cancel_right₀ _ h2]

/-- The weight `|b_k| l_k e^{l_k / 2}` of the coefficient `k`, and 0 for the largest term `ν`. -/
noncomputable def wt (b : ℕ → ℂ) (l : ℕ → ℝ) (ν k : ℕ) : ℝ :=
  if k = ν then 0 else ‖b k‖ * (l k * rexp (l k / 2))

lemma wt_nonneg {b : ℕ → ℂ} {l : ℕ → ℝ} (h : Freq q l) (ν k : ℕ) : 0 ≤ wt b l ν k := by
  unfold wt
  have := (h.pos k).le
  split_ifs <;> positivity

lemma Resc.summable_wt {p Y : ℝ} {b : ℕ → ℂ} {l : ℕ → ℝ} {ν : ℕ} {B : Set ℝ}
    (H : Resc q ℓ p b l ν B Y) : Summable (wt b l ν) := by
  refine Summable.of_nonneg_of_le (wt_nonneg H.freq ν) (fun k => ?_)
    ((H.freq.summable_mul_exp (show (0 : ℝ) < 1 / 2 by norm_num)).mul_left 2)
  have hl := (H.freq.pos k).le
  unfold wt
  split_ifs
  · positivity
  · calc _ ≤ 2 * rexp (-l k) * (l k * rexp (l k / 2)) := by gcongr; exact H.le_exp k
      _ = 2 * (l k * (rexp (-l k) * rexp (l k / 2))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring

/-- The weights tend to 0 in the sum. This replaces the estimates (14) and (15). -/
theorem wt_tendsto {lam : ℝ} {ζ : ℂ} (hlam0 : 0 ≤ lam)
    (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m))
    (hlam : Tendsto (fun m => l m (ν m)) UF (𝓝 lam))
    (hconv : ∀ K : Set ℂ, K ⊆ {w | -1 < w.im} → IsCompact K →
        TendstoUniformlyOn (fun m => Phi (b m) (l m)) (Lim ζ lam) UF K) :
    Tendsto (fun m => ∑' k, wt (b m) (l m) (ν m) k) UF (𝓝 0) := by
  have hg := one_lt_gc (H 0).freq.one_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the two small parameters
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ 8 * gc q * η ≤ ε / 4 :=
    ⟨min 1 (ε / (32 * gc q)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc _ ≤ 8 * gc q * (ε / (32 * gc q)) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp; ring⟩
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ rexp 2 * (gc q * δ) ≤ ε / 4 :=
    ⟨min 1 (ε / (4 * rexp 2 * gc q)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc _ ≤ rexp 2 * (gc q * (ε / (4 * rexp 2 * gc q))) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp⟩
  filter_upwards [coef_small hlam0 H hlam hconv hδ0 (show 0 < η ^ 4 by positivity)] with m hm
  have hF := (H m).freq
  have hle : ∀ k, wt (b m) (l m) (ν m) k ≤ 2 * η * (l m k * rexp (-(l m k * (1 / 4))))
      + rexp 2 * (l m k * rexp (-(l m k * δ⁻¹))) := by
    intro k
    have hl := hF.pos k
    have n1 : 0 ≤ 2 * η * (l m k * rexp (-(l m k * (1 / 4)))) := by positivity
    have n2 : 0 ≤ rexp 2 * (l m k * rexp (-(l m k * δ⁻¹))) := by positivity
    unfold wt
    split_ifs with hk
    · linarith
    rcases le_or_gt δ (l m k) with h | h
    · have h1 := hm k hk h
      have h2 := (H m).le_exp k
      have h3 : ‖b m k‖ ≤ 2 * η * rexp (-(l m k * (3 / 4))) := by
        refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
        calc ‖b m k‖ ^ 4 = ‖b m k‖ * ‖b m k‖ ^ 3 := by ring
          _ ≤ η ^ 4 * (2 * rexp (-l m k)) ^ 3 := by gcongr
          _ = 8 * η ^ 4 * rexp (-l m k) ^ 3 := by ring
          _ ≤ 16 * η ^ 4 * rexp (-l m k) ^ 3 := by gcongr; norm_num
          _ = 16 * η ^ 4 * rexp (-(l m k * (3 / 4))) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          _ = _ := by ring
      calc _ ≤ 2 * η * rexp (-(l m k * (3 / 4))) * (l m k * rexp (l m k / 2)) := by gcongr
        _ = 2 * η * (l m k * (rexp (-(l m k * (3 / 4))) * rexp (l m k / 2))) := by ring
        _ = 2 * η * (l m k * rexp (-(l m k * (1 / 4)))) := by
            rw [← Real.exp_add]; congr 4; ring
        _ ≤ _ := by linarith
    · have h1 := (H m).le_one k
      have h2 : l m k * δ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hδ0]; exact h.le
      calc _ ≤ 1 * (l m k * rexp (l m k / 2)) := by gcongr
        _ ≤ 1 * (l m k * (rexp 2 * rexp (-(l m k * δ⁻¹)))) := by
            rw [← Real.exp_add]; gcongr; linarith
        _ = rexp 2 * (l m k * rexp (-(l m k * δ⁻¹))) := by ring
        _ ≤ _ := by linarith
  have s1 := hF.summable_mul_exp (show (0 : ℝ) < 1 / 4 by norm_num)
  have s2 := hF.summable_mul_exp (inv_pos.2 hδ0)
  have h1 := (H m).summable_wt.tsum_le_tsum hle ((s1.mul_left (2 * η)).add (s2.mul_left (rexp 2)))
  rw [(s1.mul_left (2 * η)).tsum_add (s2.mul_left (rexp 2)), tsum_mul_left, tsum_mul_left] at h1
  have h2 := hF.tsum_mul_exp_le (show (0 : ℝ) < 1 / 4 by norm_num)
  have h3 := hF.tsum_mul_exp_le (inv_pos.2 hδ0)
  rw [div_inv_eq_mul] at h3
  have h4 : 2 * η * ∑' k, l m k * rexp (-(l m k * (1 / 4))) ≤ 8 * gc q * η := by
    calc _ ≤ 2 * η * (gc q / (1 / 4)) := by gcongr
      _ = _ := by ring
  have h5 : rexp 2 * ∑' k, l m k * rexp (-(l m k * δ⁻¹)) ≤ rexp 2 * (gc q * δ) := by gcongr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (wt_nonneg hF _))]
  linarith

end
end HadamardGapLowerGrowth
