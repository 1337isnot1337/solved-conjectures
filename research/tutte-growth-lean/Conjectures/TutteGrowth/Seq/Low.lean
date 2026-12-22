import Conjectures.TutteGrowth.Seq.Flat
import Conjectures.TutteGrowth.Seq.Graphic

/-!
# The growth rate for `0 ≤ y ≤ 1`

For `x > 0` the rate at every `y` in `[0, 1]` is the limit of the rates at `y > 1`.  The step below one
uses Cauchy–Schwarz in `y`, the step to zero the comparison of `T(x, y)` with `T(x, 0)`.
-/

namespace TutteGrowth

open Filter Topology RandomClusterRegular

universe u

variable {x y Y : ℝ} {d k m n : ℕ}

/-- Two-sided approximation of a sequence by convergent sequences. -/
theorem tendsto_of_approx {g : ℕ → ℝ} {L : ℝ}
    (hl : ∀ ε > 0, ∃ (h : ℕ → ℝ) (M : ℝ), Tendsto h atTop (𝓝 M) ∧ L - ε ≤ M ∧ ∀ᶠ n in atTop, h n ≤ g n)
    (hu : ∀ ε > 0, ∃ (h : ℕ → ℝ) (M : ℝ), Tendsto h atTop (𝓝 M) ∧ M ≤ L + ε ∧ ∀ᶠ n in atTop, g n ≤ h n) :
    Tendsto g atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨h, M, h₁, h₂, h₃⟩ := hl ((L - a) / 2) (by linarith)
    filter_upwards [h₃, h₁.eventually (lt_mem_nhds (show a < M by linarith))] with n h₄ h₅
    exact h₅.trans_le h₄
  · obtain ⟨h, M, h₁, h₂, h₃⟩ := hu ((a - L) / 2) (by linarith)
    filter_upwards [h₃, h₁.eventually (gt_mem_nhds (show M < a by linarith))] with n h₄ h₅
    exact h₄.trans_lt h₅

theorem TP.sq_le' {f : ℝ → ℝ → ℝ} {p q t : ℝ} (h : TP m n f) (hx : 0 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (he : t ^ 2 = p * q) : f x t ^ 2 ≤ f x p * f x q := by
  have h₁ := h.sq_le hx (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)
  rwa [Real.sq_sqrt hp, Real.sq_sqrt hq, ← Real.sqrt_mul hp, ← he, Real.sqrt_sq ht] at h₁

/-- Logarithmic convexity along a geometric progression. -/
theorem TP.log_ge {f : ℝ → ℝ → ℝ} (h : TP m n f) (hx : 0 < x) (hY : 0 < Y) (j : ℕ) :
    Real.log (f x 1) - j * (Real.log (f x Y) - Real.log (f x 1)) ≤ Real.log (f x (Y⁻¹ ^ j)) := by
  let b : ℕ → ℝ := fun i => Real.log (f x (Y * Y⁻¹ ^ i))
  have hp : ∀ i, 0 < Y * Y⁻¹ ^ i := fun i => by positivity
  have h₁ : ∀ i, 2 * b (i + 1) ≤ b i + b (i + 2) := fun i => by
    have h₂ := h.sq_le' hx.le (hp i).le (hp (i + 2)).le (hp (i + 1)).le (by ring)
    have h₃ := Real.log_le_log (pow_pos (h.pos hx (hp (i + 1)).le) 2) h₂
    rw [Real.log_mul (h.pos hx (hp i).le).ne' (h.pos hx (hp (i + 2)).le).ne', Real.log_pow] at h₃
    exact_mod_cast h₃
  have h₂ : ∀ i, b 1 - b 0 ≤ b (i + 1) - b i := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih => linarith [h₁ i]
  have h₃ : ∀ i : ℕ, b 1 + i * (b 1 - b 0) ≤ b (i + 1) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => push_cast; linarith [h₂ (i + 1)]
  have e₀ : b 0 = Real.log (f x Y) := by simp [b]
  have e₁ : ∀ i, b (i + 1) = Real.log (f x (Y⁻¹ ^ i)) := fun i => by
    simp only [b]
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hY.ne', one_mul]
  have h₄ := h₃ j
  rw [e₀, e₁ j, show b 1 = Real.log (f x (Y⁻¹ ^ 0)) from e₁ 0, pow_zero] at h₄
  linarith

namespace RegularSeq

variable (S : RegularSeq.{u} d)

/-- The number of vertices. -/
noncomputable def N (n : ℕ) : ℝ := Fintype.card (S.V n)

/-- The normalized logarithm of the Tutte polynomial. -/
noncomputable def lg (x y : ℝ) (n : ℕ) : ℝ := Real.log (tuttePoly (S.G n) x y) / S.N n

theorem eventually_N : ∀ᶠ n in atTop, 0 < S.N n := S.toGSeq.eventually_N_pos

theorem N_nonneg (n : ℕ) : 0 ≤ S.N n := Nat.cast_nonneg _

open scoped Classical in
theorem card_edges (n : ℕ) : ((S.G n).edgeFinset.card : ℝ) = d / 2 * S.N n := S.toGSeq.card_E n

open scoped Classical in
theorem exists_tp (n : ℕ) : ∃ m ρ : ℕ, (m : ℝ) = d / 2 * S.N n ∧ (ρ : ℝ) ≤ S.N n ∧
    TP m ρ (tuttePoly (S.G n)) :=
  ⟨_, _, S.card_edges n, Nat.cast_le.2 (Nat.sub_le _ _), tp_tuttePoly (S.G n)⟩

theorem T_pos (n : ℕ) (hx : 0 < x) (hy : 0 ≤ y) : 0 < tuttePoly (S.G n) x y := by
  obtain ⟨m, ρ, -, -, h⟩ := S.exists_tp n
  exact h.pos hx hy

theorem lg_mono {y' : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : y ≤ y') (n : ℕ) : S.lg x y n ≤ S.lg x y' n := by
  obtain ⟨m, ρ, -, -, hT⟩ := S.exists_tp n
  exact div_le_div_of_nonneg_right (Real.log_le_log (hT.pos hx hy) (hT.mono hx.le le_rfl hy h))
    (S.N_nonneg n)

/-- The rate at `y = 1 + w` in logarithmic form. -/
theorem tendsto_lg_high {w r : ℝ} (hw : 0 < w) (hx : 0 < x) (hq : (x - 1) * w ≤ 2) (hd : 3 ≤ d)
    (h : IsRoot w ((x - 1) * w - 1) (d - 1) r) :
    Tendsto (S.lg x (1 + w)) atTop (𝓝 (Real.log (rate d w ((x - 1) * w - 1) r))) := by
  have hc : -1 - w < (x - 1) * w - 1 := by nlinarith [mul_pos hx hw]
  have hp := h.rate_pos hw hc (h.fJ_pos hw hc (by linarith) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hp
  refine ((S.tendsto_tutte hw hx hq hd h).log hp.ne').congr fun n => ?_
  rw [Real.log_rpow (S.T_pos n hx (by linarith)), lg, N]
  ring

/-- The approximations at `y = 1 + w`. -/
theorem exists_high (hx : 0 < x) (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → ∃ M, Tendsto (S.lg x (1 + w)) atTop (𝓝 M) ∧
      |M - lowLog (d - 1) x| ≤ ε * w := by
  have hR : ∀ w : ℝ, ∃ r, 0 < w → IsRoot w ((x - 1) * w - 1) (d - 1) r := fun w => by
    by_cases hw : 0 < w
    · obtain ⟨r, hr⟩ := exists_isRoot hw (by nlinarith [mul_pos hx hw] : -1 - w < (x - 1) * w - 1)
        (by omega : 1 ≤ d - 1)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose R hR using hR
  have h₁ := (Metric.tendsto_nhds.1 (flat hx (by omega : 2 ≤ d - 1) hR)) ε hε
  have h₂ : ∀ᶠ w : ℝ in 𝓝[>] 0, (x - 1) * w ≤ 2 := by
    have : Tendsto (fun w : ℝ => (x - 1) * w) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_const_mul (x - 1)).tendsto (0 : ℝ)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (this.eventually (gt_mem_nhds two_pos)).mono fun _ h => h.le
  obtain ⟨w₀, hw₀, h₃⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h₁.and h₂)
  refine ⟨w₀, hw₀, fun w hw hw' => ⟨_, S.tendsto_lg_high hw hx (h₃ ⟨hw, hw'⟩).2 hd (hR w hw), ?_⟩⟩
  have h₄ := (h₃ ⟨hw, hw'⟩).1
  rw [Real.dist_0_eq_abs, abs_div, abs_of_pos hw, div_lt_iff₀ hw, Nat.sub_add_cancel (by omega)] at h₄
  exact h₄.le

theorem tendsto_lg_one (hx : 0 < x) (hd : 3 ≤ d) :
    Tendsto (S.lg x 1) atTop (𝓝 (lowLog (d - 1) x)) := by
  obtain ⟨w₀, hw₀, H⟩ := S.exists_high hx hd one_pos
  refine tendsto_of_approx (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨w, hw, hw'⟩ : ∃ w, 0 < w ∧ w < w₀ ∧ w * (1 + d / 2) ≤ ε := by
      refine ⟨min (w₀ / 2) (ε / (1 + d / 2)), by positivity,
        (min_le_left _ _).trans_lt (by linarith), ?_⟩
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    obtain ⟨M, hM, hb⟩ := H w hw hw'.1
    refine ⟨_, _, hM.sub_const (d / 2 * Real.log (1 + w)), ?_, ?_⟩
    · have h₁ : Real.log (1 + w) ≤ w := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + w by linarith)
        linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ d / 2 by positivity)
      have h₃ := (abs_le.1 hb).1
      nlinarith [hw'.2]
    · filter_upwards [S.eventually_N] with n hn
      obtain ⟨m, ρ, hm, -, hT⟩ := S.exists_tp n
      have h₁ := hT.scale hx.le zero_le_one (show 1 ≤ 1 + w by linarith)
      rw [mul_one] at h₁
      have h₂ := Real.log_le_log (hT.pos hx (by linarith)) h₁
      rw [Real.log_mul (by positivity) (hT.pos hx zero_le_one).ne', Real.log_pow, hm] at h₂
      rw [lg, lg, sub_le_iff_le_add, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith
  · obtain ⟨w, hw, hw', hw''⟩ : ∃ w, 0 < w ∧ w < w₀ ∧ w ≤ ε :=
      ⟨min (w₀ / 2) ε, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    obtain ⟨M, hM, hb⟩ := H w hw hw'
    exact ⟨_, M, hM, by linarith [(abs_le.1 hb).2],
      .of_forall fun n => S.lg_mono hx zero_le_one (by linarith) n⟩

theorem tendsto_lg_mid (hx : 0 < x) (hd : 3 ≤ d) (hy : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (S.lg x y) atTop (𝓝 (lowLog (d - 1) x)) := by
  refine tendsto_of_approx (fun ε hε => ?_) fun ε hε =>
    ⟨_, _, S.tendsto_lg_one hx hd, by linarith, .of_forall fun n => S.lg_mono hx hy.le hy1 n⟩
  have hy' : 0 < 1 / y + 1 := by positivity
  obtain ⟨w₀, hw₀, H⟩ := S.exists_high hx hd (show 0 < ε / (1 / y + 1) by positivity)
  obtain ⟨w, hw, hw', hw1⟩ : ∃ w, 0 < w ∧ w < w₀ ∧ w ≤ 1 :=
    ⟨min (w₀ / 2) 1, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨M, hM, hb⟩ := H w hw hw'
  set j := ⌈1 / y / w⌉₊ with hj
  have hj₁ : 1 / y ≤ j * w := by rw [← div_le_iff₀ hw]; exact Nat.le_ceil _
  have hj₂ : j * w ≤ 1 / y + 1 := by
    have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ 1 / y / w by positivity)).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ hw.le
    rw [add_mul, div_mul_cancel₀ _ hw.ne'] at h₂
    linarith
  have hpow : (1 + w)⁻¹ ^ j ≤ y := by
    rw [inv_pow]
    refine inv_le_of_inv_le₀ hy ?_
    have := one_add_mul_le_pow (show -2 ≤ w by linarith) j
    rw [← one_div]
    linarith
  have h₁ := S.tendsto_lg_one hx hd
  refine ⟨_, _, h₁.sub ((hM.sub h₁).const_mul (j : ℝ)), ?_, ?_⟩
  · have h₂ : (j : ℝ) * (M - lowLog (d - 1) x) ≤ j * (ε / (1 / y + 1) * w) :=
      mul_le_mul_of_nonneg_left (abs_le.1 hb).2 (Nat.cast_nonneg _)
    have h₃ : (j : ℝ) * (ε / (1 / y + 1) * w) ≤ ε := by
      calc _ = ε / (1 / y + 1) * (j * w) := by ring
        _ ≤ ε / (1 / y + 1) * (1 / y + 1) := mul_le_mul_of_nonneg_left hj₂ (by positivity)
        _ = ε := div_mul_cancel₀ _ hy'.ne'
    linarith
  · filter_upwards [S.eventually_N] with n hn
    obtain ⟨m, ρ, -, -, hT⟩ := S.exists_tp n
    have h₂ := hT.log_ge hx (show 0 < 1 + w by linarith) j
    have h₃ : S.lg x 1 n - j * (S.lg x (1 + w) n - S.lg x 1 n) ≤ S.lg x ((1 + w)⁻¹ ^ j) n := by
      rw [lg, lg, lg, le_div_iff₀ hn]
      calc _ = Real.log (tuttePoly (S.G n) x 1) - j * (Real.log (tuttePoly (S.G n) x (1 + w)) -
            Real.log (tuttePoly (S.G n) x 1)) := by field_simp
        _ ≤ _ := h₂
    exact h₃.trans (S.lg_mono hx (by positivity) hpow n)

/-- **The rate for `x > 0` and `0 ≤ y ≤ 1`.** -/
theorem tendsto_lg_low (hx : 0 < x) (hd : 3 ≤ d) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Tendsto (S.lg x y) atTop (𝓝 (lowLog (d - 1) x)) := by
  rcases hy.eq_or_lt with rfl | hy
  swap
  · exact S.tendsto_lg_mid hx hd hy hy1
  refine tendsto_of_approx (fun ε hε => ?_) fun ε hε =>
    ⟨_, _, S.tendsto_lg_one hx hd, by linarith, .of_forall fun n => S.lg_mono hx le_rfl hy1 n⟩
  have hK : Tendsto (fun y : ℝ => Real.log ((x + y) / (x * (1 - y)))) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : ContinuousAt (fun y : ℝ => Real.log ((x + y) / (x * (1 - y)))) 0 := by
      refine ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) ?_
      · simpa using hx.ne'
      · simp [hx.ne']
    have h₂ : Real.log ((x + 0) / (x * (1 - 0))) = 0 := by simp [hx.ne']
    have := h₁.tendsto
    rw [h₂] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨y, h₁, h₂⟩ := ((hK.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT one_pos)).exists
  have h1y : 0 < 1 - y := by linarith [h₂.2]
  have hK1 : 1 ≤ (x + y) / (x * (1 - y)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h₂.1, mul_pos hx h₂.1]
  refine ⟨_, _, (S.tendsto_lg_mid hx hd h₂.1 h₂.2.le).sub_const
    (Real.log ((x + y) / (x * (1 - y)))), by linarith, ?_⟩
  filter_upwards [S.eventually_N] with n hn
  obtain ⟨m, ρ, -, hρ, hT⟩ := S.exists_tp n
  have h₃ := Real.log_le_log (hT.pos hx h₂.1.le) (hT.le_zero hx h₂.1.le h₂.2)
  rw [Real.log_mul (by positivity) (hT.pos hx le_rfl).ne', Real.log_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hρ (Real.log_nonneg hK1)
  rw [lg, lg, sub_le_iff_le_add, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith

end RegularSeq

end TutteGrowth
