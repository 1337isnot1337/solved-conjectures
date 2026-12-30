import Conjectures.HausdorffMeasuresPlaneLine.Concentration
import Conjectures.HausdorffMeasuresPlaneLine.Packing

/-!
# Small discs correspond to intervals

For all sufficiently small `d` most discs of diameter `d` are mapped by `G`, up to a small area, to an
interval of length about `d ^ 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The disc of diameter `d` with centre `x` is mapped by `G`, up to the area `ε d ^ 2`, to an
interval of length at most `(1 + ε) d ^ 2`. -/
def GoodDisc (G : ℂ → ℝ) (ε d : ℝ) (x : ℂ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a ≤ (1 + ε) * d ^ 2 ∧
    ar (Metric.closedBall x (d / 2) \ G ⁻¹' Icc a b) ≤ ε * d ^ 2

/-- The numerical estimate for discs that are not good. -/
theorem disc_estimate {ε d t A : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hd : 0 < d) (ht : 0 < t)
    (h1 : A ≤ Real.pi / 4 * (1 + ε / 20) * t ^ 2) (h2 : A ≤ Real.pi / 4 * d ^ 2)
    (h3 : t ^ 2 ≤ (1 + ε) * d ^ 2 → A ≤ (Real.pi / 4 - ε) * d ^ 2) :
    A ≤ (1 - ε / 20) * t * (Real.pi / 4 * d) := by
  have hpi : 0 < Real.pi / 4 := by positivity
  have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
  rcases le_or_gt t ((1 - ε / 10) * d) with h | h
  · have e1 : (1 + ε / 20) * t ≤ (1 - ε / 20) * d := by
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 + ε / 20)
      nlinarith [mul_pos hε hd, mul_pos (mul_pos hε hε) hd]
    calc A ≤ Real.pi / 4 * (1 + ε / 20) * t ^ 2 := h1
      _ = Real.pi / 4 * t * ((1 + ε / 20) * t) := by ring
      _ ≤ Real.pi / 4 * t * ((1 - ε / 20) * d) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  rcases le_or_gt ((1 + ε / 10) * d) t with h' | h'
  · have e1 : d ≤ (1 - ε / 20) * t := by
      have := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 1 - ε / 20)
      nlinarith [mul_pos hε hd, mul_pos (mul_pos hε hε) hd]
    calc A ≤ Real.pi / 4 * d ^ 2 := h2
      _ = Real.pi / 4 * d * d := by ring
      _ ≤ Real.pi / 4 * d * ((1 - ε / 20) * t) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  · have e0 : t ^ 2 ≤ (1 + ε) * d ^ 2 := by
      calc t ^ 2 ≤ ((1 + ε / 10) * d) ^ 2 := pow_le_pow_left₀ ht.le h'.le 2
        _ = (1 + ε / 10) ^ 2 * d ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg d)
    have e1 : (1 - ε) * d ≤ (1 - ε / 20) * t := by
      have := mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ 1 - ε / 20)
      nlinarith [mul_pos hε hd, mul_pos (mul_pos hε hε) hd]
    calc A ≤ (Real.pi / 4 - ε) * d ^ 2 := h3 e0
      _ ≤ Real.pi / 4 * (1 - ε) * d ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg d)
      _ = Real.pi / 4 * d * ((1 - ε) * d) := by ring
      _ ≤ Real.pi / 4 * d * ((1 - ε / 20) * t) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring

/-- A planar set of diameter at most `D` contains real numbers from one interval of length `D`. -/
theorem exists_interval {V : Set ℂ} {D : ℝ}
    (hV : ∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ D) : ∃ a : ℝ, ∀ t : ℝ, (t : ℂ) ∈ V → t ∈ Icc a (a + D) := by
  rcases (Complex.ofReal ⁻¹' V).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · exact ⟨0, fun t ht => absurd (show t ∈ Complex.ofReal ⁻¹' V from ht) (h ▸ notMem_empty t)⟩
  · have h1 : ∀ t ∈ Complex.ofReal ⁻¹' V, ∀ t' ∈ Complex.ofReal ⁻¹' V, t' - D ≤ t := by
      intro t ht t' ht'
      have := hV _ ht' _ ht
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq] at this
      linarith [(abs_le.1 this).2]
    refine ⟨sInf (Complex.ofReal ⁻¹' V), fun t ht => ⟨csInf_le ⟨s - D, fun t ht => h1 t ht s hs⟩ ht,
      ?_⟩⟩
    have := le_csInf ⟨s, hs⟩ fun t' ht' => h1 t' ht' t ht
    linarith

/-- The function `G` on `X₁` as a test. -/
noncomputable def fnTest {G : ℂ → ℝ} (hG : Measurable G) {X₁ : Set ℂ} (hX₁ : MeasurableSet X₁)
    (hX : X₁ ⊆ unitSq) {L : ℝ} (hL : ∀ x ∈ X₁, |G x| ≤ L) {C : ℝ} (hC : 0 < C)
    (h : ∀ a b : ℝ, a ≤ b → ar (G ⁻¹' Icc a b ∩ X₁) ≤ C * (b - a)) : Test where
  f x := G x
  Y := X₁
  α := 1 / 2
  C := 10 * C
  R := L
  meas_f := Complex.measurable_ofReal.comp hG
  meas_Y := hX₁
  sub := hX
  α_pos := by norm_num
  C_pos := by positivity
  bound x hx := by rw [Complex.norm_real]; exact hL x hx
  growth y r hr := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hr.le]
    have h1 := h (y.re - 5 * r) (y.re + 5 * r) (by linarith)
    have h2 : ((fun x => (G x : ℂ)) ⁻¹' Metric.closedBall y (5 * r) ∩ X₁) ⊆
        G ⁻¹' Icc (y.re - 5 * r) (y.re + 5 * r) ∩ X₁ := by
      refine inter_subset_inter_left _ fun x hx => ?_
      have h3 : ‖(G x : ℂ) - y‖ ≤ 5 * r := by rw [← dist_eq_norm]; exact hx
      have h4 := abs_le.1 ((Complex.abs_re_le_norm _).trans h3)
      simp only [Complex.sub_re, Complex.ofReal_re] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    refine (ar_mono h2 (ne_top_of_le_ne_top volume_unitSq_ne_top
      (measure_mono (inter_subset_right.trans hX)))).trans (h1.trans (le_of_eq (by ring)))

/-- Families of disjoint discs with centres in a given set. -/
theorem exists_disc_fam (i n n₁ : ℕ) (hn : n₁ ≤ n) {Cen : ℝ → Set ℂ}
    (hCen : ∀ d, ∀ x ∈ Cen d, Metric.closedBall x (d / 2) ⊆ unitSq) {η : ℝ} (hη : 0 < η)
    (h : ∃ᶠ d in 𝓝[>] (0 : ℝ), ENNReal.ofReal η ≤ volume (Cen d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Fam, F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n) ∧ F.m ≤ δ ∧
      η / 8 ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∃ x ∈ Cen F.m, F.set p = Metric.closedBall x (F.m / 2) ∧
        ∃ c ∈ cells n₁, F.set p ⊆ cell n₁ c := by
  classical
  have hpi := Real.pi_pos
  have hp4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h4n : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hp2 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  have hi1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), Real.pi / 4 * d ^ 2 < (1 / 2) ^ i / 2 * (1 / 4) ^ n := by
    have h3 : Tendsto (fun d : ℝ => Real.pi / 4 * d ^ 2) (𝓝 0) (𝓝 (Real.pi / 4 * 0 ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_pow two_ne_zero, mul_zero] at h3
    exact (h3.eventually (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hd1, hd2, hd3, hd0, hdδ⟩ := (h.and_eventually (h2.and ((eventually_margin n
    (ENNReal.ofReal_pos.2 (half_pos hη))).and (Ioc_mem_nhdsGT hδ)))).exists
  let Ce : Set ℂ := {x ∈ Cen d | ∃ c ∈ cells n, Metric.closedBall x (d / 2) ⊆ cell n c}
  have hCe : ENNReal.ofReal (η / 2) ≤ volume Ce := by
    have h3 : Cen d ⊆ Ce ∪ {x ∈ unitSq | ¬ ∃ c ∈ cells n, Metric.closedBall x d ⊆ cell n c} := by
      intro x hx
      by_cases hc : ∃ c ∈ cells n, Metric.closedBall x (d / 2) ⊆ cell n c
      · exact Or.inl ⟨hx, hc⟩
      · refine Or.inr ⟨hCen d x hx (Metric.mem_closedBall_self (by positivity)), ?_⟩
        rintro ⟨c, hc1, hc2⟩
        exact hc ⟨c, hc1, (Metric.closedBall_subset_closedBall (by linarith)).trans hc2⟩
    have h5 := (hd1.trans (measure_mono h3)).trans (measure_union_le _ _)
    have h6 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h6] at h5
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (h5.trans (add_le_add le_rfl hd3.le))
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_packing hd0 (C := Ce) fun x hx => hCen d x hx.1
  set a : ℝ := Real.pi / 4 * d ^ 2
  have ha : 0 < a := by positivity
  obtain ⟨F, hF, hFm, hFB, hFt⟩ := exists_fam J (fun x => Metric.closedBall x (d / 2)) n
    (r := (1 / 2) ^ i * (1 / 4) ^ n) ha (by positivity) (mul_le_of_le_one_left hp4.le hi1)
    (by nlinarith) (fun x _ => Metric.isClosed_closedBall.measurableSet) hJ2
    (fun x hx => (hJ1 x hx).2) fun x _ => ar_disc x hd0.le
  have hm : F.m = d := by
    have h5 : F.m ^ 2 = d ^ 2 := mul_left_cancel₀ (by positivity) hFm
    exact (pow_left_inj₀ hF.m_pos.le hd0.le two_ne_zero).1 h5
  refine ⟨F, hF, hm.le.trans hdδ, ?_, fun p hp => ?_⟩
  · have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hCe.trans hJ3)
    have h9 : (4 : ℝ) ^ n * ((1 / 2) ^ i * (1 / 4) ^ n + 2 * a) ≤ 2 * (1 / 2) ^ i := by
      have := mul_le_mul_of_nonneg_left hd2.le h4.le
      nlinarith
    linarith
  · obtain ⟨x, hx, hxp⟩ := hFB p hp
    obtain ⟨hx1, c, hc, hxc⟩ := hJ1 x hx
    rw [hm]
    refine ⟨x, hx1, hxp, ?_⟩
    rw [hxp]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨(c.1 / 2 ^ e, c.2 / 2 ^ e), ?_, hxc.trans (cell_subset_cell c)⟩
    rw [mem_cells, pow_add] at hc
    rw [mem_cells]
    exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc.1),
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc.2)⟩

end HausdorffMeasuresPlaneLine
