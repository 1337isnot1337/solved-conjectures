import Conjectures.UlamZahorskiD1C2.Whitney
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The convex case

A differentiable convex function on an open interval has a second derivative almost everywhere. We
find a compact set of positive measure on which the second-order Taylor expansion is uniform. On
this set the function and its first two derivatives satisfy Whitney's condition
(`exists_whitney_of_convexOn`).
-/

open Set Filter Topology MeasureTheory

namespace UlamZahorskiD1C2

/-- A simultaneous form of the argument in Egorov's theorem. Let `S` have finite positive measure.
If for every `n` almost every point of `S` lies in one of the increasing measurable sets `A n j`,
then some compact subset of `S` of positive measure lies, for every `n`, in a single `A n j`. -/
lemma exists_isCompact_forall_subset {S : Set ℝ} (hS : MeasurableSet S) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) {A : ℕ → ℕ → Set ℝ} (hA : ∀ n j, MeasurableSet (A n j))
    (hmono : ∀ n, Monotone (A n)) (hae : ∀ n, ∀ᵐ x, x ∈ S → ∃ j, x ∈ A n j) :
    ∃ K ⊆ S, IsCompact K ∧ volume K ≠ 0 ∧ ∀ n, ∃ j, K ⊆ A n j := by
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hS0 ℕ
  have hj : ∀ n, ∃ j, volume (S \ A n j) < ε n := by
    intro n
    have ht : Tendsto (volume ∘ fun j => S \ A n j) atTop (𝓝 (volume (⋂ j, S \ A n j))) :=
      tendsto_measure_iInter_atTop (fun j => (hS.diff (hA n j)).nullMeasurableSet)
        (fun i j hij => sdiff_subset_sdiff_right (hmono n hij))
        ⟨0, ne_top_of_le_ne_top hSt (measure_mono sdiff_subset)⟩
    have h0 : volume (⋂ j, S \ A n j) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (hae n))
      rw [mem_iInter] at hx
      simp only [mem_ofPred_eq, Classical.not_imp, not_exists]
      exact ⟨(hx 0).1, fun j => (hx j).2⟩
    rw [h0] at ht
    exact (ht.eventually (gt_mem_nhds (hε n))).exists
  choose j hj using hj
  have hT : MeasurableSet (S ∩ ⋂ n, A n (j n)) := hS.inter (MeasurableSet.iInter fun n => hA n _)
  have hT0 : volume (S ∩ ⋂ n, A n (j n)) ≠ 0 := by
    intro h0
    have hcov : S ⊆ (S ∩ ⋂ n, A n (j n)) ∪ ⋃ n, S \ A n (j n) := by
      intro x hx
      by_cases h : ∀ n, x ∈ A n (j n)
      · exact Or.inl ⟨hx, mem_iInter.2 h⟩
      · push Not at h
        obtain ⟨n, hn⟩ := h
        exact Or.inr (mem_iUnion.2 ⟨n, hx, hn⟩)
    have : volume S < volume S := calc
      volume S ≤ volume (S ∩ ⋂ n, A n (j n)) + volume (⋃ n, S \ A n (j n)) :=
        (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ∑' n, volume (S \ A n (j n)) := by rw [h0, zero_add]; exact measure_iUnion_le _
      _ ≤ ∑' n, ε n := ENNReal.tsum_le_tsum fun n => (hj n).le
      _ < volume S := hsum
    exact lt_irrefl _ this
  obtain ⟨K, hKT, hK, hK0⟩ := hT.exists_lt_isCompact (pos_iff_ne_zero.2 hT0)
  exact ⟨K, hKT.trans inter_subset_left, hK, hK0.ne',
    fun n => ⟨j n, fun x hx => mem_iInter.1 (hKT hx).2 n⟩⟩

/-- A second-order Taylor expansion that is uniform for `x ∈ K` gives Whitney's condition on `K`.
The condition for `g₁` follows by comparing the expansions at two points of `K`. -/
lemma whitneyCondition_of_taylor {K : Set ℝ} {g g₁ g₂ : ℝ → ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ r : ℝ, |r| < δ →
      |g (x + r) - g x - g₁ x * r - g₂ x / 2 * r ^ 2| ≤ ε * r ^ 2) :
    WhitneyCondition K g g₁ g₂ := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h (ε / 3) (by positivity)
  refine ⟨δ / 2, by positivity, fun x hx y hy hxy => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, y = x + r := ⟨y - x, by ring⟩
  rw [add_sub_cancel_left] at hxy ⊢
  have h1 := H x hx r (by linarith [abs_nonneg r])
  refine ⟨h1.trans (by nlinarith [sq_nonneg r]), ?_⟩
  have h2 := H x hx (2 * r) (by rw [abs_mul, abs_two]; linarith)
  have h3 := H (x + r) hy r (by linarith [abs_nonneg r])
  have h4 := H (x + r) hy (-r) (by rw [abs_neg]; linarith [abs_nonneg r])
  rw [show x + r + r = x + 2 * r by ring] at h3
  rw [show x + r + -r = x by ring] at h4
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hpos : 0 < |r| := abs_pos.2 hr
  have h5 : |(g₁ (x + r) - g₁ x - g₂ x * r) * (2 * r)| ≤ (2 * ε * |r|) * |r| := by
    rw [mul_assoc (2 * ε), ← sq, sq_abs]
    rw [abs_le] at *
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  rw [abs_mul, abs_mul, abs_two] at h5
  have h6 : (2 * |g₁ (x + r) - g₁ x - g₂ x * r|) * |r| ≤ (2 * ε * |r|) * |r| := by linarith
  linarith [le_of_mul_le_mul_right h6 hpos]

/-- The second-order Taylor formula at a point where the derivative is differentiable. -/
lemma taylor_two {g : ℝ → ℝ} {x c : ℝ} (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hc : HasDerivAt (deriv g) c x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, |r| < δ → |g (x + r) - g x - deriv g x * r - c / 2 * r ^ 2| ≤ ε * r ^ 2 := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hc).bound hε
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (hg.and h1)
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hball : ∀ t ∈ Metric.closedBall x |r|, dist t x < δ := fun t ht =>
    (Metric.mem_closedBall.1 ht).trans_lt hr
  have hd : ∀ t ∈ Metric.closedBall x |r|,
      HasDerivWithinAt (fun t => g t - (deriv g x * (t - x) + c / 2 * (t - x) ^ 2))
        (deriv g t - (deriv g x * 1 + c / 2 * (2 * (t - x)))) (Metric.closedBall x |r|) t := by
    intro t ht
    have e1 : HasDerivAt (fun t : ℝ => t - x) 1 t := (hasDerivAt_id t).sub_const x
    have e2 := (e1.const_mul (deriv g x)).add ((e1.fun_pow 2).const_mul (c / 2))
    refine ((H (hball t ht)).1.hasDerivAt.fun_sub (e2.congr_deriv ?_)).hasDerivWithinAt
    norm_num
  have hb : ∀ t ∈ Metric.closedBall x |r|,
      ‖deriv g t - (deriv g x * 1 + c / 2 * (2 * (t - x)))‖ ≤ ε * |r| := by
    intro t ht
    have h2 := (H (hball t ht)).2
    rw [smul_eq_mul, Real.norm_eq_abs (t - x)] at h2
    have h3 : |t - x| ≤ |r| := by simpa [Real.dist_eq] using ht
    calc _ = ‖deriv g t - deriv g x - (t - x) * c‖ := by congr 1; ring
      _ ≤ ε * |t - x| := h2
      _ ≤ ε * |r| := by gcongr
  have := (convex_closedBall x |r|).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Metric.mem_closedBall_self (abs_nonneg r)) (y := x + r) (by simp)
  rw [Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  ring

/-- If a continuous function `G` has a second-order Taylor expansion at almost every point of `S`,
with measurable coefficients, then Whitney's condition holds on a compact subset of `S` of positive
measure. -/
lemma exists_whitney_of_ae_taylor {S : Set ℝ} (hS : MeasurableSet S) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) {G g₁ g₂ : ℝ → ℝ} (hG : Continuous G) (h₁ : Measurable g₁)
    (h₂ : Measurable g₂)
    (hae : ∀ᵐ x, x ∈ S → ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      |G (x + r) - G x - g₁ x * r - g₂ x / 2 * r ^ 2| ≤ ε * r ^ 2) :
    ∃ K ⊆ S, IsCompact K ∧ volume K ≠ 0 ∧ WhitneyCondition K G g₁ g₂ := by
  set A : ℕ → ℕ → Set ℝ := fun n j => {x | ∀ q : ℚ, |(q : ℝ)| < 1 / ((j : ℝ) + 1) →
    |G (x + q) - G x - g₁ x * q - g₂ x / 2 * (q : ℝ) ^ 2| ≤ 1 / ((n : ℝ) + 1) * (q : ℝ) ^ 2}
    with hAdef
  have hAm : ∀ n j, MeasurableSet (A n j) := by
    intro n j
    simp only [hAdef, ofPred_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => measurableSet_le ?_
      measurable_const
    have hGm := hG.measurable
    fun_prop
  have hmono : ∀ n, Monotone (A n) := by
    intro n i j hij x hx q hq
    refine hx q (hq.trans_le ?_)
    gcongr
  obtain ⟨K, hKS, hK, hK0, hKA⟩ := exists_isCompact_forall_subset hS hS0 hSt hAm hmono (by
    intro n
    filter_upwards [hae] with x hx hxS
    obtain ⟨δ, hδ, H⟩ := hx hxS (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    exact ⟨j, fun q hq => H q (hq.trans hj)⟩)
  refine ⟨K, hKS, hK, hK0, whitneyCondition_of_taylor fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, hj⟩ := hKA n
  refine ⟨1 / ((j : ℝ) + 1), by positivity, fun x hx r hr => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.le (sq_nonneg r))
  by_contra hcon
  have o₁ : IsOpen {r : ℝ | |r| < 1 / ((j : ℝ) + 1)} := isOpen_lt (by fun_prop) (by fun_prop)
  have o₂ : IsOpen {r : ℝ | 1 / ((n : ℝ) + 1) * r ^ 2 <
      |G (x + r) - G x - g₁ x * r - g₂ x / 2 * r ^ 2|} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (o₁.inter o₂) ⟨r, hr, not_le.1 hcon⟩
  exact absurd (hj hx q hq.1) (not_le.2 hq.2)

/-- Section 2: if `g` is differentiable and convex on an open interval, then `g`, `g'` and `g''`
satisfy Whitney's condition on a compact subset of the interval of positive measure. -/
theorem exists_whitney_of_convexOn {g : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hd : ∀ x ∈ Ioo p q, DifferentiableAt ℝ g x) (hc : ConvexOn ℝ (Ioo p q) g) :
    ∃ K ⊆ Ioo p q, IsCompact K ∧ 0 < volume K ∧
      WhitneyCondition K g (deriv g) (deriv (deriv g)) := by
  obtain ⟨p₁, hp₁, hp₁q⟩ := exists_between hpq
  obtain ⟨p₂, hp₂, hp₂q⟩ := exists_between hp₁q
  obtain ⟨q₂, hq₂, hq₂q⟩ := exists_between hp₂q
  obtain ⟨q₁, hq₁, hq₁q⟩ := exists_between hq₂q
  have h11 : p₁ ≤ q₁ := (hp₂.trans (hq₂.trans hq₁)).le
  have hsub : Icc p₁ q₁ ⊆ Ioo p q := fun x hx => ⟨hp₁.trans_le hx.1, hx.2.trans_lt hq₁q⟩
  have hSsub : Icc p₂ q₂ ⊆ Ioo p₁ q₁ := fun x hx => ⟨hp₂.trans_le hx.1, hx.2.trans_lt hq₁⟩
  set G : ℝ → ℝ := IccExtend h11 ((Icc p₁ q₁).domRestrict g) with hGdef
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 fun x hx =>
    (hd x (hsub hx)).continuousAt.continuousWithinAt).Icc_extend'
  have hGg : ∀ x ∈ Icc p₁ q₁, G x = g x := fun x hx => by
    rw [hGdef, IccExtend_of_mem _ _ hx]; rfl
  have hmon : MonotoneOn (deriv g) (Ioo p q) := hc.monotoneOn_deriv hd
  obtain ⟨K, hKS, hK, hK0, hW⟩ := exists_whitney_of_ae_taylor (S := Icc p₂ q₂) (G := G)
    (g₁ := deriv g) (g₂ := deriv (deriv g)) measurableSet_Icc
    (by simpa [Real.volume_Icc] using hq₂) (by simp [Real.volume_Icc]) hG (measurable_deriv _)
    (measurable_deriv _) (by
      filter_upwards [hmon.ae_differentiableWithinAt_of_mem] with x hx hxS ε hε
      have hx1 := hSsub hxS
      have hxI := hsub (Ioo_subset_Icc_self hx1)
      have hI : Ioo p q ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxI
      obtain ⟨δ, hδ, H⟩ := taylor_two (eventually_of_mem hI hd)
        ((hx hxI).differentiableAt hI).hasDerivAt hε
      obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds hx1)
      refine ⟨min δ ρ, lt_min hδ hρ, fun r hr => ?_⟩
      rw [hGg _ (Ioo_subset_Icc_self hx1), hGg (x + r) (Ioo_subset_Icc_self (hρ' (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact hr.trans_le (min_le_right _ _))))]
      exact H r (hr.trans_le (min_le_left _ _)))
  refine ⟨K, fun x hx => hsub (Ioo_subset_Icc_self (hSsub (hKS hx))), hK,
    pos_iff_ne_zero.2 hK0, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, H⟩ := hW ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have := H x hx y hy hxy
  rwa [hGg x (Ioo_subset_Icc_self (hSsub (hKS hx))),
    hGg y (Ioo_subset_Icc_self (hSsub (hKS hy)))] at this

end UlamZahorskiD1C2
