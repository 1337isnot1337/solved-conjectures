import Conjectures.ErdosContinuumLemniscateArea.DiskLower
import Conjectures.ErdosContinuumLemniscateArea.DiskUpper
import Conjectures.ErdosContinuumLemniscateArea.UpperBound

/-!
# Area of polynomial lemniscates with zeros in a continuum

Main theorems, all without hypotheses taken from the literature.

* `theorem_one`: there are absolute constants `C₁, C₂ > 0` such that for all `0 < c < 1` every
  polynomial `∏ (w - z i)` of positive degree with zeros in a compact connected set of capacity
  `1 - c` has `|{|P| ≤ 1}| ≥ C₁ c ^ 2`, and some such polynomial with zeros in the segment
  `[-2 (1 - c), 2 (1 - c)]` has `|{|P| ≤ 1}| ≤ C₂ c ^ 2`.
* `theorem_one_connected`: the lower bound for connected sets that need not be compact.
* `area_infima`: the same bounds for the infima `a(c) ≤ s(c)`.
* `theorem_two`: the weak fourth-power bound for the derivative of the inverse of a normalized
  injective holomorphic function on the unit disc.
* `theorem_two_sharp`: the exponent 4 in Theorem 2 is sharp.
* `theorem_two_conformal`: the form of Theorem 2 without a normalization.
* `variance_disk`: the lower bound `π (2 c - c ^ 2)` for zeros in the disc of radius `1 - c`.
* `proposition_three`: in degree `n` the infima for zeros in the disc of radius `1 - c` and for zeros
  on the circle of radius `1 - c` are both of order `1 / log (2 + min n (log (1 / c)))`.
* `disk_all_degrees`: the infimum over all degrees is of order `1 / log (log (1 / c))` for small `c`.

The capacity is the transfinite diameter `DiscriminantsAndCapacity.capacity`. For compact sets it
equals the capacity defined by the logarithmic energy, by `DiscriminantsAndCapacity.logCapacity_eq`.
-/

open MeasureTheory Set Metric Filter Topology Function
open DiscriminantsAndCapacity (capacity)
open scoped ENNReal ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The area of `{w : |∏ (w - z i)| ≤ 1}`. -/
def lemniscateArea {n : ℕ} (z : Fin n → ℂ) : ℝ≥0∞ := volume {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1}

/-- The infimum `a(c)` of the areas over all positive degrees, all compact connected sets of
capacity `1 - c` and all zeros in such a set. -/
def continuumInf (c : ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (z : Fin n → ℂ) (K : Set ℂ) (_ : 0 < n ∧ IsCompact K ∧ IsConnected K ∧
    capacity K = 1 - c ∧ ∀ i, z i ∈ K), lemniscateArea z

/-- The infimum `s(c)` of the areas for zeros in the segment `[-2 (1 - c), 2 (1 - c)]`. -/
def segmentInf (c : ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (z : Fin n → ℂ) (_ : 0 < n ∧ ∀ i, z i ∈ realSegment (1 - c)), lemniscateArea z

/-- The infimum `d_n(c)` of the areas in degree `n` for zeros in the disc of radius `1 - c`. -/
def diskInf (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ⨅ (z : Fin n → ℂ) (_ : ∀ i, ‖z i‖ ≤ 1 - c), lemniscateArea z

/-- The infimum `t_n(c)` of the areas in degree `n` for zeros on the circle of radius `1 - c`. -/
def circleInf (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ⨅ (z : Fin n → ℂ) (_ : ∀ i, ‖z i‖ = 1 - c), lemniscateArea z

/-- **Theorem 1.** -/
theorem theorem_one : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ c : ℝ, 0 < c → c < 1 →
    (∀ K : Set ℂ, IsCompact K → IsConnected K → capacity K = 1 - c →
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
        ENNReal.ofReal (C₁ * c ^ 2) ≤ lemniscateArea z) ∧
    IsCompact (realSegment (1 - c)) ∧ IsConnected (realSegment (1 - c)) ∧
    capacity (realSegment (1 - c)) = 1 - c ∧
    ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, z i ∈ realSegment (1 - c)) ∧
      lemniscateArea z ≤ ENNReal.ofReal (C₂ * c ^ 2) := by
  have hl := lowRoot_pos
  refine ⟨lowRoot ^ 2, 16 * Real.pi, by positivity, by positivity, fun c hc hc1 => ⟨?_, ?_⟩⟩
  · exact fun K hK hKc hcap n hn z hz => area_lower_bound hK hKc hc hc1 hcap.le hn hz
  · have h0 : 0 ≤ 1 - c := by linarith
    exact ⟨isCompact_segment _, isConnected_segment h0, capacity_segment h0,
      area_upper_bound hc hc1⟩

/-- **The estimate (1).** `C₁ c ^ 2 ≤ a(c) ≤ s(c) ≤ 16 π c ^ 2`. -/
theorem area_infima : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℝ, 0 < c → c < 1 →
    ENNReal.ofReal (C₁ * c ^ 2) ≤ continuumInf c ∧ continuumInf c ≤ segmentInf c ∧
      segmentInf c ≤ ENNReal.ofReal (16 * Real.pi * c ^ 2) := by
  have hl := lowRoot_pos
  refine ⟨lowRoot ^ 2, by positivity, fun c hc hc1 => ⟨?_, ?_, ?_⟩⟩
  · exact le_iInf fun n => le_iInf fun z => le_iInf fun K => le_iInf fun h =>
      area_lower_bound h.2.1 h.2.2.1 hc hc1 h.2.2.2.1.le h.1 h.2.2.2.2
  · have h0 : 0 ≤ 1 - c := by linarith
    exact le_iInf fun n => le_iInf fun z => le_iInf fun h => iInf_le_of_le n <| iInf_le_of_le z <|
      iInf_le_of_le (realSegment (1 - c)) <| iInf_le_of_le ⟨h.1, isCompact_segment _,
        isConnected_segment h0, capacity_segment h0, h.2⟩ le_rfl
  · obtain ⟨n, hn, z, hz, h⟩ := area_upper_bound hc hc1
    exact iInf_le_of_le n <| iInf_le_of_le z <| iInf_le_of_le ⟨hn, hz⟩ h

/-- **Theorem 2.** -/
theorem theorem_two : ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    InjOn f (ball 0 1) → f 0 = 0 → deriv f 0 = 1 → ∀ L : ℝ, 0 < L →
      volume {ζ | ζ ∈ f '' ball 0 1 ∧ L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} ≤
        ENNReal.ofReal (C / L ^ 4) :=
  ⟨weakConst, weakConst_pos, fun _ h1 h2 h3 h4 _ hL => volume_inverse_deriv ⟨h1, h2, h3, h4⟩ hL⟩

/-- **Theorem 2 for a conformal map onto the unit disc.** Here `ψ` is the inverse of the conformal
map `g`, and `g` is defined on the image of `ψ`. -/
theorem theorem_two_conformal : ∃ C : ℝ, 0 < C ∧ ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) →
    InjOn ψ (ball 0 1) → ∀ L : ℝ, 0 < L →
      volume {w | w ∈ ψ '' ball 0 1 ∧ L < ‖deriv (invFunOn ψ (ball 0 1)) w‖} ≤
        ENNReal.ofReal (C / (‖deriv ψ 0‖ ^ 2 * L ^ 4)) := by
  refine ⟨weakConst, weakConst_pos, fun ψ hψ hinj L hL => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : Grinshpan.Flow.Radial.Loewner.DiskMap ψ 1 := ⟨hψ, hinj⟩
  set p := ψ 0 with hp
  set a := deriv ψ 0 with ha
  have ha0 : a ≠ 0 := hD.regular h0
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
  set f : ℂ → ℂ := fun z => a⁻¹ * (ψ z - p) with hf
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (a⁻¹ * deriv ψ z) z := fun z hz =>
    ((hψ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const p).const_mul a⁻¹
  have hS : DurenTauberianCoefficients.IsS f := by
    refine ⟨fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt, fun u hu v hv h => ?_,
      by simp [hf, hp], by rw [(hfd 0 h0).deriv, ← ha, inv_mul_cancel₀ ha0]⟩
    exact hinj hu hv (sub_left_injective (mul_left_cancel₀ (inv_ne_zero ha0) h))
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, deriv (invFunOn ψ (ball 0 1)) (ψ z) = (deriv ψ z)⁻¹ := by
    intro z hz
    have hu := isOpen_ball.mem_nhds hz
    refine ((hψ.analyticAt hu).hasStrictDerivAt.to_local_left_inverse (hD.regular hz) ?_
      ).hasDerivAt.deriv
    filter_upwards [hu] with w hw using hinj.leftInvOn_invFunOn hw
  have hsub : {w | w ∈ ψ '' ball 0 1 ∧ L < ‖deriv (invFunOn ψ (ball 0 1)) w‖} ⊆
      (fun ζ => p + a * ζ) '' {ζ | ζ ∈ f '' ball 0 1 ∧
        ‖a‖ * L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} := by
    rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨f z, ⟨mem_image_of_mem f hz, ?_⟩, by simp only [hf]; field_simp; ring⟩
    rw [deriv_inverse hS hz, (hfd z hz).deriv, mul_inv, inv_inv, norm_mul]
    rw [hinv z hz] at h
    gcongr
  refine (measure_mono hsub).trans ?_
  have himg : ∀ T : Set ℂ, volume ((fun ζ => p + a * ζ) '' T) =
      ENNReal.ofReal (‖a‖ ^ 2) * volume T := by
    intro T
    have h1 : (fun ζ => p + a * ζ) '' T = (fun ζ => p + ζ) '' (wirt a 0 '' T) := by
      rw [image_image]; exact image_congr fun ζ _ => by simp
    have h2 := det_wirt a 0
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, ContinuousLinearMap.det] at h2
    rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap, h2,
      abs_of_nonneg (sq_nonneg _)]
  rw [himg]
  refine (mul_le_mul_right (volume_inverse_deriv hS (L := ‖a‖ * L) (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **The variance disc.** If all zeros lie in the closed disc of radius `1 - c`, the lemniscate has
area at least `π (2 c - c ^ 2)`, which is larger than `π c ^ 2`. -/
theorem variance_disk {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1 - c) :
    ENNReal.ofReal (Real.pi * (2 * c - c ^ 2)) ≤ lemniscateArea z ∧
      Real.pi * c ^ 2 < Real.pi * (2 * c - c ^ 2) := by
  have hπ := Real.pi_pos
  refine ⟨?_, mul_lt_mul_of_pos_left (by nlinarith) hπ⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℂ := (n : ℂ)⁻¹ * ∑ i, z i with hb
  have hq : 0 ≤ 2 * c - c ^ 2 := by nlinarith
  have hsub : closedBall b √(2 * c - c ^ 2) ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} := by
    intro w hw
    have hw2 : ‖w - b‖ ^ 2 ≤ 2 * c - c ^ 2 := by
      rw [← Real.sq_sqrt hq]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact mem_closedBall.1 hw) 2
    -- the mean of the squared distances
    have hmean : ∑ i, ‖w - z i‖ ^ 2 = n * ‖w - b‖ ^ 2 + ∑ i, ‖z i‖ ^ 2 - n * ‖b‖ ^ 2 := by
      have h1 : ∑ i, z i = n * b := by
        rw [hb, mul_inv_cancel_left₀ (by exact_mod_cast hn.ne')]
      have e : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (conj u * v).re := fun u v => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      have h2 : ∑ i, (conj w * z i).re = n * (conj w * b).re := by
        rw [← Complex.re_sum, ← Finset.mul_sum, h1, mul_left_comm, ← Complex.ofReal_natCast,
          Complex.re_ofReal_mul]
      simp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
      simp; ring
    have hsum : ∑ i, ‖w - z i‖ ^ 2 ≤ n := by
      have h3 : ∑ i, ‖z i‖ ^ 2 ≤ n * (1 - c) ^ 2 := by
        calc _ ≤ ∑ _i : Fin n, (1 - c) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
          _ = _ := by simp
      have h4 : (n : ℝ) * ‖w - b‖ ^ 2 ≤ n * (2 * c - c ^ 2) := by gcongr
      have h5 : 0 ≤ (n : ℝ) * ‖b‖ ^ 2 := by positivity
      rw [hmean]; nlinarith
    -- the arithmetic-geometric mean inequality
    have hsq : ‖∏ i, (w - z i)‖ ^ 2 ≤ 1 := by
      rw [norm_prod, ← Finset.prod_pow]
      calc ∏ i, ‖w - z i‖ ^ 2 ≤ ∏ i, Real.exp (‖w - z i‖ ^ 2 - 1) :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => by
              linarith [Real.add_one_le_exp (‖w - z i‖ ^ 2 - 1)]
        _ = Real.exp (∑ i, ‖w - z i‖ ^ 2 - n) := by
            rw [← Real.exp_sum, Finset.sum_sub_distrib]; simp
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
  calc _ = volume (closedBall b √(2 * c - c ^ 2)) := by
        rw [volume_closedBall_ofReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hq]
    _ ≤ _ := measure_mono hsub

/-- **Proposition 3.** -/
theorem proposition_three : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 < c → c < 1 →
    ENNReal.ofReal (C₁ / Real.log (2 + min (n : ℝ) (Real.log (1 / c)))) ≤ diskInf n c ∧
      diskInf n c ≤ circleInf n c ∧
      circleInf n c ≤ ENNReal.ofReal (C₂ / Real.log (2 + min (n : ℝ) (Real.log (1 / c)))) := by
  have hD : 2 ≤ zeroConst := le_max_left _ _
  have hlD : 0 ≤ Real.log zeroConst := Real.log_nonneg (by linarith)
  have hC₂ : 0 < circleConst := by
    have : 0 ≤ Real.log (2 + (16 : ℝ) ^ firstStep) :=
      Real.log_nonneg (by linarith [pow_pos (show (0 : ℝ) < 16 by norm_num) firstStep])
    unfold circleConst; positivity
  refine ⟨1 / (102400 * (4 * Real.log zeroConst + 6)), circleConst, by positivity, hC₂,
    fun n hn c hc hc1 => ⟨?_, ?_, ?_⟩⟩
  · set Y := min (n : ℝ) (Real.log (1 / c)) with hY
    have hY0 : 0 < Y :=
      lt_min (by exact_mod_cast hn) (Real.log_pos (by rw [lt_div_iff₀ hc]; linarith))
    have hL : 1 / 2 ≤ Real.log (2 + Y) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 + Y by linarith)
      have h2 : (2 + Y)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
      linarith
    have hL0 : 0 < Real.log (2 + Y) := by linarith
    refine le_iInf fun z => le_iInf fun hz => ?_
    rcases lt_or_ge c (1 / 2) with h | h
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (disk_lower_bound hn hc h hz)
      have h1 : Real.log (zeroConst * Y + 1) ≤ Real.log zeroConst + Real.log (2 + Y) := by
        rw [← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      have h0 : 0 ≤ Real.log (zeroConst * Y + 1) := Real.log_nonneg (by
        linarith [mul_nonneg (by linarith : 0 ≤ zeroConst) hY0.le])
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (variance_disk hc hc1 hn hz).1
      have h1 : 1 / (102400 * (4 * Real.log zeroConst + 6)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith)
      rw [div_le_iff₀ hL0]
      have h2 : 1 ≤ Real.pi * (2 * c - c ^ 2) := by
        have h3 : 3 / 4 ≤ 2 * c - c ^ 2 := by nlinarith
        nlinarith [Real.two_le_pi]
      nlinarith
  · exact le_iInf fun z => le_iInf fun hz => iInf_le_of_le z <| iInf_le_of_le (fun i => (hz i).le) le_rfl
  · obtain ⟨z, hz, h⟩ := circle_upper_bound hn hc hc1
    exact iInf_le_of_le z <| iInf_le_of_le hz h

/-- **All degrees.** The infimum over all positive degrees for zeros in the disc of radius `1 - c`. -/
theorem disk_all_degrees : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ c : ℝ, 0 < c → c ≤ Real.exp (-2) →
    ENNReal.ofReal (C₁ / Real.log (Real.log (1 / c))) ≤ ⨅ (n : ℕ) (_ : 0 < n), diskInf n c ∧
      ⨅ (n : ℕ) (_ : 0 < n), diskInf n c ≤ ENNReal.ofReal (C₂ / Real.log (Real.log (1 / c))) := by
  obtain ⟨C₁, C₂, h1, h2, h⟩ := proposition_three
  refine ⟨C₁ / 2, C₂, by positivity, h2, fun c hc hc2 => ?_⟩
  have hc1 : c < 1 := hc2.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  set X := Real.log (1 / c) with hX
  have hX2 : 2 ≤ X := by
    have := (Real.log_le_iff_le_exp hc).2 hc2
    rw [hX, one_div, Real.log_inv]; linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  constructor
  · refine le_iInf fun n => le_iInf fun hn => le_trans (ENNReal.ofReal_le_ofReal ?_) (h n hn c hc hc1).1
    have hm0 : 0 < min (n : ℝ) X := lt_min (by exact_mod_cast hn) (by linarith)
    have h3 : Real.log (2 + min (n : ℝ) X) ≤ 2 * Real.log X := by
      rw [← Nat.cast_two, ← Real.log_pow, Nat.cast_two]
      exact Real.log_le_log (by linarith) (by nlinarith [min_le_right (n : ℝ) X])
    rw [div_div]
    exact div_le_div_of_nonneg_left h1.le (Real.log_pos (by linarith)) h3
  · have hn : 0 < ⌈X⌉₊ := Nat.ceil_pos.2 (by linarith)
    refine iInf_le_of_le ⌈X⌉₊ <| iInf_le_of_le hn ?_
    obtain ⟨-, h4, h5⟩ := h ⌈X⌉₊ hn c hc hc1
    refine h4.trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [min_eq_right (Nat.le_ceil X)]
    exact div_le_div_of_nonneg_left h2.le hlX (Real.log_le_log (by linarith) (by linarith))

end

noncomputable section

open DiscriminantsAndCapacity (discriminant diameter pairProduct)

/-- A set of positive transfinite diameter is bounded, since the second discriminant of an unbounded
set has the junk value `0`. -/
theorem isBounded_of_capacity_pos {K : Set ℂ} (h : 0 < capacity K) : Bornology.IsBounded K := by
  by_contra hK
  have hne : K.Nonempty := by
    by_contra h0
    exact hK (by rw [Set.not_nonempty_iff_eq_empty.1 h0]; exact Bornology.isBounded_empty)
  obtain ⟨a, ha⟩ := hne
  have hd : discriminant K 2 = 0 := by
    refine Real.sSup_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    refine hK (isBounded_iff_subset_closedBall a |>.2 ⟨max B 1, fun w hw => ?_⟩)
    have h1 := hB ⟨![w, a], by simp [Fin.forall_fin_two, hw, ha], rfl⟩
    have h2 : pairProduct ![w, a] = ‖w - a‖ * ‖w - a‖ := by
      have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      simp [pairProduct, Fin.prod_univ_two, e0, e1, norm_sub_rev a w]
    rw [h2] at h1
    rw [mem_closedBall, dist_eq_norm]
    by_contra hc
    push Not at hc
    have h3 := (le_max_left B 1).trans_lt hc
    have h4 := (le_max_right B 1).trans_lt hc
    nlinarith
  have hle : capacity K ≤ diameter K 2 := by
    refine csInf_le ⟨0, ?_⟩ ⟨2, le_rfl, rfl⟩
    rintro _ ⟨n, -, rfl⟩
    exact Real.rpow_nonneg (DiscriminantsAndCapacity.discriminant_nonneg K n) _
  have h0 : diameter K 2 = 0 := by
    rw [diameter, hd]; exact Real.zero_rpow (by norm_num)
  linarith

/-- The closure of a bounded set has the same discriminants. -/
theorem discriminant_closure {K : Set ℂ} (hK : Bornology.IsBounded K) (n : ℕ) :
    discriminant (closure K) n = discriminant K n := by
  have hb := DiscriminantsAndCapacity.bddAbove_pairProduct hK.isCompact_closure n
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [closure_empty]
  have hsub : {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ K) ∧ x = pairProduct w} ⊆
      {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ closure K) ∧ x = pairProduct w} := by
    rintro x ⟨w, hw, rfl⟩
    exact ⟨w, fun i => subset_closure (hw i), rfl⟩
  refine le_antisymm (csSup_le ⟨_, fun _ => a, fun _ => subset_closure ha, rfl⟩ ?_)
    (csSup_le_csSup hb ⟨_, fun _ => a, fun _ => ha, rfl⟩ hsub)
  rintro x ⟨w, hw, rfl⟩
  have hw' : w ∈ closure (Set.univ.pi fun _ : Fin n => K) := by
    rw [closure_pi_set]; exact fun i _ => hw i
  have hcl : IsClosed {v : Fin n → ℂ | pairProduct v ≤ discriminant K n} :=
    isClosed_le DiscriminantsAndCapacity.continuous_pairProduct continuous_const
  have hsb : (Set.univ.pi fun _ : Fin n => K) ⊆ {v | pairProduct v ≤ discriminant K n} :=
    fun v hv => le_csSup (hb.mono hsub) ⟨v, fun i => hv i (mem_univ i), rfl⟩
  exact closure_minimal hsb hcl hw'

/-- **The lower bound of Theorem 1 for connected sets that need not be compact.** This is the form
of the question in Erdős's 1976 paper. -/
theorem theorem_one_connected : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℝ, 0 < c → c < 1 →
    ∀ K : Set ℂ, IsConnected K → capacity K = 1 - c →
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
        ENNReal.ofReal (C₁ * c ^ 2) ≤ lemniscateArea z := by
  obtain ⟨C₁, _, h1, _, h⟩ := theorem_one
  refine ⟨C₁, h1, fun c hc hc1 K hK hcap n hn z hz => ?_⟩
  have hb := isBounded_of_capacity_pos (K := K) (by linarith)
  refine (h c hc hc1).1 (closure K) hb.isCompact_closure hK.closure ?_ n hn z
    fun i => subset_closure (hz i)
  rw [← hcap]
  simp only [capacity, diameter, discriminant_closure hb]

/-- **The exponent four in Theorem 2 is sharp**, with the bounded image of `z + z ^ 2 / 2`. -/
theorem theorem_two_sharp : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
    InjOn f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧ Bornology.IsBounded (f '' ball 0 1) ∧
    ∀ L : ℝ, 1 ≤ L → ENNReal.ofReal (Real.pi / 64 / L ^ 4) ≤
      volume {ζ | ζ ∈ f '' ball 0 1 ∧ L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} := by
  set f : ℂ → ℂ := fun z => z + z ^ 2 / 2 with hf
  have hd : ∀ z, HasDerivAt f (1 + z) z := fun z => by
    have := (hasDerivAt_id z).add (((hasDerivAt_id z).pow 2).div_const 2)
    refine this.congr_deriv ?_
    simp
  have hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < 1 + z.re := fun z hz => by
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).1
    linarith
  have hinj : InjOn f (ball 0 1) := fun u hu v hv h => by
    have h1 : (u - v) * (2 + u + v) = 0 := by
      have : u + u ^ 2 / 2 = v + v ^ 2 / 2 := h
      linear_combination 2 * this
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · have h3 := congrArg Complex.re h2
      have := hre u hu; have := hre v hv
      simp at h3; linarith
  have hS : DurenTauberianCoefficients.IsS f :=
    ⟨fun z _ => (hd z).differentiableAt.differentiableWithinAt, hinj, by simp [hf],
      by rw [(hd 0).deriv, add_zero]⟩
  refine ⟨f, hS.hol, hinj, by simp [hf], by rw [(hd 0).deriv, add_zero], ?_, fun L hL => ?_⟩
  · refine isBounded_closedBall (x := (0 : ℂ)) (r := 2) |>.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (mem_ball_zero_iff.1 hz).le
    rw [mem_closedBall_zero_iff]
    calc ‖z + z ^ 2 / 2‖ ≤ ‖z‖ + ‖z‖ ^ 2 / 2 := by
          refine (norm_add_le _ _).trans ?_
          simp
      _ ≤ 2 := by nlinarith [norm_nonneg z]
  have hL0 : 0 < L := by linarith
  set s : ℝ := (L ^ 2)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hsub : ball (((s / 4 - 1 / 2 : ℝ)) : ℂ) (s / 8) ⊆
      {ζ | ζ ∈ f '' ball 0 1 ∧ L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    -- `v = 2 ζ + 1` lies in the disc with centre `s / 2` and radius `s / 4`
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 2 = 2 * ζ + 1 := IsAlgClosed.exists_pow_nat_eq _ two_pos
    wlog hu0 : 0 ≤ u.re generalizing u
    · exact this (-u) (by rw [neg_sq, hu]) (by rw [Complex.neg_re]; linarith)
    have hv : ‖u ^ 2 - ((s / 2 : ℝ) : ℂ)‖ < s / 4 := by
      have e : u ^ 2 - ((s / 2 : ℝ) : ℂ) = 2 * (ζ - ((s / 4 - 1 / 2 : ℝ) : ℂ)) := by
        rw [hu]; push_cast; ring
      rw [e, norm_mul, Complex.norm_ofNat]; linarith
    have h1 : 0 < u.re ^ 2 - u.im ^ 2 := by
      have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hv)).1
      have h3 : (u ^ 2 - ((s / 2 : ℝ) : ℂ)).re = u.re ^ 2 - u.im ^ 2 - s / 2 := by
        rw [Complex.sub_re, Complex.ofReal_re, sq, Complex.mul_re]; ring
      rw [h3] at h2; linarith
    have hn : ‖u‖ ^ 2 < s := by
      have h2 := norm_sub_norm_le (u ^ 2) ((s / 2 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow] at h2
      linarith
    have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hure : 0 < u.re := by
      rcases hu0.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1; nlinarith [sq_nonneg u.im]
    have hz : u - 1 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      have h4 : u.re < 1 := by nlinarith [sq_nonneg u.im]
      nlinarith
    have hfz : f (u - 1) = ζ := by
      simp only [hf]; linear_combination hu / 2
    refine ⟨⟨u - 1, hz, hfz⟩, ?_⟩
    rw [← hfz, deriv_inverse hS hz, (hd _).deriv, norm_inv, add_sub_cancel]
    have hun : 0 < ‖u‖ := norm_pos_iff.2 fun h => by simp [h] at hure
    rw [lt_inv_comm₀ hL0 hun]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rwa [inv_pow]
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity),
    show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hs]; field_simp; norm_num

/-- Small case: in degree one the lemniscate has area `π`. -/
theorem lemniscateArea_one (z : Fin 1 → ℂ) : lemniscateArea z = ENNReal.ofReal Real.pi := by
  have h : {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} = closedBall (z 0) 1 := by
    ext w; simp [dist_eq_norm]
  rw [lemniscateArea, h, volume_closedBall_ofReal _ zero_le_one]; simp

end

end ErdosContinuumLemniscateArea
