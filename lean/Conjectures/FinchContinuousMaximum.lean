import Conjectures.FinchContinuousMaximum.Improvement
import Conjectures.FinchContinuousMaximum.Analytic

/-!
# Finch's continuous convex maximization problem

Source: S. Finch, *A Convex Maximization Problem: Continuous Case*, arXiv:math/9912036.

* `integral_le_four`: `1 / f` is integrable with integral at most 4 for every `f` in Finch's class.
* `exists_improvement` and `exists_improvement_of_Ico` (in `Improvement`): a feasible function
  with Finch's values on `[2, 3)` can be improved by more than `10⁻⁷`.
* `finch_not_maximizer`: Finch's proposed function `finch` does not maximize the integral.
* `finch_solution`, `isFinch_iff_Ico`, `finch_pieces`, `finch_prescription`: the recursive maximum
  has one solution on `[1, ∞)`, it is feasible, and it satisfies Finch's formulas.
* `finch_derivative`, `strictConvexOn_mul`: convexity and the derivative of the solution.
* `finch_coincidence`, `finch_infinite_coincidences`, `finch_junctions`: the continuous function
  and the discrete sequence agree at 2 and at every other point of nonanalyticity above 1.
* `finch_at_245395`: the value missing from Finch's table.
-/

open Set

namespace FinchContinuousMaximum

/-- Part (ii). For every feasible `f` the function `1 / f` is integrable on `[1, ∞)` and its
integral is at most 4. -/
theorem integral_le_four {f : ℝ → ℝ} (hf : Feasible f) :
    MeasureTheory.IntegrableOn (fun x => 1 / f x) (Ici 1) ∧ recipIntegral f ≤ 4 :=
  ⟨hf.integrable, hf.integral_le⟩

/-- The recursive maximum has the continuous feasible solution `finch`, and every solution agrees
with it on `[1, ∞)`. -/
theorem finch_solution :
    IsFinch finch ∧ Continuous finch ∧ Feasible finch ∧
      ∀ b, IsFinch b → EqOn b finch (Ici 1) :=
  ⟨isFinch_finch, continuous_finch, isFinch_finch.feasible, fun _ hb => hb.eqOn isFinch_finch⟩

/-- Finch's page 4 takes the maximum over `1 ≤ y < x`. This gives the same recursion. -/
theorem isFinch_iff_Ico (a : ℝ → ℝ) :
    IsFinch a ↔ (∀ x, 1 ≤ x → x ≤ 2 → a x = x) ∧
      ∀ x, 2 ≤ x → IsGreatest ((fun y => (y + 1) * (x - a y)) '' Ico 1 x) (a x) := by
  constructor
  · intro h
    refine ⟨h.init, fun x hx => ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy1, hyx, hy⟩ := h.exists_contact hx
      exact ⟨y, ⟨hy1, by linarith⟩, hy.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact h.line_le (by linarith) hy.1
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ⟨image_mono Ico_subset_Icc_self (h2 x hx).1, ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases hy.2.eq_or_lt with rfl | hlt
    · have := (h2 y hx).2 ⟨1, ⟨le_rfl, by linarith⟩, rfl⟩
      simp only [h1 1 le_rfl (by norm_num)] at this
      have h3 : (y + 1) * (y - a y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      simp only
      linarith
    · exact (h2 x hx).2 ⟨y, ⟨hy.1, hlt⟩, rfl⟩

/-- The explicit first pieces of Finch's function. -/
theorem finch_pieces {x : ℝ} :
    (1 ≤ x → x ≤ 2 → finch x = x) ∧ (2 ≤ x → x ≤ 3 → finch x = 2 * (x - 1)) ∧
    (3 ≤ x → x ≤ 5 → finch x = (x + 1) ^ 2 / 4) ∧ (5 ≤ x → x ≤ 8 → finch x = 3 * (x - 2)) ∧
    (8 ≤ x → x ≤ 12 → finch x = (x + 4) ^ 2 / 8) :=
  ⟨isFinch_finch.init x, fun h1 h2 => (isFinch_finch.piece_two_three h1 h2).2,
    fun h1 h2 => (isFinch_finch.piece_three_five h1 h2).2,
    fun h1 h2 => (isFinch_finch.piece_five_eight h1 h2).2,
    fun h1 h2 => (isFinch_finch.piece_eight_twelve h1 h2).2⟩

/-- Finch's implicit prescription for `x` in `[3, 5)` or `[8, ∞)`, with `a'` read as the right
derivative: exactly one `y ≥ 1` satisfies `(y + 1) a' y + a y = x`, and that `y` gives
`a x = (y + 1) (x - a y)`. -/
theorem finch_prescription {x : ℝ} (hx : (3 ≤ x ∧ x < 5) ∨ 8 ≤ x) :
    (∃! y, 1 ≤ y ∧ (y + 1) * derivWithin finch (Ici y) y + finch y = x) ∧
      ∀ y, 1 ≤ y → (y + 1) * derivWithin finch (Ici y) y + finch y = x →
        finch x = (y + 1) * (x - finch y) :=
  ⟨isFinch_finch.existsUnique_prescription hx, fun _ hy hxy =>
    isFinch_finch.eq_of_prescription (by rcases hx with hx | hx <;> linarith [hx]) hy hxy⟩

/-- For `x > 8` the solution `y` of the prescription exceeds 2, so that `a' y` there is an
ordinary derivative. -/
theorem finch_prescription_deriv {x : ℝ} (hx : 8 < x) :
    ∃! y, 2 < y ∧ (y + 1) * deriv finch y + finch y = x := by
  have h := isFinch_finch
  have hy := h.two_lt_contact hx
  refine ⟨contact finch x, ⟨hy, ?_⟩, fun z ⟨hz, ez⟩ => ?_⟩
  · rw [(h.hasDerivAt hy).deriv]
    linarith [h.eq_of_contact hx]
  · rw [(h.hasDerivAt hz).deriv] at ez
    have : tangency finch z = x := by rw [tangency]; linarith
    rw [← this, h.contact_tangency hz]

/-- The function is convex and strictly increasing on `[1, ∞)`. Its maximizing argument is
continuous on `[2, ∞)`, and one more than it is the derivative for `x > 2` and the right
derivative at 2. -/
theorem finch_derivative :
    ConvexOn ℝ (Ici 1) finch ∧ StrictMonoOn finch (Ici 1) ∧
      ContinuousOn (contact finch) (Ici 2) ∧
      (∀ x, 2 < x → HasDerivAt finch (contact finch x + 1) x) ∧
      HasDerivWithinAt finch 2 (Ici 2) 2 := by
  have h := isFinch_finch
  refine ⟨h.convexOn, h.strictMonoOn, h.contact_continuousOn, fun x hx => h.hasDerivAt hx, ?_⟩
  have := h.hasDerivWithinAt le_rfl
  rw [(h.piece_two_three le_rfl (by norm_num)).1] at this
  exact this.congr_deriv (by norm_num)

/-- For `x ≥ 2` the maximum over `1 ≤ y ≤ x` is attained at exactly one `y`. -/
theorem finch_existsUnique_maximizer {x : ℝ} (hx : 2 ≤ x) :
    ∃! y, y ∈ Icc 1 x ∧ finch x = (y + 1) * (x - finch y) := by
  have h := isFinch_finch
  obtain ⟨h1, h2⟩ := h.contact_spec hx
  exact ⟨contact finch x, ⟨⟨h1, by linarith [h.contact_le hx]⟩, h2⟩,
    fun y hy => (h.contact_eq hx hy.1.1 hy.2).symm⟩

/-- The function `F y = (y + 1) a y` is strictly convex. -/
theorem strictConvexOn_mul : StrictConvexOn ℝ (Ici 1) fun y => (y + 1) * finch y := by
  have h := isFinch_finch
  refine ⟨convex_Ici 1, fun y hy z hz hne p q hp hq hpq => ?_⟩
  have hc := h.convexOn.2 hy hz hp.le hq.le hpq
  have hy' : 1 ≤ y := hy
  have hz' : 1 ≤ z := hz
  simp only [smul_eq_mul] at hc ⊢
  have hprod : 0 < (y - z) * (finch y - finch z) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith [h.strictMonoOn hy hz hlt])
    · exact mul_pos (by linarith) (by linarith [h.strictMonoOn hz hy hlt])
  have hw : 0 ≤ p * y + q * z + 1 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hc hw
  have h2 : 0 < p * q * ((y - z) * (finch y - finch z)) := by positivity
  obtain rfl : q = 1 - p := by linarith
  linarith

/-- Part (iii) is false: some feasible `g` has a reciprocal integral larger than that of Finch's
function by more than `10⁻⁷`. -/
theorem finch_not_maximizer :
    ∃ g, Feasible g ∧ recipIntegral finch + 1 / 10 ^ 7 < recipIntegral g :=
  exists_improvement isFinch_finch.feasible fun _ hx =>
    (isFinch_finch.piece_two_three hx.1 hx.2).2

/-- For every triple `(k, v, s)` obtained by iterating `next` from a starting triple, both
functions have value `v` at `k`. -/
theorem finch_coincidence {t : ℕ × ℕ × ℕ} (ht : t ∈ starts) (n : ℕ) :
    finch (next^[n] t).1 = (next^[n] t).2.1 ∧ discrete (next^[n] t).1 = (next^[n] t).2.1 :=
  isFinch_finch.coincidence ht n

/-- Finch's conjecture: the two functions agree at infinitely many positive integers. -/
theorem finch_infinite_coincidences : {k : ℕ | 1 ≤ k ∧ finch k = discrete k}.Infinite :=
  isFinch_finch.infinite_coincidences

/-- Among `x > 1` the points where `finch` is not real analytic are exactly 2 and the first
coordinates of all successors of the starting triples. -/
theorem finch_junctions :
    {x : ℝ | 1 < x ∧ ¬ AnalyticAt ℝ finch x}
      = {2} ∪ {x : ℝ | ∃ t ∈ starts, ∃ n : ℕ, x = (next^[n + 1] t).1} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact (isFinch_finch.not_analyticAt_iff h1).mp h2
  · intro hx
    have h1 : 1 < x := by
      rcases hx with rfl | ⟨t, ht, n, rfl⟩
      · norm_num
      · have := two_lt_iterate isFinch_finch ht n
        exact_mod_cast (by lia : 1 < (next^[n + 1] t).1)
    exact ⟨h1, (isFinch_finch.not_analyticAt_iff h1).mpr hx⟩

/-- Every point of nonanalyticity above 1 is an integer at which the two functions agree. -/
theorem finch_eq_discrete_of_not_analyticAt {x : ℝ} (hx : 1 < x) (ha : ¬ AnalyticAt ℝ finch x) :
    ∃ k : ℕ, x = k ∧ finch k = discrete k := by
  rcases (isFinch_finch.not_analyticAt_iff hx).mp ha with rfl | ⟨t, ht, n, rfl⟩
  · refine ⟨2, by norm_num, ?_⟩
    have := isFinch_finch.two
    rw [discrete_two]
    exact_mod_cast this
  · obtain ⟨h1, h2⟩ := finch_coincidence ht (n + 1)
    exact ⟨_, rfl, by rw [h1, h2]; simp⟩

/-- The first coordinates listed in the written table. -/
theorem coordinate_table :
    (List.range 6).map (fun n => (next^[n] (1, 1, 1)).1) = [1, 3, 12, 84, 1781, 245395] ∧
    (List.range 5).map (fun n => (next^[n] (2, 2, 1)).1) = [2, 5, 27, 276, 12460] ∧
    (List.range 5).map (fun n => (next^[n] (2, 2, 2)).1) = [2, 8, 45, 657, 49312] := by
  decide

/-- The entry missing from Finch's table. -/
theorem finch_at_245395 : finch 245395 = 269919540 ∧ discrete 245395 = 269919540 := by
  have h := finch_coincidence (t := (1, 1, 1)) (by simp [starts]) 5
  have e : next^[5] (1, 1, 1) = (245395, 269919540, 1782) := by decide
  rw [e] at h
  exact_mod_cast h

/-- Both functions have value 12 at 6, where `finch` is analytic. -/
theorem finch_at_six : finch 6 = 12 ∧ discrete 6 = 12 ∧ AnalyticAt ℝ finch 6 :=
  ⟨isFinch_finch.six.1, isFinch_finch.six.2, by
    by_contra h
    rcases isFinch_finch.eq_of_not_analyticAt (by norm_num) (by norm_num) h with h | h | h <;>
      norm_num at h⟩

/-- The subgradient condition at the maximizing argument. With `F y = (y + 1) a y` and
`y = contact finch x`, the right derivative of `F` at `y` is at least `x`, and for `y > 1` the
left derivative of `F` at `y` is at most `x`. -/
theorem contact_subgradient {x : ℝ} (hx : 2 ≤ x) :
    (∃ r, HasDerivWithinAt (fun y => (y + 1) * finch y) r (Ici (contact finch x))
        (contact finch x) ∧ x ≤ r) ∧
      (1 < contact finch x → ∃ l, HasDerivWithinAt (fun y => (y + 1) * finch y) l
        (Iic (contact finch x)) (contact finch x) ∧ l ≤ x) := by
  have h := isFinch_finch
  obtain ⟨h1, h2⟩ := h.contact_spec hx
  set y := contact finch x
  have hF : ∀ t, 1 ≤ t → (y + 1) * finch y + x * (t - y) ≤ (t + 1) * finch t := fun t ht => by
    have := h.line_le (x := x) (by linarith) ht
    linarith
  constructor
  · obtain ⟨d, hd⟩ : ∃ d, HasDerivWithinAt finch d (Ici y) y := by
      rcases lt_or_ge y 2 with hy | hy
      · refine ⟨1, (hasDerivWithinAt_id y _).congr_of_eventuallyEq ?_ (h.init y h1 hy.le)⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)]
          with t ht ht2 using h.init t (h1.trans ht) (le_of_lt ht2)
      · exact ⟨_, (h.hasDerivWithinAt hy).mono (Ici_subset_Ici.mpr hy)⟩
    have hr := ((hasDerivWithinAt_id y (Ici y)).add_const 1).mul hd
    refine ⟨_, hr, ?_⟩
    have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hr.Ioi_of_Ici
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : y < t := ht
    rw [slope_def_field, le_div_iff₀ (by linarith)]
    have := hF t (by linarith)
    simp only [Pi.mul_apply, id]
    linarith
  · intro hy1
    obtain ⟨d, hd⟩ : ∃ d, HasDerivWithinAt finch d (Iic y) y := by
      rcases le_or_gt y 2 with hy | hy
      · refine ⟨1, (hasDerivWithinAt_id y _).congr_of_eventuallyEq ?_ (h.init y h1 hy)⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy1)]
          with t ht ht2 using h.init t (le_of_lt ht2) (le_trans ht hy)
      · exact ⟨_, (h.hasDerivAt hy).hasDerivWithinAt⟩
    have hl := ((hasDerivWithinAt_id y (Iic y)).add_const 1).mul hd
    refine ⟨_, hl, ?_⟩
    have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hl.Iio_of_Iic
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy1)]
      with t ht ht1
    have ht' : t < y := ht
    rw [slope_def_field, div_le_iff_of_neg (by linarith)]
    have := hF t (le_of_lt ht1)
    simp only [Pi.mul_apply, id]
    linarith

end FinchContinuousMaximum
