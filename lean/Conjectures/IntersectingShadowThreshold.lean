import Conjectures.IntersectingShadowThreshold.Constant
import Conjectures.IntersectingShadowThreshold.Example

/-!
# Sharp size thresholds for the intersecting shadow inequality

Frankl and Katona, Problem 7.4, ask how large a `t`-intersecting family `𝓕` of `k`-subsets of
`[n]` has to be to guarantee `|∂^j 𝓕| ≥ γ |𝓕|`, where
`γ = C(t + 2w, t + w - j) / C(t + 2w, t + w)` and the size is measured in units of
`C(n, k - t - w - 1)`.

Here `[n]` is `range n = {0, …, n - 1}`, `∂^[j]` is Mathlib's iterated shadow and `TInt t 𝓕` says
that any two members of `𝓕`, possibly equal, share at least `t` points.

* `theorem_one`: for `1 ≤ j < t` and `t + w + 1 < k`, the limit of `M(n) / C(n, k - t - w - 1)`
  is the finite maximum `threshold t j w` of formula (3), and `M(n)` is at most this constant
  times the binomial coefficient for all large `n`.
* `isLeast_threshold`: this constant is the least sufficient one.
* `theorem_two`: for `1 ≤ j < t` and `k = t + w + 1`, `M(n)` is eventually the integer
  `constantThreshold t j w` of formula (14).
* `isLeast_all_widths`: the least constant that works for all widths `w ≤ k - t - 1`.
* `katona_no_size_condition`, `isLeast_self`: the cases `w = k - t` and `j = t`.
* `isLeast_example`: for `t = 2`, `j = 1`, `w = 5` and `k ≥ 9` the least constant is
  `3007 + 1/35`.
-/

namespace IntersectingShadowThreshold

open Finset Filter Topology
open scoped FinsetFamily

/-- The property asked for in Problem 7.4: for all sufficiently large `n`, every `t`-intersecting
family of `k`-subsets of `[n]` with more than `c C(n, k - t - w - 1)` members satisfies the shadow
inequality of width `w`. -/
def Sufficient (t j w k : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ 𝓕 ⊆ powersetCard k (range n), TInt t 𝓕 →
    c * n.choose (k - (t + w + 1)) < #𝓕 → widthRatio t j w * #𝓕 ≤ #(∂^[j] 𝓕)

/-- In terms of the maximal size `M(n)` of a counterexample, display (2). -/
lemma sufficient_iff {t j w k : ℕ} {c : ℝ} (hc : 0 ≤ c) : Sufficient t j w k c ↔
    ∀ᶠ n : ℕ in atTop, (maxBad t j w k n : ℝ) ≤ c * n.choose (k - (t + w + 1)) := by
  refine eventually_congr (Eventually.of_forall fun n => ⟨fun h => ?_, fun h 𝓕 hF hint hlt => ?_⟩)
  · rcases maxBad_spec t j w k n with h0 | ⟨𝓕, hF, hint, hpos, he⟩
    · rw [h0]; push_cast; positivity
    · by_contra hn
      have := h 𝓕 hF hint (by rw [he]; exact not_le.1 hn)
      unfold excess at hpos; linarith
  · by_contra hn
    have h1 : 0 < excess (widthRatio t j w) j 𝓕 := by unfold excess; linarith [not_le.1 hn]
    have h2 : (#𝓕 : ℝ) ≤ maxBad t j w k n := by exact_mod_cast le_maxBad hF hint h1
    linarith

/-! ### Positive degree -/

/-- **Theorem 1.** Let `1 ≤ j < t` and `s = k - (t + w + 1) ≥ 1`. The maximum `K` of `C(m, d)` and
the numbers (3), with `d = t + w + 1` and `m = t + 2w + 2`, is the limit of `M(n) / C(n, s)`, and
`M(n) ≤ K C(n, s)` for all large `n`. Moreover `C ≤ K < 2C`, and `K = C = t + 2` if `w = 0`. -/
theorem theorem_one {t j w k : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hk : t + w + 1 < k) :
    IsGreatest (candidates t j w) (threshold t j w) ∧
    Tendsto (fun n : ℕ => (maxBad t j w k n : ℝ) / n.choose (k - (t + w + 1))) atTop
      (𝓝 (threshold t j w)) ∧
    (∀ᶠ n : ℕ in atTop, (maxBad t j w k n : ℝ) ≤
      threshold t j w * n.choose (k - (t + w + 1))) ∧
    ((t + 2 * w + 2).choose (t + w + 1) : ℝ) ≤ threshold t j w ∧
    threshold t j w < 2 * (t + 2 * w + 2).choose (t + w + 1) ∧
    (w = 0 → threshold t j w = (t + 2 * w + 2).choose (t + w + 1) ∧ threshold t j w = t + 2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 ≤ s ∧ k = t + w + 1 + s := ⟨k - (t + w + 1), by omega, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hub := eventually_maxBad_le (w := w) hj hjt hs
  refine ⟨threshold_isGreatest t j w, ?_, hub, choose_le_threshold t j w,
    threshold_lt hj hjt.le, ?_⟩
  · have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n.choose s := by
      filter_upwards [eventually_ge_atTop s] with n hn
      exact_mod_cast Nat.choose_pos hn
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [eventually_lt_maxBad hj hjt hs hy, hpos] with n h1 h2
      rwa [lt_div_iff₀ h2]
    · filter_upwards [hub, hpos] with n h1 h2
      exact ((div_le_iff₀ h2).2 h1).trans_lt hy
  · rintro rfl
    have h1 := threshold_zero hj hjt.le
    refine ⟨?_, h1⟩
    have h2 : (t + 2 * 0 + 2).choose (t + 0 + 1) = t + 2 := by
      rw [← Nat.choose_symm (by omega)]
      simp [show t + 2 - (t + 1) = 1 by omega]
    rw [h1, h2]; push_cast; ring

lemma threshold_nonneg (t j w : ℕ) : 0 ≤ threshold t j w :=
  le_trans (by positivity) (choose_le_threshold t j w)

/-- The least sufficient constant in positive degree. -/
theorem isLeast_threshold {t j w k : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hk : t + w + 1 < k) :
    IsLeast {c : ℝ | 0 ≤ c ∧ Sufficient t j w k c} (threshold t j w) := by
  obtain ⟨-, hlim, hub, -⟩ := theorem_one hj hjt hk
  have h0 := threshold_nonneg t j w
  refine ⟨⟨h0, (sufficient_iff h0).2 hub⟩, fun c hc => ?_⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [(sufficient_iff hc.1).1 hc.2, eventually_ge_atTop (k - (t + w + 1))] with n h1 h2
  exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos h2)).2 h1

/-- The threshold in positive degree is rational. -/
theorem threshold_rational (t j w : ℕ) : ∃ q : ℚ, threshold t j w = q := by
  rcases (threshold_isGreatest t j w).1 with h | ⟨𝒜, ℬ, ℓ, -, he⟩
  · exact ⟨((t + 2 * w + 2).choose (t + w + 1) : ℕ), by rw [h]; push_cast; rfl⟩
  · set g : ℚ := ((t + 2 * w).choose (t + w - j) : ℚ) / (t + 2 * w).choose (t + w)
    refine ⟨#𝒜 + (g * #𝒜 - #(∂^[j] 𝒜)) / ((#(∂^[j] ℬ) : ℚ) / #ℬ - g), ?_⟩
    rw [he, pairValue, excess, widthRatio]
    push_cast [g]
    rfl

/-! ### Constant degree -/

/-- **Theorem 2.** Let `1 ≤ j < t` and `k = t + w + 1`. The maximum `M(n)` is eventually the
largest total `K₀` of integers admissible for (14), and `C ≤ K₀ < 2C`. -/
theorem theorem_two {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    IsGreatest {N | ∃ a, Admissible t j w a ∧ N = total t w a} (constantThreshold t j w) ∧
    (∀ᶠ n : ℕ in atTop, maxBad t j w (t + w + 1) n = constantThreshold t j w) ∧
    (t + 2 * w + 2).choose (t + w + 1) ≤ constantThreshold t j w ∧
    constantThreshold t j w < 2 * (t + 2 * w + 2).choose (t + w + 1) :=
  ⟨constantThreshold_isGreatest w hj hjt,
    (eventually_ge_atTop _).mono fun _ hn => constantThreshold_eq hj hjt hn,
    constantThreshold_bounds w hj hjt⟩

lemma sufficient_constant {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) {c : ℝ} (hc : 0 ≤ c) :
    Sufficient t j w (t + w + 1) c ↔ (constantThreshold t j w : ℝ) ≤ c := by
  have h := (theorem_two w hj hjt).2.1
  rw [sufficient_iff hc, Nat.sub_self]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  constructor
  · intro h1
    obtain ⟨n, h2, h3⟩ := (h.and h1).exists
    rwa [h2] at h3
  · intro h1
    filter_upwards [h] with n h2
    rwa [h2]

/-- The least sufficient constant when `k = t + w + 1`. -/
theorem isLeast_constantThreshold {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    IsLeast {c : ℝ | 0 ≤ c ∧ Sufficient t j w (t + w + 1) c} (constantThreshold t j w) :=
  ⟨⟨by positivity, (sufficient_constant w hj hjt (by positivity)).2 le_rfl⟩,
    fun _ hc => (sufficient_constant w hj hjt hc.1).1 hc.2⟩

/-- Increasing the width by one at least doubles `C`. -/
lemma two_mul_choose_le (t w : ℕ) : 2 * (t + 2 * w + 2).choose (t + w + 1) ≤
    (t + 2 * (w + 1) + 2).choose (t + (w + 1) + 1) := by
  have h1 := Nat.choose_succ_succ' (t + 2 * w + 2 + 1) (t + w + 1)
  have h2 := Nat.choose_succ_succ' (t + 2 * w + 2) (t + w)
  have h3 := Nat.choose_succ_succ' (t + 2 * w + 2) (t + w + 1)
  rw [show t + 2 * (w + 1) + 2 = t + 2 * w + 2 + 1 + 1 by ring,
    show t + (w + 1) + 1 = t + w + 1 + 1 by ring]
  omega

lemma two_mul_choose_le_of_lt {t w w' : ℕ} (h : w < w') :
    2 * (t + 2 * w + 2).choose (t + w + 1) ≤ (t + 2 * w' + 2).choose (t + w' + 1) := by
  induction w', h using Nat.le_induction with
  | base => exact two_mul_choose_le t w
  | succ w' _ ih => have := two_mul_choose_le t w'; omega

/-- The second part of Theorem 2: the least constant that works for all the widths
`0 ≤ w ≤ k - t - 1` is `K₀` at the largest width. -/
theorem isLeast_all_widths {t j k : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hk : t < k) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ w ≤ k - t - 1, Sufficient t j w k c}
      (constantThreshold t j (k - t - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, k = t + v + 1 := ⟨k - t - 1, by omega⟩
  rw [show t + v + 1 - t - 1 = v by omega]
  refine ⟨⟨by positivity, fun w hw => ?_⟩, fun c hc =>
    (sufficient_constant v hj hjt hc.1).1 (hc.2 v le_rfl)⟩
  rcases hw.eq_or_lt with rfl | hw
  · exact (sufficient_constant _ hj hjt (by positivity)).2 le_rfl
  · obtain ⟨-, -, hub, -, hlt, -⟩ := theorem_one (k := t + v + 1) hj hjt
      (by omega : t + w + 1 < t + v + 1)
    refine (sufficient_iff (by positivity)).2 (hub.mono fun n hn => hn.trans ?_)
    refine mul_le_mul_of_nonneg_right (hlt.le.trans ?_) (by positivity)
    exact_mod_cast (two_mul_choose_le_of_lt hw).trans (theorem_two v hj hjt).2.2.1

/-! ### The cases without a size condition -/

/-- For the largest width `w = k - t` the inequality holds for every family, by Katona's theorem. -/
theorem katona_no_size_condition {t j k : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) (n : ℕ) :
    maxBad t j (k - t) k n = 0 := by
  rcases maxBad_spec t j (k - t) k n with h | ⟨𝓕, hF, hint, hpos, -⟩
  · exact h
  · have := katona_shadow (hj.trans hjt) hjt (sized_of_subset hF) hint
    unfold excess at hpos; linarith

/-- For `j = t` there is no counterexample at any width. -/
theorem maxBad_self {t : ℕ} (ht : 1 ≤ t) (w k n : ℕ) : maxBad t t w k n = 0 := by
  rcases maxBad_spec t t w k n with h | ⟨𝓕, hF, hint, hpos, -⟩
  · exact h
  · have := katona_shadow ht le_rfl (sized_of_subset hF) hint
    unfold excess at hpos
    rw [widthRatio_self] at this hpos
    linarith

/-- For `j = t` the least nonnegative constant is zero. -/
theorem isLeast_self {t : ℕ} (ht : 1 ≤ t) (w k : ℕ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ Sufficient t t w k c} 0 :=
  ⟨⟨le_rfl, (sufficient_iff le_rfl).2 (Eventually.of_forall fun n => by
    rw [maxBad_self ht]; simp)⟩, fun _ hc => hc.1⟩

/-! ### The example -/

/-- **Section 7.** For `t = 2`, `j = 1`, `w = 5` and any `k ≥ 9` the least sufficient constant is
`3007 + 1/35`; here the ratio is `7/6`, the unit is `C(n, k - 8)`, and `C(14, 8) = 3003`. -/
theorem isLeast_example {k : ℕ} (hk : 9 ≤ k) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∀ 𝓕 ⊆ powersetCard k (range n), TInt 2 𝓕 →
      c * n.choose (k - 8) < #𝓕 → 7 / 6 * (#𝓕 : ℝ) ≤ #(∂ 𝓕)} (3007 + 1 / 35) := by
  have h := isLeast_threshold (t := 2) (j := 1) (w := 5) (k := k) le_rfl (by norm_num) (by omega)
  rw [threshold_example] at h
  unfold Sufficient at h
  rw [ratio_example] at h
  exact h

/-- In positive degree the sufficient nonnegative constants are exactly those from `K` on. -/
theorem sufficient_threshold_iff {t j w k : ℕ} {c : ℝ} (hj : 1 ≤ j) (hjt : j < t)
    (hk : t + w + 1 < k) (hc : 0 ≤ c) : Sufficient t j w k c ↔ threshold t j w ≤ c := by
  have h := isLeast_threshold hj hjt hk
  refine ⟨fun hs => h.2 ⟨hc, hs⟩, fun hle => (sufficient_iff hc).2 ?_⟩
  filter_upwards [(sufficient_iff h.1.1).1 h.1.2] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Every constant in positive degree is strictly below `K₀` at the largest width `k - t - 1`,
as asserted at the end of Section 6. -/
theorem threshold_lt_constantThreshold {t j w k : ℕ} (hj : 1 ≤ j) (hjt : j < t)
    (hk : t + w + 1 < k) : threshold t j w < constantThreshold t j (k - t - 1) := by
  refine (threshold_lt hj hjt.le).trans_le ?_
  exact_mod_cast (two_mul_choose_le_of_lt (t := t) (by omega : w < k - t - 1)).trans
    (theorem_two (k - t - 1) hj hjt).2.2.1

end IntersectingShadowThreshold
