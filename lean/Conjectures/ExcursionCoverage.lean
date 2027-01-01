import Conjectures.ExcursionCoverage.Threshold

/-! # The coverage test for a fair walk on any probability space -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExcursionCoverage

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- The sequence of steps of the walk at the sample point `ω`. -/
def path (X : ℕ → Ω → ℤ) (ω : Ω) : ℕ → ℤ := fun i => X i ω

lemma IsFairWalk.measurable_path (h : IsFairWalk P X) : Measurable (path X) :=
  Measurable.of_eval h.measurable

lemma IsFairWalk.map_eq (h : IsFairWalk P X) : P.map (path X) = W := by
  have := h.indep.isProbabilityMeasure
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map h.measurable).1 h.indep
  have h2 : ∀ i, P.map (X i) = coin := by
    intro i
    refine Measure.ext_of_singleton fun a => ?_
    rw [coin_singleton, Measure.map_apply (h.measurable i) (measurableSet_singleton a)]
    by_cases ha1 : a = 1
    · subst ha1; rw [ite_eq_left (Or.inl rfl)]; exact h.up i
    by_cases ha2 : a = -1
    · subst ha2; rw [ite_eq_left (Or.inr rfl)]; exact h.down i
    rw [ite_eq_right (by tauto)]
    have m1 : ∀ a : ℤ, MeasurableSet {ω | X i ω = a} := fun a => h.measurable i (measurableSet_singleton a)
    have h3 : P ({ω | X i ω = 1} ∪ {ω | X i ω = -1}) = 1 := by
      have hd : Disjoint {ω | X i ω = 1} {ω | X i ω = -1} :=
        Set.disjoint_left.2 fun ω (h1 : X i ω = 1) (h2 : X i ω = -1) => by omega
      rw [measure_union hd (m1 _), h.up i, h.down i]
      exact ENNReal.add_halves 1
    have h4 := (prob_compl_eq_zero_iff ((m1 1).union (m1 (-1)))).2 h3
    refine measure_mono_null (fun ω (hω : X i ω = a) => ?_) h4
    rintro (h5 | h5)
    · exact ha1 (hω.symm.trans h5)
    · exact ha2 (hω.symm.trans h5)
  unfold path W
  rw [h1]; congr 1; funext i; exact h2 i

lemma IsFairWalk.ae {p : (ℕ → ℤ) → Prop} (h : IsFairWalk P X) (hp : ∀ᵐ y ∂W, p y) :
    ∀ᵐ ω ∂P, p (path X ω) :=
  ae_of_ae_map h.measurable_path.aemeasurable (h.map_eq ▸ hp)

/-- The condition of the theorem: the counts are eventually positive, and
`∑_{k ≥ 1} N_k w_k(x)` converges. The sum is taken in `[0, ∞]`, since `N_k` can be infinite. -/
def CoverageTest (f : ℕ → ℕ) (x : ℝ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ f n) ∧
    ∑' k : ℕ, (N f (k + 1) : ℝ≥0∞) * ENNReal.ofReal (w x (k + 1)) < ⊤

lemma ser_eq_succ (f : ℕ → ℕ) (x : ℝ) :
    ser f x = ∑' k : ℕ, (N f (k + 1) : ℝ≥0∞) * ENNReal.ofReal (w x (k + 1)) := by
  rw [ser, tsum_eq_zero_add' ENNReal.summable]; simp

lemma mem_Ev {y : ℕ → ℤ} {k n : ℕ} {a : ℝ} : y ∈ Ev k n a ↔ a < R y k n := by rw [R_eq]; rfl

/-- **The coverage test, convergence.** Under the condition, the `f n` longest pieces cover at least
`(1 - x) n` steps for all large `n`, almost surely. -/
theorem eventually_covered (hX : IsFairWalk P X) {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (h : CoverageTest f x) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H (path X ω) (f n) n := by
  refine hX.ae (p := fun y => ∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H y (f n) n)
    ((converge h0 h1 h.1 (by rw [ser_eq_succ]; exact h.2.ne)).mono fun y hy => ?_)
  refine hy.mono fun n hn => ?_
  rw [mem_Ev, R] at hn; linarith

/-- **The coverage test, divergence.** If the condition fails, then strict failures
`R_{f(n)}(n) > x n` occur infinitely often, almost surely. -/
theorem failures_infinitely_often (hX : IsFairWalk P X) {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (h : ¬ CoverageTest f x) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, x * n < R (path X ω) (f n) n := by
  by_cases hf : ∀ᶠ n in atTop, 1 ≤ f n
  · have h2 : ser f x = ⊤ := by
      rw [ser_eq_succ]; by_contra hne; exact h ⟨hf, lt_top_iff_ne_top.2 hne⟩
    exact hX.ae ((diverge h0 h1 h2).mono fun y hy => hy.mono fun n hn => mem_Ev.1 hn)
  · refine ae_of_all _ fun ω => ?_
    refine ((not_eventually.1 hf).and_eventually (eventually_ge_atTop 1)).mono fun n hn => ?_
    have hz : f n = 0 := by omega
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn.2
    rw [R_eq, hz, Rn_zero]
    exact mul_lt_of_lt_one_left hnp h1

lemma not_eventually_of_failures {y : ℕ → ℤ} {f : ℕ → ℕ} {x : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, x * n < R y (f n) n) : ¬ ∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H y (f n) n :=
  fun hc => h (hc.mono fun n hn => not_lt.2 (by unfold R; linarith))

/-- **Theorem (Question 1), display (1).** For every deterministic sequence of counts and every
`0 < x < 1`, almost surely: the `f n` longest pieces cover at least `(1 - x) n` steps for all large
`n` if and only if the counts are eventually positive and `∑_{k ≥ 1} N_k w_k(x) < ∞`. -/
theorem coverage_iff (hX : IsFairWalk P X) (f : ℕ → ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∀ᵐ ω ∂P, (∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H (path X ω) (f n) n) ↔ CoverageTest f x := by
  by_cases h : CoverageTest f x
  · exact (eventually_covered hX h0 h1 h).mono fun ω hω => iff_of_true hω h
  · exact (failures_infinitely_often hX h0 h1 h).mono fun ω hω =>
      iff_of_false (not_eventually_of_failures hω) h

/-- For `x ≥ 1` coverage holds for every path, every count and every time. -/
theorem covered_of_one_le (y : ℕ → ℤ) (k n : ℕ) {x : ℝ} (h : 1 ≤ x) : (1 - x) * n ≤ H y k n :=
  (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)).trans (Nat.cast_nonneg _)

/-- **Nondecreasing counts, display (2).** For eventually nondecreasing counts the series
of the test converges exactly when `∑_{n ≥ 1} √(f n) / n * exp (-I(x) f n)` converges. (The term at
`n = 0` is zero in Lean.) -/
theorem monotone_test {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hpos : ∀ᶠ n in atTop, 1 ≤ f n)
    (hf : ∃ M, ∀ m n, M ≤ m → m ≤ n → f m ≤ f n) :
    CoverageTest f x ↔ Summable fun n : ℕ => √(f n : ℝ) / n * Real.exp (-(rate x * f n)) := by
  rw [CoverageTest, and_iff_right hpos, ← ser_eq_succ, ser_iff_times h0 h1 hf, tsum_congr (tt_eq f x),
    ← summable_iff_lt_top fun n => by positivity]

/-- **The second-order threshold.** Let `f n = ⌊(log log n + b log log log n) / I(x)⌋` for all large
`n`. If `b > 3/2`, coverage holds for all large `n`, almost surely. If `b ≤ 3/2`, strict failures
occur infinitely often, almost surely. -/
theorem threshold (hX : IsFairWalk P X) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (b : ℝ) {f : ℕ → ℕ}
    (hf : ∀ᶠ n : ℕ in atTop, f n =
      ⌊(Real.log (Real.log n) + b * Real.log (Real.log (Real.log n))) / rate x⌋₊) :
    (3 / 2 < b → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H (path X ω) (f n) n) ∧
      (b ≤ 3 / 2 → ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, x * n < R (path X ω) (f n) n) := by
  obtain ⟨hpos, hmono, hs⟩ := threshold_series (rate_pos h0 h1) b (f := f) hf
  have h := (monotone_test h0 h1 hpos hmono).trans hs
  exact ⟨fun hb => eventually_covered hX h0 h1 (h.2 hb),
    fun hb => failures_infinitely_often hX h0 h1 fun hc => not_lt.2 hb (h.1 hc)⟩

/-- **Consequence (Question 2), display (3).** With `b_j = min {f n : j ≤ log n < j + 1}`, almost
surely: the covered fraction tends to one if and only if `∑_{j ≥ 0} exp (-c b_j)` converges for
every `c > 0`. -/
theorem fraction_tendsto_one_iff (hX : IsFairWalk P X) (f : ℕ → ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (H (path X ω) (f n) n : ℝ) / n) atTop (𝓝 1) ↔
      ∀ c : ℝ, 0 < c → Summable fun j => Real.exp (-(c * blockMin f j)) := by
  have hfail : ∀ x : ℝ, 0 < x → x < 1 → ¬ CoverageTest f x →
      ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ => (H (path X ω) (f n) n : ℝ) / n) atTop (𝓝 1) := by
    intro x h0 h1 hc
    refine (failures_infinitely_often hX h0 h1 hc).mono fun ω hω ht => ?_
    refine not_eventually_of_failures hω ?_
    filter_upwards [ht.eventually_const_lt (show 1 - x < 1 by linarith), eventually_gt_atTop 0] with n hn hn0
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ((lt_div_iff₀ hnp).1 hn).le
  by_cases h : ∀ c : ℝ, 0 < c → Summable fun j => Real.exp (-(c * blockMin f j))
  · obtain ⟨hpos, hs⟩ := blocks_good h
    have h2 : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
        (1 - 1 / ((m : ℝ) + 2)) * n ≤ H (path X ω) (f n) n := by
      rw [ae_all_iff]; intro m
      have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have h4 : 1 / ((m : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
      exact eventually_covered hX h3 h4 ⟨hpos, by rw [← ser_eq_succ]; exact hs _ h3 h4⟩
    refine h2.mono fun ω hω => iff_of_true ?_ h
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm' : 1 / ((m : ℝ) + 2) < ε := lt_of_le_of_lt (by gcongr; norm_num) hm
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hω m)
    refine ⟨M, fun n hn => ?_⟩
    have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have a1 := hM n (le_of_lt hn)
    have a2 : (H (path X ω) (f n) n : ℝ) ≤ n := by
      have := H_add_Rn (x := path X ω) (f n) n
      exact_mod_cast (by omega : H (path X ω) (f n) n ≤ n)
    rw [← le_div_iff₀ hnp] at a1
    have a3 := (div_le_one hnp).2 a2
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ ¬ Summable fun j => Real.exp (-(c * blockMin f j)) := by
      simpa using h
    obtain ⟨x, h0, h1, hx⟩ : ∃ x, 0 < x ∧ x < 1 ∧ ¬ CoverageTest f x := by
      by_cases hf : ∀ᶠ n in atTop, 1 ≤ f n
      · obtain ⟨x, h0, h1, hx⟩ := blocks_bad hc hc' hf
        exact ⟨x, h0, h1, fun ht => by rw [CoverageTest, ← ser_eq_succ, hx] at ht; exact ht.2.ne rfl⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, fun ht => hf ht.1⟩
    exact (hfail x h0 h1 hx).mono fun ω hω => iff_of_false hω h

/-- **The one-time estimate, display (7).** Uniformly for `x` in a compact part of `(0, 1)`, the
probability of a strict failure at rank `k` and time `n` is comparable to `w_k(x)` whenever
`n ≥ K k⁴`. -/
theorem one_time (hX : IsFairWalk P X) {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ c > 0, ∃ C > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, K * k ^ 4 ≤ n →
      c * w x k ≤ P.real {ω | x * n < R (path X ω) k n} ∧
        P.real {ω | x * n < R (path X ω) k n} ≤ C * w x k := by
  obtain ⟨C, hC, K, hK, hup⟩ := one_upper h0 h01 h1
  obtain ⟨c, hc, K', hK', hlow⟩ := one_lower h0 h01 h1
  refine ⟨c, hc, C, hC, max K K', hK.trans (le_max_left _ _), fun x hx k hk n hn => ?_⟩
  have e : P.real {ω | x * n < R (path X ω) k n} = W.real (Ev k n (x * n)) := by
    rw [measureReal_def, measureReal_def, ← hX.map_eq, Measure.map_apply hX.measurable_path (meas_Ev _ _ _)]
    congr 2; ext ω; exact mem_Ev.symm
  have hw := w_pos x hk
  rw [e]
  constructor
  · rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hlow x hx k hk n (le_trans (by gcongr; exact le_max_right _ _) hn)
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hup x hx k hk n (le_trans (by gcongr; exact le_max_left _ _) hn))

end ExcursionCoverage

/-! ### Two checks on the definitions -/

namespace ExcursionCoverage

/-- `B(β) = 1` has exactly one positive root. -/
theorem existsUnique_B_eq_one : ∃! β : ℝ, 0 < β ∧ B β = 1 := by
  obtain ⟨β, ⟨h0, h1, -⟩, -⟩ := exists_beta
  refine ⟨β, ⟨h0, h1⟩, ?_⟩
  rintro β' ⟨h2, h3⟩
  rcases lt_trichotomy β β' with h | h | h
  · have := B_lt h0.le h; linarith
  · exact h.symm
  · have := B_lt h2.le h; linarith

/-- The coordinates under the product of fair signs form a fair walk, so the hypothesis of the
theorems is satisfiable. -/
theorem isFairWalk_W : IsFairWalk W (fun i (y : ℕ → ℤ) => y i) := by
  have hm : ∀ i : ℕ, Measurable fun y : ℕ → ℤ => y i := fun i => measurable_pi_apply i
  have he : ∀ i, W.map (fun y : ℕ → ℤ => y i) = coin := fun i => by
    unfold W; exact Measure.infinitePi_map_eval _ i
  have hs : ∀ (i : ℕ) (a : ℤ), W {y | y i = a} = coin {a} := fun i a => by
    rw [← he i, Measure.map_apply (hm i) (measurableSet_singleton a)]; rfl
  refine ⟨hm, ?_, fun i => ?_, fun i => ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_
    simp only [he]; exact Measure.map_id
  · rw [hs, coin_singleton]; simp
  · rw [hs, coin_singleton]; simp

end ExcursionCoverage
