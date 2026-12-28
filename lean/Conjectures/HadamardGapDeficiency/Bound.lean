import Conjectures.HadamardGapDeficiency.Recursion

/-!
# The bound for finite sums

Section 3 of the written proof. For every record `m` the Poisson mean of `log⁺ (√T_m / |F|)` at the
height `1 / n_m` is bounded by a constant that depends only on the ratio `q`. As the sum is finite,
the recursion (6) is a downward induction on the record.
-/

open MeasureTheory Real Complex Filter Topology Finset
open scoped ENNReal

namespace HadamardGapDeficiency

variable {q : ℝ} {n : ℕ → ℕ} {c : ℕ → ℂ} {N : ℕ}

lemma W_scale (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) {s s' a : ℝ} (hs : 0 ≤ s) (ha : 1 ≤ a)
    (h : s ≤ a * s') (y u : ℝ) :
    W A c n N s y u ≤ ENNReal.ofReal (Real.log a) + W A c n N s' y u := by
  unfold W
  have e : ENNReal.ofReal (Real.log a) + ∫⁻ x, ENNReal.ofReal
      (log⁺ (s' * ‖Fv A c n N 0 (u + y * x)‖⁻¹)) ∂P = ∫⁻ x, (ENNReal.ofReal (Real.log a)
        + ENNReal.ofReal (log⁺ (s' * ‖Fv A c n N 0 (u + y * x)‖⁻¹))) ∂P := by
    rw [lintegral_add_left measurable_const]; simp
  rw [e]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_add (Real.log_nonneg ha) Real.posLog_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ log⁺ (a * (s' * ‖Fv A c n N 0 (u + y * x)‖⁻¹)) := by
        refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) ?_
        rw [← mul_assoc]; gcongr
    _ ≤ _ := Real.posLog_mul.trans_eq (by
        rw [Real.posLog_eq_log (x := a) (by rwa [abs_of_pos (by linarith)])])

/-- The mean value at one height is the average of the mean values at a lower height. -/
lemma W_semigroup (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (s : ℝ) {y y' : ℝ} (hy' : 0 ≤ y')
    (h : y' ≤ y) (u : ℝ) : W A c n N s y u = ∫⁻ x, W A c n N s y' (u + (y - y') * x) ∂P := by
  have hm : Measurable fun x => ENNReal.ofReal (log⁺ (s * ‖Fv A c n N 0 (u + x)‖⁻¹)) :=
    (measurable_logF A c n N s).comp (by fun_prop)
  have := semigroup (sub_nonneg.2 h) hy' hm
  simp only [sub_add_cancel] at this
  unfold W
  rw [this]
  simp only [add_assoc]

/-- Every index is dominated by an earlier or equal record. -/
lemma exists_rec (c : ℕ → ℂ) (n : ℕ → ℕ) (N k : ℕ) :
    ∃ j ≤ k, Rec c n N j ∧ T c N k * n k ≤ T c N j * n j := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (k + 1)) (fun i => T c N i * n i) ⟨0, by simp⟩
  have hj' : j ≤ k := by have := mem_range.1 hj; omega
  exact ⟨j, hj', fun i hi => hmax i (mem_range.2 (by omega)), hmax k (by simp)⟩

/-- The bound (6) of the written proof with its consequence, for a finite sum. -/
lemma recursion (hq : 1 < q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ),
    Gap q n → (∀ k ≥ N, c k = 0) → ∀ m, Rec c n N m → ∀ u,
    W A c n N √(T c N m) (n m : ℝ)⁻¹ u ≤ ENNReal.ofReal B := by
  obtain ⟨c₁, c₀, hc₁, hc₁1, hc₀, hc₀1, h4⟩ := lemma_four hq
  obtain ⟨C₂, hC₂, h2⟩ := lemma_two hq 0 hc₁ hc₁1
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt 2 hq
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hp)
  set δ₀ : ℝ := √(1 / (2 * p)) with hδ₀
  have hδ₀0 : 0 < δ₀ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨C₃, hC₃, h3⟩ := lemma_three hq hδ₀0
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set B : ℝ := (Real.log 3 + C₂ + (Real.log 2 + C₃)) / c₀ with hB
  have hB0 : 0 ≤ B := by positivity
  have hBc : B * c₀ = Real.log 3 + C₂ + (Real.log 2 + C₃) := by rw [hB]; field_simp
  refine ⟨B, hB0, fun n c N A H hc => ?_⟩
  intro m
  induction hd : N - m using Nat.strong_induction_on generalizing m with
  | _ d ih =>
  intro hm u
  rcases (T_nonneg c N m).eq_or_lt with hT | hT
  · simp [W, ← hT]
  have hmN : m < N := by
    by_contra hcon; rw [T_eq_zero (by omega)] at hT; exact lt_irrefl _ hT
  -- the last record with more than half of the energy
  classical
  set R := (Ico m N).filter fun r => Rec c n N r ∧ T c N m / 2 < T c N r
  have hmR : m ∈ R := mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hmN⟩, hm, by linarith⟩
  obtain ⟨r, hrR, hrmax⟩ := exists_max_image R id ⟨m, hmR⟩
  obtain ⟨hr1, hr, hrT⟩ := mem_filter.1 hrR
  obtain ⟨hmr, hrN⟩ := mem_Ico.1 hr1
  have hhalf : ∀ k > r, Rec c n N k → T c N k ≤ T c N m / 2 := by
    intro k hk hkr
    by_contra hcon
    push Not at hcon
    have hkN : k < N := by
      by_contra h
      rw [T_eq_zero (k := k) (by omega)] at hcon; linarith
    have := hrmax k (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hkN⟩, hkr, hcon⟩)
    simp only [id] at this; omega
  have hinv : ∀ {a b : ℕ}, a ≤ b → (n b : ℝ)⁻¹ ≤ (n a : ℝ)⁻¹ := fun {a b} hab =>
    inv_anti₀ (H.cpos a) (by exact_mod_cast H.strictMono.monotone hab)
  by_cases hcase : ∃ k, r < k ∧ Rec c n N k ∧ T c N m / 8 ≤ T c N k
  · -- Case 1
    obtain ⟨m', hrm', hm', hT8⟩ := hcase
    have hT' : 0 < T c N m' := by linarith
    have hmN' : m' < N := by
      by_contra h; rw [T_eq_zero (by omega)] at hT'; exact lt_irrefl _ hT'
    have hT2 := hhalf m' hrm' hm'
    set s := √(T c N m)
    set s' := √(T c N m')
    have hss : s ≤ 3 * s' := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hT'.le]; linarith
    have hss' : s' ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hE := h4 n c N A m m' u H hc hm hT (by omega) hmN'.le hT2
    set y' := (n m' : ℝ)⁻¹
    set E := {x | c₁ * s ≤ ‖Fv A c n N y' (u + ((n m : ℝ)⁻¹ - y') * x)‖}
    have hEm : MeasurableSet E := by
      have := (continuous_Fv A c n N y').measurable
      exact measurableSet_le measurable_const (by fun_prop)
    have hpt : ∀ x, W A c n N s y' (u + ((n m : ℝ)⁻¹ - y') * x)
        ≤ ENNReal.ofReal (Real.log 3 + C₂) + Eᶜ.indicator (fun _ => ENNReal.ofReal B) x := by
      intro x
      refine (W_scale A c n N (Real.sqrt_nonneg _) (by norm_num) hss y' _).trans ?_
      by_cases hx : x ∈ E
      · have := h2 n c N A m' (u + ((n m : ℝ)⁻¹ - y') * x) 0 H hc hm' hT' (by simp) (by
          rw [mul_zero, add_zero]
          exact le_trans (by gcongr) (show c₁ * s ≤ _ from hx))
        rw [Set.indicator_of_notMem (by simpa using hx), add_zero, ENNReal.ofReal_add hl3 hC₂]
        gcongr
      · rw [Set.indicator_of_mem (by simpa using hx)]
        gcongr
        · linarith
        · exact ih (N - m') (by omega) m' rfl hm' _
    have hPc : P Eᶜ ≤ ENNReal.ofReal (1 - c₀) := by
      rw [← ofReal_measureReal, probReal_compl_eq_one_sub hEm]
      apply ENNReal.ofReal_le_ofReal; linarith
    rw [W_semigroup A c n N s (y' := y') (by positivity) (hinv (by omega)) u]
    calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.log 3 + C₂)
            + Eᶜ.indicator (fun _ => ENNReal.ofReal B) x) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.log 3 + C₂) + ENNReal.ofReal B * P Eᶜ := by
          rw [lintegral_add_left measurable_const, lintegral_indicator_const hEm.compl]; simp
      _ ≤ ENNReal.ofReal (Real.log 3 + C₂) + ENNReal.ofReal B * ENNReal.ofReal (1 - c₀) := by
          gcongr
      _ = ENNReal.ofReal (Real.log 3 + C₂ + B * (1 - c₀)) := by
          rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg hB0 (by linarith))]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have : B * (1 - c₀) = B - B * c₀ := by ring
          rw [this, hBc]; linarith
  · -- Case 2
    push Not at hcase
    have hTr : 0 < T c N r := by linarith
    have hr0 := H.cpos r
    -- (7) of the written proof
    have hex : ∃ k, 2 * (n r : ℝ) < n k ∧ r < k ∧ k ≤ r + p := by
      refine ⟨r + p, ?_, by omega, le_rfl⟩
      have := H.lac.pow_gap p r
      exact lt_of_lt_of_le (by gcongr) this
    obtain ⟨k₁, ⟨hk1, hrk, hkp⟩, hkmin⟩ : ∃ k, (2 * (n r : ℝ) < n k ∧ r < k ∧ k ≤ r + p) ∧
        ∀ j < k, ¬ (2 * (n r : ℝ) < n j ∧ r < j ∧ j ≤ r + p) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hTk : T c N k₁ ≤ T c N r / 2 := by
      obtain ⟨j, hj, hjr, hjT⟩ := exists_rec c n N k₁
      rcases le_or_gt j r with h | h
      · have h5 := hjT.trans (hr j h)
        have h6 : T c N k₁ * (2 * n r) ≤ T c N k₁ * n k₁ :=
          mul_le_mul_of_nonneg_left hk1.le (T_nonneg _ _ _)
        have h7 : T c N k₁ * 2 * n r ≤ T c N r * n r := by linarith
        have := le_of_mul_le_mul_right h7 hr0
        linarith
      · have h5 := hcase j h hjr
        have h6 := T_anti c N hj
        linarith
    have hfind : ∃ k, r ≤ k ∧ k < N ∧ (n k : ℝ) ≤ 2 * n r ∧ δ₀ * √(T c N r) ≤ ‖c k‖ := by
      by_contra hcon
      push Not at hcon
      have hsum : T c N r ≤ ∑ k ∈ Ico r k₁, ‖c k‖ ^ 2 + T c N k₁ := by
        rcases le_or_gt k₁ N with h | h
        · exact (T_sub hrk.le h).le
        · rw [T_eq_zero h.le, add_zero]
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h.le)
            fun _ _ _ => by positivity
      have hterm : ∀ k ∈ Ico r k₁, ‖c k‖ ^ 2 < 1 / (2 * p) * T c N r := by
        intro k hk
        obtain ⟨hk1', hk2⟩ := mem_Ico.1 hk
        rcases lt_or_ge k N with h | h
        · have h5 : (n k : ℝ) ≤ 2 * n r := by
            rcases hk1'.eq_or_lt with h6 | h6
            · rw [← h6]; linarith
            · have := hkmin k hk2
              by_contra h7
              exact this ⟨not_le.1 h7, h6, by omega⟩
          have h6 := hcon k hk1' h h5
          calc ‖c k‖ ^ 2 < (δ₀ * √(T c N r)) ^ 2 := by gcongr
            _ = _ := by rw [mul_pow, hδ₀, Real.sq_sqrt (by positivity), Real.sq_sqrt hTr.le]
        · rw [hc k h, norm_zero, zero_pow two_ne_zero]; positivity
      have h8 := sum_lt_sum_of_nonempty (nonempty_Ico.2 hrk) hterm
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h8
      have h9 : ((k₁ - r : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : k₁ - r ≤ p)
      have h10 : ((k₁ - r : ℕ) : ℝ) * (1 / (2 * p) * T c N r) ≤ T c N r / 2 := by
        calc _ ≤ (p : ℝ) * (1 / (2 * p) * T c N r) := by gcongr
          _ = _ := by field_simp
      linarith
    obtain ⟨k, hk1', hkN, hk2, hck⟩ := hfind
    have hss : √(T c N m) ≤ 2 * √(T c N r) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hTr.le]; linarith
    rw [W_semigroup A c n N _ (y' := (n r : ℝ)⁻¹) (by positivity) (hinv hmr) u]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.log 2 + C₃) ∂P := by
          refine lintegral_mono fun x => ?_
          refine (W_scale A c n N (Real.sqrt_nonneg _) (by norm_num) hss _ _).trans ?_
          rw [ENNReal.ofReal_add hl2 hC₃]
          gcongr
          exact h3 n c N A r k _ H hc hr hTr hk1' hkN hk2 hck
      _ = ENNReal.ofReal (Real.log 2 + C₃) := by simp
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have : B * c₀ ≤ B := mul_le_of_le_one_right hB0 hc₀1
          linarith

/-- The integral over a period of a finite sum. -/
lemma finite_bound (hq : 1 < q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ),
    Gap q n → (∀ k ≥ N, c k = 0) →
    ∫⁻ θ in Set.Ioc 0 (2 * π), ENNReal.ofReal (log⁺ (√(T c N 0) * ‖Fv A c n N 0 θ‖⁻¹))
      ≤ ENNReal.ofReal (2 * π * B) := by
  obtain ⟨B, hB, h⟩ := recursion hq
  refine ⟨B, hB, fun n c N A H hc => ?_⟩
  have hrec : Rec c n N 0 := fun k hk => by rw [Nat.le_zero.1 hk]
  set φ : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (log⁺ (√(T c N 0) * ‖Fv A c n N 0 θ‖⁻¹))
  have hφ : Measurable φ := measurable_logF A c n N _
  have hper : Function.Periodic φ (2 * π) := by
    intro θ
    simp only [φ, Fv]
    rw [pt_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  have h1 : ∀ v, ∫⁻ θ in Set.Ioc 0 (2 * π), φ (θ + v) = ∫⁻ θ in Set.Ioc 0 (2 * π), φ θ := by
    intro v
    have hT : 0 < 2 * π := by positivity
    have e := (isAddFundamentalDomain_Ioc hT v).setLIntegral_eq
      (isAddFundamentalDomain_Ioc hT 0) φ (fun g x => by
        obtain ⟨g, k, rfl⟩ := g
        change φ (k • (2 * π) + x) = φ x
        rw [add_comm]; exact hper.zsmul k x)
    rw [zero_add] at e
    rw [← e, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Set.Ioc v (v + 2 * π)).indicator φ) v]
    refine lintegral_congr fun θ => ?_
    simp only [Set.indicator, Set.mem_Ioc]
    congr 1
    refine propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  calc _ = ∫⁻ x, (∫⁻ θ in Set.Ioc 0 (2 * π), φ (θ + (n 0 : ℝ)⁻¹ * x)) ∂P := by
        simp only [h1]; simp [φ]
    _ = ∫⁻ θ in Set.Ioc 0 (2 * π), ∫⁻ x, φ (θ + (n 0 : ℝ)⁻¹ * x) ∂P := by
        apply lintegral_lintegral_swap (f := fun x θ => φ (θ + (n 0 : ℝ)⁻¹ * x))
        exact (hφ.comp (g := φ) (f := fun p : ℝ × ℝ => p.2 + (n 0 : ℝ)⁻¹ * p.1)
          (by fun_prop)).aemeasurable
    _ ≤ ∫⁻ _ in Set.Ioc 0 (2 * π), ENNReal.ofReal B :=
        lintegral_mono fun θ => h n c N A H hc 0 hrec θ
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]

end HadamardGapDeficiency
