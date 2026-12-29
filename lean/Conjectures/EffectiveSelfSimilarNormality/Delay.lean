import Conjectures.EffectiveSelfSimilarNormality.WalkScale
import Conjectures.EffectiveSelfSimilarNormality.Lattice
import Conjectures.EffectiveSelfSimilarNormality.Rate
import Mathlib.NumberTheory.Real.Irrational

/-!
# The choice of the delay

For large `N` one of the three estimates applies. This chooses a delay `K N` and a number of letters
`L N`.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {μ : Measure ℝ} {m : ℕ} {p r t : Fin m → ℝ}

/-- A non-atomic self-similar law has two maps with different fixed points. -/
lemma exists_fixed_ne (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] :
    ∃ i j, (1 - r j) * t i ≠ (1 - r i) * t j := by
  by_contra hc
  push Not at hc
  obtain ⟨ω, ω', hne⟩ := exists_pt_ne h
  have h1r : ∀ i, 1 - r i ≠ 0 := fun i => by
    have := (abs_lt.1 (h.ratio_lt i)).2; exact (by linarith : 0 < 1 - r i).ne'
  set x₀ := t (ω 0) / (1 - r (ω 0)) with hx₀
  have ht : ∀ i, t i = (1 - r i) * x₀ := fun i => by
    rw [hx₀, ← mul_div_assoc, eq_div_iff (h1r _), mul_comm]; exact hc i (ω 0)
  obtain ⟨c, D, hc0, hc1, hD0, hcs, -, hD⟩ := exists_code_bounds h.contracting t
  have key : ∀ ω : Code m, pt r t ω = x₀ := by
    intro ω
    have h1 : ∀ n, |pt r t ω - x₀| ≤ c ^ n * (D + |x₀|) := by
      intro n
      have h2 : PisotRajchmanNormality.trans r t ω n = x₀ - scale r ω n * x₀ := by
        induction n with
        | zero => simp [PisotRajchmanNormality.trans, scale]
        | succ n ih =>
          have e1 : PisotRajchmanNormality.trans r t ω (n + 1)
              = PisotRajchmanNormality.trans r t ω n + scale r ω n * t (ω n) := sum_range_succ _ _
          have e2 : scale r ω (n + 1) = scale r ω n * r (ω n) := prod_range_succ _ _
          rw [e1, e2, ih, ht]; ring
      have h3 := pt_eq (t := t) h.contracting ω n
      rw [h2] at h3
      have h4 : pt r t ω - x₀ = scale r ω n * ((pt r t fun i => ω (n + i)) - x₀) := by
        rw [h3]; ring
      rw [h4, abs_mul]
      exact mul_le_mul (hcs ω n) ((abs_sub _ _).trans (by gcongr; exact hD _)) (abs_nonneg _)
        (pow_nonneg hc0.le n)
    have h2 : Tendsto (fun n : ℕ => c ^ n * (D + |x₀|)) atTop (𝓝 (0 * (D + |x₀|))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const _
    rw [zero_mul] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' h2 h1))
  exact hne (by rw [key, key])

/-- The frequencies in the lattice case. -/
lemma perio_lattice_le {b : ℝ} (hb : 1 < b) (A : ℕ) {T u η lo hi : ℝ} (hT : 0 < T)
    (hη : ∀ ξ, lo ≤ |ξ| → |ξ| ≤ hi → ‖ft μ ξ‖ ≤ η) (hη1 : η ≤ 1) (h1 : lo ≤ T * b ^ (-(A : ℝ)))
    (h2 : T ≤ hi) : perio μ b A T u ≤ A * η := by
  have hb0 : 0 < b := by linarith
  unfold perio
  calc _ ≤ ∑ _i ∈ range A, η := by
        refine sum_le_sum fun i hi' => ?_
        have hiA : (i : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.1 hi'
        have h3 : (0 : ℝ) ≤ Int.fract u + i := by have := Int.fract_nonneg u; positivity
        have h4 : Int.fract u + i ≤ A := by linarith [(Int.fract_lt_one u).le]
        have h5 : 0 < T * b ^ (-(Int.fract u + i)) := by positivity
        have h6 := hη (T * b ^ (-(Int.fract u + i))) (by
          rw [abs_of_pos h5]
          refine h1.trans ?_
          gcongr
          exact hb.le) (by
          rw [abs_of_pos h5]
          refine le_trans ?_ h2
          exact mul_le_of_le_one_right hT.le (Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)))
        have h7 : 0 ≤ η := (norm_nonneg _).trans h6
        calc _ ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
          _ ≤ η := by rw [sq]; exact mul_le_of_le_one_left h7 hη1
    _ = _ := by simp

/-- **The delay.** The numbers `a` are `-log_B |r i|` and at least one is irrational. For small `c₀`
there are delays `K N ≤ 2 N ^ (1/4)` and lengths `L N ≤ 2 N ^ (1/2)`, depending only on `N`, such that
the mean of the periodic majorant after `L N` further letters is at most a constant multiple of
`Q ^ (-σ/3)`, where `Q` is the rate function. -/
theorem exists_delay (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hirr : ∃ i, Irrational (lens B r i)) {M : ℕ} {p' l : Fin M → ℝ} (hp' : Weights p')
    {c : Fin M → Fin m → ℕ} (ht : Table l (lens B r) c) (A : ℕ) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∃ K L : ℕ → ℕ,
      (∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) ∧ 1 ≤ L N ∧
        (L N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) ∧
      ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ u β : ℝ, C₀⁻¹ ≤ β →
        β ≤ C₀ * (rate c₀ σ B (lens B r) N : ℝ) ^ (1 / 2 : ℝ) →
        ∫ ω, perio μ B A (β * (B : ℝ) ^ K N) (u + len l ω (L N)) ∂codeLaw p'
          ≤ C * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 3)) := by
  classical
  have hP := h.prob
  have hP' := hp'.isProbabilityMeasure_code
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  obtain ⟨i₀, j₀, hfix⟩ := exists_fixed_ne h
  obtain ⟨cl, Cl, hcl, hCl, H₀, hlat⟩ := lattice_decay h hfix hB2 hB
  obtain ⟨-, D₀, -, -, -, -, -, hD₀⟩ := exists_code_bounds h.contracting t
  have hD : ∀ᵐ u ∂μ, |u| ≤ D₀ := by
    rw [← h.map_pt, ae_map_iff (measurable_pt r t).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact ae_of_all _ hD₀
  set a := lens B r with ha
  refine ⟨1 / (2 * Cl), by positivity, fun c₀ hc₀ hc₁ => ?_⟩
  set Q := rate c₀ σ B a with hQ
  -- the three cases
  let T1 : ℕ → ℕ → ℕ → Prop := fun N K L =>
    (∀ h : ℕ, 1 ≤ h → h ≤ Q N → ∃ i, (N : ℝ) ^ (-(1 / 16) : ℝ) < nrm (h * a i)) ∧
      K = ⌈Real.logb B ((Q N : ℝ) ^ (1 / 3 : ℝ))⌉₊ ∧ L = ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊
  let T2 : ℕ → ℕ → ℕ → Prop := fun N K L => ∃ (q : ℕ) (P : Fin m → ℤ) (d : ℝ),
    1 ≤ q ∧ q ≤ Q N ∧ 0 < d ∧ d ≤ (N : ℝ) ^ (-(1 / 16) : ℝ) ∧ (∀ i, |a i - P i / q| ≤ d) ∧
      (∃ i, |a i - P i / q| = d) ∧ (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) ≤ d ∧
      K = ⌈Real.logb B (1 / d)⌉₊ ∧ L = ⌈(N : ℝ) ^ (1 / 16 : ℝ)⌉₊
  let T3 : ℕ → ℕ → ℕ → Prop := fun N K L =>
    qStar B a N ≤ Q N ∧ K = ⌈3 / 2 * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ ∧ L = 1
  have hcases : ∀ N, ∃ K L, 1 ≤ N → T1 N K L ∨ T2 N K L ∨ T3 N K L := by
    intro N
    by_cases hN1 : 1 ≤ N
    swap
    · exact ⟨0, 0, fun h => absurd h hN1⟩
    by_cases h3 : qStar B a N ≤ Q N
    · exact ⟨_, _, fun _ => Or.inr (Or.inr ⟨h3, rfl, rfl⟩)⟩
    by_cases h1 : ∀ h : ℕ, 1 ≤ h → h ≤ Q N → ∃ i, (N : ℝ) ^ (-(1 / 16) : ℝ) < nrm (h * a i)
    · exact ⟨_, _, fun _ => Or.inl ⟨h1, rfl, rfl⟩⟩
    push Not at h1 h3
    obtain ⟨q, hq1, hqQ, hq⟩ := h1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    let P : Fin m → ℤ := fun i => round (q * a i)
    have he : ∀ i, |a i - P i / q| = nrm (q * a i) / q := fun i => by
      have h4 : a i - P i / q = (q * a i - round (q * a i)) / q := by
        simp only [P]; field_simp
      rw [h4, abs_div, abs_of_pos hq0, nrm]
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |a i - P i / q|) ⟨i₀, mem_univ i₀⟩
    obtain ⟨i', hi'⟩ := exists_of_lt_qStar hq1 (hqQ.trans_lt h3)
    have hlow : (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) ≤ |a i - P i / q| := by
      refine le_trans ?_ (hi i' (mem_univ _))
      rw [he, le_div_iff₀ hq0, mul_comm]; exact hi'
    refine ⟨_, _, fun _ => Or.inr (Or.inl ⟨q, P, |a i - P i / q|, hq1, hqQ,
      lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hlow, ?_, fun k => hi k (mem_univ k), ⟨i, rfl⟩,
      hlow, rfl, rfl⟩)⟩
    rw [he]
    exact (div_le_self (nrm_nonneg _) hq1').trans (hq i)
  choose K L hKL using hcases
  have hQle := eventually_rate_le c₀ hσ0 B a
  have hQ2 : ∀ᶠ N in atTop, 2 ≤ Q N := (tendsto_rate hc₀ σ B a).eventually_ge_atTop 2
  have hceil : ∀ {x : ℝ}, 1 ≤ x → (⌈x⌉₊ : ℝ) ≤ 2 * x := fun {x} hx => by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  refine ⟨K, L, ?_, fun C₀ hC₀ => ?_⟩
  · -- the sizes
    have hlogN : ∀ᶠ N : ℕ in atTop, Real.logb B N ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        tendsto_natCast_atTop_atTop).bound hlB
      filter_upwards [h1, eventually_ge_atTop 1] with N h1 hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      simp only [Function.comp] at h1
      rw [Real.norm_of_nonneg (Real.log_nonneg hN1), Real.norm_of_nonneg (by positivity)] at h1
      rw [Real.logb, div_le_iff₀ hlB]; linarith
    filter_upwards [hQle, hQ2, hlogN, eventually_ge_atTop 1,
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 20) 2] with N h1 h2 h3 hN h5
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hr1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ (N : ℝ) ^ s := fun s hs => Real.one_le_rpow hN1 hs
    have hQ1 : (1 : ℝ) ≤ Q N := by exact_mod_cast (by omega : 1 ≤ Q N)
    rcases hKL N hN with ⟨-, hK, hL⟩ | ⟨q, P, d, -, -, hd0, -, -, -, hdlow, hK, hL⟩ | ⟨-, hK, hL⟩
    · refine ⟨?_, by rw [hL]; exact Nat.one_le_ceil_iff.2 (by positivity), by
        rw [hL]; exact hceil (hr1 _ (by norm_num))⟩
      rw [hK]
      have h6 : Real.logb B ((Q N : ℝ) ^ (1 / 3 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        refine le_trans (Real.logb_le_logb_of_le hB1 (by positivity) ?_) h3
        calc (Q N : ℝ) ^ (1 / 3 : ℝ) ≤ Q N := Real.rpow_le_self_of_one_le hQ1 (by norm_num)
          _ ≤ (N : ℝ) ^ (σ / 1000) := h1
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = N := Real.rpow_one _
      calc _ ≤ (⌈(N : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono h6
        _ ≤ _ := hceil (hr1 _ (by norm_num))
    · refine ⟨?_, by rw [hL]; exact Nat.one_le_ceil_iff.2 (by positivity), by
        rw [hL]
        refine (hceil (hr1 _ (by norm_num))).trans ?_
        gcongr 2 * ?_
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)⟩
      rw [hK]
      have h6 : Real.logb B (1 / d) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.logb_le_iff_le_rpow hB1 (by positivity), one_div]
        rw [Real.rpow_neg hB0.le] at hdlow
        exact inv_le_of_inv_le₀ (by positivity) hdlow
      calc _ ≤ (⌈(N : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono h6
        _ ≤ _ := hceil (hr1 _ (by norm_num))
    · refine ⟨?_, by rw [hL], by rw [hL]; have := hr1 (1 / 2) (by norm_num); push_cast; linarith⟩
      rw [hK]
      refine (hceil (by linarith [hr1 (1 / 5) (by norm_num)])).trans ?_
      have h6 : (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      rw [h6]
      have h7 : 0 < (N : ℝ) ^ (1 / 5 : ℝ) := by positivity
      nlinarith
  · -- the means
    obtain ⟨C₁, hC₁0, hC₁⟩ := walk_lemma_one hσ0 hσ1 hμ hD hp' ht hB1 A hC₀
    obtain ⟨C₂, hC₂0, hC₂⟩ := walk_lemma_two hσ0 hσ1 hμ hD hp' ht hB1 A hC₀
    refine ⟨C₁ + C₂ + A, by positivity, ?_⟩
    -- the lattice case
    have hC₀0 : 0 < C₀ := by linarith
    have hlatdec : ∀ᶠ N : ℕ in atTop,
        Cl * Real.exp (-(cl * (Real.log N) ^ (-(1 / 2) : ℝ) * (1 / 5 * Real.log N)))
          * (c₀ * Real.log (Real.log N) + 1) ≤ 1 := by
      have h1 : Tendsto (fun x : ℝ => Cl * (c₀ + 1) * (x ^ (1 : ℝ) * Real.exp (-(cl / 5) * x ^ (1 / 2 : ℝ))))
          atTop (𝓝 0) := by
        have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (cl / 5) (by positivity)).comp
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        have h3 := h2.const_mul (Cl * (c₀ + 1))
        rw [mul_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with x hx
        simp only [Function.comp]
        rw [← Real.rpow_mul hx]; norm_num
      have h4 := (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (ge_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [h4, eventually_ge_atTop 3] with N h4 hN
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      have hl1 : 1 ≤ Real.log N := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact Real.exp_one_lt_three.le.trans hN3
      refine le_trans ?_ h4
      simp only [Function.comp]
      set x := Real.log N
      have hx0 : 0 < x := by linarith
      have e1 : cl * x ^ (-(1 / 2) : ℝ) * (1 / 5 * x) = cl / 5 * x ^ (1 / 2 : ℝ) := by
        have : x ^ (1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) * x := by
          conv_rhs => rw [← Real.rpow_one x, ← Real.rpow_mul hx0.le]
          rw [← Real.rpow_add hx0]; norm_num
        rw [this]; ring
      rw [e1, Real.rpow_one, neg_mul]
      have e2 : c₀ * Real.log x + 1 ≤ (c₀ + 1) * x := by
        have := Real.log_le_self hx0.le
        nlinarith
      calc _ ≤ Cl * Real.exp (-(cl / 5 * x ^ (1 / 2 : ℝ))) * ((c₀ + 1) * x) := by gcongr
        _ = _ := by ring
    obtain ⟨i₁, hi₁⟩ := hirr
    have hnrm : 0 < nrm (a i₁) := by
      refine lt_of_le_of_ne (nrm_nonneg _) fun h0 => ?_
      refine hi₁ ⟨round (a i₁), ?_⟩
      have := sub_eq_zero.1 (abs_eq_zero.1 h0.symm)
      push_cast; exact this.symm
    have hBsmall : ∀ᶠ N : ℕ in atTop, (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) ≤ nrm (a i₁) := by
      have h1 : Tendsto (fun N : ℕ => (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_atBot_of_base_gt_one _ hB1).comp
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_rpow (by norm_num)))
      exact h1.eventually (ge_mem_nhds hnrm)
    filter_upwards [hC₁, hC₂, hQle, hQ2, hlatdec, hBsmall, eventually_ge_atTop 3,
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 20) 4,
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 5) H₀,
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 5) (2 * (Real.logb B C₀ + A)),
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 5) (4 * (Real.logb B C₀ + 1)),
      eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 5 - 1 / 10) (4 / Real.log B)]
      with N h1 h2 hQN hQ2 hdec hBs hN3 h20 hH₀ hlo hup hup2 u β hβ1 hβ2
    have hN : 1 ≤ N := by omega
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hN0 : (0 : ℝ) < N := by linarith
    have hQ0 : (0 : ℝ) < Q N := by exact_mod_cast (by omega : 0 < Q N)
    have hQ1 : (1 : ℝ) ≤ Q N := by exact_mod_cast (by omega : 1 ≤ Q N)
    have hQs : 0 < (Q N : ℝ) ^ (-(σ / 3)) := by positivity
    rcases hKL N hN with ⟨hT, hK, hL⟩ | ⟨q, P, d, hq1, hqQ, hd0, hdN, hda, hdi, -, hK, hL⟩ |
      ⟨hq, hK, hL⟩
    · rw [hK, hL]
      refine (h1 (Q N) hQ2 hQN hT u β hβ1 hβ2).trans ?_
      gcongr
      linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    · rw [hK, hL]
      refine (h2 (Q N) hQ2 hQN q P d hq1 hqQ hd0 hdN hda hdi u β hβ1 hβ2).trans ?_
      gcongr
      linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    · -- the lattice case
      set H := (N : ℝ) ^ (1 / 5 : ℝ) with hH
      have hH0 : 0 < H := by positivity
      set q := qStar B a N with hqdef
      obtain ⟨hq1, hqa⟩ := qStar_mem hB2 a N
      rw [← hqdef] at hq1 hqa
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have he : ∀ i, |a i - (round (q * a i) : ℝ) / q| = nrm (q * a i) / q := fun i => by
        have h4 : a i - (round (q * a i) : ℝ) / q = (q * a i - round (q * a i)) / q := by field_simp
        rw [h4, abs_div, abs_of_pos hq0, nrm]
      have hle : ∀ i, |a i - (round (q * a i) : ℝ) / q| < (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) :=
        fun i => by rw [he, div_lt_iff₀ hq0]; exact (hqa i).trans_eq (mul_comm _ _)
      have h414 : 4 * H ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h6 : (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 20 : ℝ) * H := by
          rw [hH, ← Real.rpow_add hN0]; norm_num
        rw [h6]; gcongr
      have hQfl : (Q N : ℝ) ≤ c₀ * Real.log (Real.log N) := by
        have h6 := rate_le_of_qStar_le hB2 hq
        rw [hQ, h6]
        refine Nat.floor_le ?_
        by_contra hneg
        have h7 : Q N = 0 := by rw [hQ, h6, Nat.floor_of_nonpos (by linarith)]
        omega
      have hqle : (q : ℝ) ≤ c₀ * Real.log (Real.log N) := le_trans (by exact_mod_cast hq) hQfl
      have hl1 : 1 ≤ Real.log N := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact Real.exp_one_lt_three.le.trans hN3'
      have hll : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hl1
      have hlH : Real.log H = 1 / 5 * Real.log N := by rw [hH, Real.log_rpow hN0]
      set η := Cl * Real.exp (-(cl * (Real.log N) ^ (-(1 / 2) : ℝ) * (1 / 5 * Real.log N))) with hη
      have hη0 : 0 < η := by positivity
      have hηQ : η * Q N ≤ 1 := by
        refine le_trans ?_ hdec
        gcongr
        linarith
      have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_right hη0.le hQ1) hηQ
      have hft : ∀ ξ, (B : ℝ) ^ H ≤ |ξ| → |ξ| ≤ (B : ℝ) ^ (2 * H) → ‖ft μ ξ‖ ≤ η := by
        intro ξ hξ1 hξ2
        refine (hlat H hH₀ q hq1 (fun i => round (q * a i)) (fun i => (hle i).le.trans ?_)
          ⟨i₁, ?_⟩ ξ hξ1 hξ2).trans ?_
        · exact Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
        · rintro ⟨z, hz⟩
          have h6 := hle i₁
          rw [hz] at h6
          push_cast at h6
          rw [mul_div_cancel_left₀ _ hq0.ne'] at h6
          exact absurd ((nrm_le (a i₁) z).trans_lt h6) (not_lt.2 hBs)
        · rw [hη, hlH]
          gcongr
          rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
          have h6 : Cl * q ≤ 1 / 2 * Real.log (Real.log N) := by
            calc Cl * q ≤ Cl * (1 / (2 * Cl) * Real.log (Real.log N)) := by
                  gcongr
                  exact hqle.trans (by gcongr)
              _ = _ := by field_simp
          linarith
      -- the frequencies
      have hβ0 : 0 < β := lt_of_lt_of_le (inv_pos.2 hC₀0) hβ1
      set K' := K N with hK'
      have hK1 : 3 / 2 * H ≤ K' := by rw [hK]; exact Nat.le_ceil _
      have hK2 : (K' : ℝ) ≤ 3 / 2 * H + 1 := by
        rw [hK]; exact (Nat.ceil_lt_add_one (by positivity)).le
      have hBl : ∀ {x : ℝ}, 0 < x → x = (B : ℝ) ^ Real.logb B x := fun hx =>
        (Real.rpow_logb hB0 hB1.ne' hx).symm
      have hlow : (B : ℝ) ^ H ≤ β * (B : ℝ) ^ K' * (B : ℝ) ^ (-(A : ℝ)) := by
        calc (B : ℝ) ^ H ≤ (B : ℝ) ^ (-Real.logb B C₀ + K' + -(A : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
          _ = C₀⁻¹ * (B : ℝ) ^ K' * (B : ℝ) ^ (-(A : ℝ)) := by
              rw [Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_neg hB0.le (Real.logb B C₀),
                ← hBl hC₀0, Real.rpow_natCast]
          _ ≤ _ := by gcongr
      have hhigh : β * (B : ℝ) ^ K' ≤ (B : ℝ) ^ (2 * H) := by
        have h6 : (Q N : ℝ) ^ (1 / 2 : ℝ) ≤ (B : ℝ) ^ (H / 4) := by
          have h7 : (Q N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
            calc _ ≤ (Q N : ℝ) := Real.rpow_le_self_of_one_le hQ1 (by norm_num)
              _ ≤ _ := hQN.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
          refine h7.trans ?_
          have h8 : H = (N : ℝ) ^ (1 / 5 - 1 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
            rw [hH, ← Real.rpow_add hN0]; norm_num
          have h9 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ Real.log B * (H / 4) := by
            rw [h8]
            have h10 : 0 < (N : ℝ) ^ (1 / 10 : ℝ) := by positivity
            calc (N : ℝ) ^ (1 / 10 : ℝ)
                = Real.log B * (4 / Real.log B * (N : ℝ) ^ (1 / 10 : ℝ) / 4) := by field_simp
              _ ≤ _ := by gcongr
          rw [Real.rpow_def_of_pos hB0]
          linarith [Real.add_one_le_exp (Real.log B * (H / 4))]
        calc _ ≤ C₀ * (B : ℝ) ^ (H / 4) * (B : ℝ) ^ K' := by
              gcongr
              exact hβ2.trans (by gcongr)
          _ = (B : ℝ) ^ (Real.logb B C₀ + H / 4 + K') := by
              rw [Real.rpow_add hB0, Real.rpow_add hB0, ← hBl hC₀0, Real.rpow_natCast]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
      have hpt : ∀ v, perio μ B A (β * (B : ℝ) ^ K') v ≤ A * η := fun v =>
        perio_lattice_le hB1 A (by positivity) hft hη1 hlow hhigh
      have hηs : η ≤ (Q N : ℝ) ^ (-(σ / 3)) := by
        calc η ≤ (Q N : ℝ)⁻¹ := by rw [← one_div, le_div_iff₀ hQ0]; exact hηQ
          _ = (Q N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      calc _ ≤ (A : ℝ) * η := by
            refine (integral_mono_of_nonneg (ae_of_all _ fun ω => perio_nonneg _ _ _ _)
              (integrable_const (A * η)) (ae_of_all _ fun ω => hpt _)).trans (by simp)
        _ ≤ A * (Q N : ℝ) ^ (-(σ / 3)) := by gcongr
        _ ≤ _ := by gcongr; linarith

end EffectiveSelfSimilarNormality
