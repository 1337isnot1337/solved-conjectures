import Conjectures.EffectiveSelfSimilarNormality.Delay

/-!
# Averages of the majorant along the walk
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped ENNReal

open scoped Finset

namespace EffectiveSelfSimilarNormality

/-- Borel–Cantelli for finite families whose size grows more slowly than the bounds decay. -/
lemma ae_eventually_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Type*} (E : ℕ → κ → Set Ω) (G : ℕ → Finset κ) {c C s s' : ℝ} (hc : 0 < c) (hs' : 0 < s')
    (hs : s' < s) (hG : ∀ᶠ N : ℕ in atTop, (#(G N) : ℝ) ≤ Real.exp (C * (N : ℝ) ^ s'))
    (hE : ∀ᶠ N : ℕ in atTop, ∀ i ∈ G N,
      P.real (E N i) ≤ Real.exp (C * (N : ℝ) ^ s') * Real.exp (-(c * (N : ℝ) ^ s))) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ i ∈ G N, ω ∉ E N i := by
  have hs0 : 0 < s := hs'.trans hs
  have h1 : ∀ᶠ N : ℕ in atTop, P.real (⋃ i ∈ G N, E N i) ≤ 1 / (N : ℝ) ^ (2 : ℕ) := by
    filter_upwards [hG, hE, eventually_le_rpow (sub_pos.2 hs) (4 * C / c),
      eventually_pow_mul_exp_le 2 (c := c / 2) (by positivity) hs0 one_pos, eventually_ge_atTop 1]
      with N h1 h2 h3 h4 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h5 : 2 * (C * (N : ℝ) ^ s') ≤ c / 2 * (N : ℝ) ^ s := by
      have h6 : (N : ℝ) ^ s = (N : ℝ) ^ (s - s') * (N : ℝ) ^ s' := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      rw [div_le_iff₀ hc] at h3
      have h7 : 0 < (N : ℝ) ^ s' := by positivity
      rw [h6]
      nlinarith
    calc P.real (⋃ i ∈ G N, E N i) ≤ ∑ i ∈ G N, P.real (E N i) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ G N, Real.exp (C * (N : ℝ) ^ s') * Real.exp (-(c * (N : ℝ) ^ s)) :=
          sum_le_sum fun i hi => h2 i hi
      _ = #(G N) * (Real.exp (C * (N : ℝ) ^ s') * Real.exp (-(c * (N : ℝ) ^ s))) := by simp
      _ ≤ Real.exp (C * (N : ℝ) ^ s') * (Real.exp (C * (N : ℝ) ^ s')
          * Real.exp (-(c * (N : ℝ) ^ s))) := by gcongr
      _ = Real.exp (2 * (C * (N : ℝ) ^ s') - c * (N : ℝ) ^ s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(c / 2) * (N : ℝ) ^ s) := by rw [Real.exp_le_exp]; linarith
      _ ≤ _ := by
          rw [le_div_iff₀ (by positivity), mul_comm, ← Real.rpow_natCast]; exact_mod_cast h4
  have h2 : Summable fun N : ℕ => P.real (⋃ i ∈ G N, E N i) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun N : ℕ => 1 / (N : ℝ) ^ 2)
      (Real.summable_one_div_nat_pow.2 (by norm_num)) ?_
    filter_upwards [h1] with N hN
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have h3 : ∑' N : ℕ, P (⋃ i ∈ G N, E N i) ≠ ∞ := by
    have h4 : ∀ N : ℕ, P (⋃ i ∈ G N, E N i)
        = ENNReal.ofReal (P.real (⋃ i ∈ G N, E N i)) := fun N =>
      (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [h4]
    exact h2.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h3] with ω hω
  filter_upwards [hω] with N hN i hi h
  exact hN (Set.mem_iUnion₂.2 ⟨i, hi, h⟩)

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma norm_ft_sub_le {D : ℝ} (hD : ∀ᵐ u ∂μ, |u| ≤ D) (x y : ℝ) :
    ‖ft μ x - ft μ y‖ ≤ 2 * Real.pi * D * |x - y| := by
  have hi : ∀ x : ℝ, Integrable (fun u => ex (x * u)) μ := fun x =>
    Integrable.of_bound (continuous_ex.comp (continuous_const_mul x)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_ex _).le)
  unfold ft
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * D * |x - y|) ?_).trans (by simp)
  filter_upwards [hD] with u hu
  refine (norm_ex_sub_le _ _).trans ?_
  rw [← sub_mul, abs_mul, mul_assoc _ D, mul_comm D]
  gcongr

/-- The majorant is Lipschitz in the amplitude. -/
lemma perio_sub_le {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ᵐ u ∂μ, |u| ≤ D) {b : ℝ} (hb : 1 < b) (A : ℕ)
    (T T' u : ℝ) :
    perio μ b A T u ≤ perio μ b A T' u + A * (4 * Real.pi * D * |T - T'|) := by
  have hb0 : 0 < b := by linarith
  unfold perio
  have h : ∀ i ∈ range A, ‖ft μ (T * b ^ (-(Int.fract u + i)))‖ ^ 2
      ≤ ‖ft μ (T' * b ^ (-(Int.fract u + i)))‖ ^ 2 + 4 * Real.pi * D * |T - T'| := by
    intro i _
    set v := b ^ (-(Int.fract u + i))
    have hv0 : 0 < v := Real.rpow_pos_of_pos hb0 _
    have hv1 : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.le (by
      have := Int.fract_nonneg u
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith)
    have h1 := norm_ft_sub_le hD (T * v) (T' * v)
    have h2 : |T * v - T' * v| ≤ |T - T'| := by
      rw [← sub_mul, abs_mul, abs_of_pos hv0]
      exact mul_le_of_le_one_right (abs_nonneg _) hv1
    have h3 : ‖ft μ (T * v)‖ - ‖ft μ (T' * v)‖ ≤ 2 * Real.pi * D * |T - T'| :=
      (norm_sub_norm_le _ _).trans (h1.trans (by gcongr))
    have h4 := norm_ft_le μ (T * v)
    have h5 := norm_ft_le μ (T' * v)
    have h6 := norm_nonneg (ft μ (T * v))
    have h7 := norm_nonneg (ft μ (T' * v))
    have h8 : 0 ≤ 2 * Real.pi * D * |T - T'| := by positivity
    nlinarith
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_add_distrib]; simp

/-- The deviation bound for one amplitude. -/
lemma measureReal_perio_sum_le {M : ℕ} {p : Fin M → ℝ} (hp : Weights p) (l : Fin M → ℝ) (b : ℝ)
    (A : ℕ) (T : ℝ) {L : ℕ} (hL : 0 < L) {ε c : ℝ} (hc : 0 < c) (hAc : (A : ℝ) ≤ c) (hε0 : 0 ≤ ε)
    (hεc : ε ≤ c) (hmean : ∀ u, ∫ ω, perio μ b A T (u + len l ω L) ∂codeLaw p ≤ ε) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (codeLaw p).real {ω | lam ≤ ∑ j ∈ range J, (perio μ b A T (len l ω (j + L)) - ε)}
      ≤ L * Real.exp (-(lam ^ 2 / (2 * c ^ 2 * (L * (J + L))))) := by
  have hP := hp.isProbabilityMeasure_code
  have hm : ∀ k, Measurable fun ω : Code M => perio μ b A T (len l ω k) := fun k =>
    (measurable_perio A T).comp (measurable_len l k)
  have hb : ∀ v, |perio μ b A T v - ε| ≤ c := fun v => by
    have h1 := perio_nonneg (μ := μ) b A T v
    have h2 := perio_le (μ := μ) b A T v
    rw [abs_le]; constructor <;> linarith
  refine code_azuma hp (σ := fun k _ => k) (ρ := fun k _ => k + L) (fun k => stopping_const _) hL
    (fun k j h ω => h) (X := fun j ω => perio μ b A T (len l ω (j + L)) - ε)
    (fun k ω ω' h => by simp only; rw [len_congr l h]) hc (fun k ω => hb _)
    (fun k H C hH hHm hH0 hHC => ?_) J hlam
  rw [integral_splice hp (stopping_const k)
    (F := fun ω => H ω * (perio μ b A T (len l ω (k + L)) - ε))
    (hHm.mul ((hm (k + L)).sub_const ε)).stronglyMeasurable (C := C * c) fun ω => ?_]
  · refine integral_nonpos fun ω => ?_
    change ∫ ω', _ ∂_ ≤ (0 : ℝ)
    have e1 : ∀ ω' : Code M, H (splice ω k ω') * (perio μ b A T (len l (splice ω k ω') (k + L)) - ε)
        = H ω * (perio μ b A T (len l ω k + len l ω' L) - ε) := by
      intro ω'
      rw [hH.splice ω ω', len_splice_add]
    simp only [e1, integral_const_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (hH0 ω) ?_
    rw [integral_sub ?_ (integrable_const _)]
    · simp only [integral_const, probReal_univ, one_smul]
      linarith [hmean (len l ω k)]
    · refine Integrable.of_bound ((measurable_perio A T).comp
        ((measurable_len l L).const_add _)).aestronglyMeasurable A (ae_of_all _ fun ω' => ?_)
      change ‖perio μ b A T _‖ ≤ _
      rw [Real.norm_of_nonneg (perio_nonneg _ _ _ _)]; exact perio_le _ _ _ _
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH0 _)]
    exact mul_le_mul (hHC _) (hb _) (abs_nonneg _) ((hH0 ω).trans (hHC ω))

end

variable {μ : Measure ℝ} {m : ℕ} {p r t : Fin m → ℝ}

/-- **The average along the walk.** Almost surely, for all large `N` and simultaneously for all
amplitudes `β` between `C₀⁻¹` and `C₀ Q ^ (1/2)`, the majorant with delay `K N` has average at most a
constant multiple of `Q ^ (-σ/3)` along the first `C₁ N` partial sums. -/
theorem exists_averages (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hirr : ∃ i, Irrational (lens B r i)) {M : ℕ} {p' l : Fin M → ℝ} (hp' : Weights p')
    {c : Fin M → Fin m → ℕ} (ht : Table l (lens B r) c) (A : ℕ) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∃ K : ℕ → ℕ,
      (∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∀ C₀ C₁ : ℕ, 1 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂codeLaw p', ∀ᶠ N : ℕ in atTop, ∀ β : ℝ,
        (C₀ : ℝ)⁻¹ ≤ β → β ≤ C₀ * (rate c₀ σ B (lens B r) N : ℝ) ^ (1 / 2 : ℝ) →
        ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω j)
          ≤ C * N * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 3)) := by
  have hP := h.prob
  have hP' := hp'.isProbabilityMeasure_code
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  obtain ⟨-, D, -, -, hD0, -, -, hD'⟩ := exists_code_bounds h.contracting t
  have hD : ∀ᵐ u ∂μ, |u| ≤ D := by
    rw [← h.map_pt, ae_map_iff (measurable_pt r t).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact ae_of_all _ hD'
  obtain ⟨c₁, hc₁, hdel⟩ := exists_delay h hσ0 hσ1 hμ hB2 hB hirr hp' ht A
  refine ⟨c₁, hc₁, fun c₀ hc₀ hc₀₁ => ?_⟩
  obtain ⟨K, L, hKL, hmean⟩ := hdel c₀ hc₀ hc₀₁
  refine ⟨K, hKL.mono fun N hN => hN.1, fun C₀ C₁ hC₀ => ?_⟩
  have hC₀1 : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
  obtain ⟨C, hC0, hC⟩ := hmean (2 * C₀) (by linarith)
  set Q := rate c₀ σ B (lens B r) with hQ
  set cc : ℝ := A + C + 1 with hcc
  have hcc0 : 0 < cc := by positivity
  refine ⟨2 * A + (C₁ * C + 1 + C₁ * (A * (4 * Real.pi * D))), by positivity, ?_⟩
  -- the net of amplitudes and the exceptional sets
  let δ : ℕ → ℝ := fun N => ((N : ℝ) ^ 2 * (B : ℝ) ^ K N)⁻¹
  let ε : ℕ → ℝ := fun N => C * (Q N : ℝ) ^ (-(σ / 3))
  let lam : ℕ → ℝ := fun N => (N : ℝ) ^ (23 / 24 : ℝ)
  let E : ℕ → ℕ → Set (Code M) := fun N i => {ω | ((2 * C₀ : ℝ)⁻¹ ≤ i * δ N ∧
    i * δ N ≤ 2 * C₀ * (Q N : ℝ) ^ (1 / 2 : ℝ)) ∧
      lam N ≤ ∑ j ∈ range (C₁ * N), (perio μ B A (i * δ N * (B : ℝ) ^ K N) (len l ω (j + L N)) - ε N)}
  let G : ℕ → ℕ := fun N => ⌊C₀ * (N : ℝ) ^ (3 : ℕ) * (B : ℝ) ^ K N⌋₊ + 1
  have hQle := eventually_rate_le c₀ hσ0 B (lens B r)
  have hQ1 : ∀ᶠ N in atTop, 1 ≤ Q N := (tendsto_rate hc₀ σ B (lens B r)).eventually_ge_atTop 1
  have hexp4 : ∀ᶠ N : ℕ in atTop, C₀ * (N : ℝ) ^ (3 : ℕ) + 2 * N + 1 ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_pow_mul_exp_le 3 (c := 1) (s := 1 / 4) one_pos (by norm_num)
      (show (0 : ℝ) < 1 / (C₀ + 3) by positivity), eventually_ge_atTop 1] with N h1 hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (N : ℝ) 3
    rw [h3, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _)
      (by positivity), one_mul] at h1
    have h4 : (N : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := le_self_pow₀ hN1 (by norm_num)
    nlinarith
  have hBK : ∀ᶠ N : ℕ in atTop, (B : ℝ) ^ K N ≤ Real.exp (2 * Real.log B * (N : ℝ) ^ (1 / 4 : ℝ)) := by
    filter_upwards [hKL] with N hN
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hN.1 hlB.le
    linarith
  have hae := ae_eventually_family (P := codeLaw p') E (fun N => range (G N)) (c := 1 / (4 * cc ^ 2 * (C₁ + 2)))
    (C := 1 + 2 * Real.log B) (s := 5 / 12) (s' := 1 / 4) (by positivity)
    (by norm_num) (by norm_num) (by
      filter_upwards [hexp4, hBK] with N h1 h2
      have h3 : 0 ≤ C₀ * (N : ℝ) ^ (3 : ℕ) * (B : ℝ) ^ K N := by positivity
      have h4 : (1 : ℝ) ≤ (B : ℝ) ^ K N := one_le_pow₀ hB1.le
      simp only [G, card_range]
      push_cast
      calc _ ≤ C₀ * (N : ℝ) ^ (3 : ℕ) * (B : ℝ) ^ K N + 1 := by gcongr; exact Nat.floor_le h3
        _ ≤ (C₀ * (N : ℝ) ^ (3 : ℕ) + 2 * N + 1) * (B : ℝ) ^ K N := by
            have : (0 : ℝ) ≤ 2 * N * (B : ℝ) ^ K N := by positivity
            linarith
        _ ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (2 * Real.log B * (N : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring) (by
      filter_upwards [hC, hKL, hQ1, hexp4, eventually_ge_atTop 1] with N h1 h2 hQ1 h3 hN i _
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      have hrhs : 0 ≤ Real.exp ((1 + 2 * Real.log B) * (N : ℝ) ^ (1 / 4 : ℝ))
          * Real.exp (-(1 / (4 * cc ^ 2 * (C₁ + 2)) * (N : ℝ) ^ (5 / 12 : ℝ))) := by positivity
      by_cases hi : (2 * C₀ : ℝ)⁻¹ ≤ i * δ N ∧ i * δ N ≤ 2 * C₀ * (Q N : ℝ) ^ (1 / 2 : ℝ)
      swap
      · have : E N i = ∅ := by ext ω; simp only [E, Set.mem_ofPred_eq, hi, false_and]; simp
        rw [this]; simpa using hrhs
      have hεc : ε N ≤ cc := by
        have h4 : (Q N : ℝ) ^ (-(σ / 3)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hQ1) (by linarith)
        have h5 : ε N ≤ C := mul_le_of_le_one_right hC0 h4
        have h6 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
        linarith
      have h4 := measureReal_perio_sum_le (μ := μ) hp' l B A (i * δ N * (B : ℝ) ^ K N) (L := L N)
        (by omega) hcc0 (by rw [hcc]; linarith) (by positivity : 0 ≤ ε N) hεc
        (fun u => h1 u _ hi.1 hi.2) (C₁ * N) (lam := lam N) (by positivity)
      refine (measureReal_mono (fun ω hω => hω.2) (measure_ne_top _ _)).trans (h4.trans ?_)
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ N := Real.rpow_le_self_of_one_le hN1 (by norm_num)
      have hL0 : (0 : ℝ) < L N := by exact_mod_cast (by omega : 0 < L N)
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.exp_pos _).le
      · calc (L N : ℝ) ≤ 2 * N := h2.2.2.trans (by linarith)
          _ ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ)) := by
              have : (0 : ℝ) ≤ C₀ * (N : ℝ) ^ (3 : ℕ) := by positivity
              linarith
          _ ≤ _ := by
              rw [Real.exp_le_exp]
              exact le_mul_of_one_le_left (by positivity) (by linarith)
      · rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        have e1 : (N : ℝ) ^ (5 / 12 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * N) = lam N ^ 2 := by
          simp only [lam]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
          nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
        have e2 : ((L N : ℝ) * ((C₁ * N : ℕ) + L N)) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((C₁ + 2) * N) := by
          push_cast
          gcongr
          · exact h2.2.2
          · linarith [h2.2.2]
        calc _ ≤ 1 / (4 * cc ^ 2 * (C₁ + 2)) * (N : ℝ) ^ (5 / 12 : ℝ)
              * (2 * cc ^ 2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((C₁ + 2) * N))) := by gcongr
          _ = (N : ℝ) ^ (5 / 12 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * N) := by field_simp; norm_num
          _ = _ := e1)
  filter_upwards [hae] with ω hω
  filter_upwards [hω, hKL, hQ1, hQle, eventually_ge_atTop (2 * C₀ + 1)] with N h1 h2 hQ1 hQN hN β hβ1 hβ2
  have hN' : (2 * C₀ + 1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ1' : (1 : ℝ) ≤ Q N := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q N := by linarith
  have hBK1 : (1 : ℝ) ≤ (B : ℝ) ^ K N := one_le_pow₀ hB1.le
  have hδ0 : 0 < δ N := by simp only [δ]; positivity
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hδB : δ N * (B : ℝ) ^ K N = ((N : ℝ) ^ 2)⁻¹ := by simp only [δ]; field_simp
  have hδsmall : δ N ≤ (2 * C₀ : ℝ)⁻¹ := by
    simp only [δ]
    refine inv_anti₀ (by positivity) ?_
    calc (2 * C₀ : ℝ) ≤ N := by linarith
      _ ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hBK1
  set i := ⌊β / δ N⌋₊ with hi
  have hi1 : i * δ N ≤ β := by
    rw [← le_div_iff₀ hδ0]; exact Nat.floor_le (by positivity)
  have hi2 : β - δ N ≤ i * δ N := by
    have := Nat.lt_floor_add_one (β / δ N)
    rw [div_lt_iff₀ hδ0, ← hi] at this; linarith
  have hQh : (Q N : ℝ) ^ (1 / 2 : ℝ) ≤ N := by
    calc _ ≤ (Q N : ℝ) := Real.rpow_le_self_of_one_le hQ1' (by norm_num)
      _ ≤ (N : ℝ) ^ (σ / 1000) := hQN
      _ ≤ _ := Real.rpow_le_self_of_one_le hN1 (by linarith)
  have hiG : i < G N := by
    refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    rw [div_eq_mul_inv]
    simp only [δ, inv_inv]
    calc _ ≤ C₀ * (N : ℝ) * ((N : ℝ) ^ 2 * (B : ℝ) ^ K N) := by
          gcongr; exact hβ2.trans (by gcongr)
      _ = _ := by ring
  have hinv : (C₀ : ℝ)⁻¹ = 2 * (2 * C₀ : ℝ)⁻¹ := by field_simp
  have hrange : (2 * C₀ : ℝ)⁻¹ ≤ i * δ N ∧ i * δ N ≤ 2 * C₀ * (Q N : ℝ) ^ (1 / 2 : ℝ) := by
    refine ⟨by linarith, hi1.trans (hβ2.trans ?_)⟩
    gcongr; linarith
  have h3 : ∑ j ∈ range (C₁ * N), (perio μ B A (i * δ N * (B : ℝ) ^ K N) (len l ω (j + L N)) - ε N)
      < lam N := by
    by_contra hc
    exact h1 i (mem_range.2 hiG) ⟨hrange, not_lt.1 hc⟩
  rw [sum_sub_distrib] at h3
  simp only [sum_const, card_range, nsmul_eq_mul] at h3
  have hdiff : |β * (B : ℝ) ^ K N - i * δ N * (B : ℝ) ^ K N| ≤ ((N : ℝ) ^ 2)⁻¹ := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β - i * δ N), abs_of_pos (by positivity),
      ← hδB]
    gcongr; linarith
  -- the shift of the indices
  have hshift : ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω j)
      ≤ L N * A + ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω (j + L N)) := by
    calc _ ≤ ∑ j ∈ range (L N + C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω j) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun _ _ _ => perio_nonneg _ _ _ _
      _ = ∑ j ∈ range (L N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω j)
          + ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω (L N + j)) :=
          sum_range_add _ _ _
      _ ≤ _ := by
          refine add_le_add ?_ (le_of_eq (sum_congr rfl fun j _ => by rw [add_comm]))
          exact (sum_le_sum fun j _ => perio_le _ _ _ _).trans (by simp)
  have hnet : ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω (j + L N))
      ≤ ∑ j ∈ range (C₁ * N), perio μ B A (i * δ N * (B : ℝ) ^ K N) (len l ω (j + L N))
        + (C₁ * N) * (A * (4 * Real.pi * D * ((N : ℝ) ^ 2)⁻¹)) := by
    calc _ ≤ ∑ j ∈ range (C₁ * N), (perio μ B A (i * δ N * (B : ℝ) ^ K N) (len l ω (j + L N))
          + A * (4 * Real.pi * D * ((N : ℝ) ^ 2)⁻¹)) := sum_le_sum fun j _ => by
          refine (perio_sub_le hD0 hD hB1 A _ (i * δ N * (B : ℝ) ^ K N) _).trans ?_
          gcongr
      _ = _ := by rw [sum_add_distrib]; simp
  -- the sizes of the error terms
  set qs := (Q N : ℝ) ^ (-(σ / 3)) with hqs
  have hqs0 : 0 < qs := by positivity
  have hqslow : (N : ℝ) ^ (-(1 / 1000) : ℝ) ≤ qs := by
    calc (N : ℝ) ^ (-(1 / 1000) : ℝ) ≤ (N : ℝ) ^ (σ / 1000 * -1) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = ((N : ℝ) ^ (σ / 1000)) ^ (-1 : ℝ) := Real.rpow_mul hN0.le _ _
      _ ≤ (Q N : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hQ0 hQN (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ1' (by linarith)
  have hpow : ∀ s : ℝ, s ≤ 999 / 1000 → (N : ℝ) ^ s ≤ N * qs := fun s hs => by
    calc (N : ℝ) ^ s ≤ (N : ℝ) ^ (1 + -(1 / 1000) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N * (N : ℝ) ^ (-(1 / 1000) : ℝ) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ _ := by gcongr
  have e1 : (L N : ℝ) * A ≤ 2 * A * (N * qs) := by
    calc (L N : ℝ) * A ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * A := by gcongr; exact h2.2.2
      _ ≤ 2 * (N * qs) * A := by gcongr; exact hpow _ (by norm_num)
      _ = _ := by ring
  have e2 : lam N ≤ N * qs := hpow _ (by norm_num)
  have e3 : (C₁ * N : ℝ) * (A * (4 * Real.pi * D * ((N : ℝ) ^ 2)⁻¹))
      ≤ C₁ * (A * (4 * Real.pi * D)) * (N * qs) := by
    have h4 : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ N * qs := by
      refine le_trans ?_ (hpow (-1) (by norm_num))
      rw [Real.rpow_neg_one]; field_simp; exact le_rfl
    calc _ = C₁ * (A * (4 * Real.pi * D)) * (N * ((N : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ _ := by gcongr
  have e4 : ((C₁ * N : ℕ) : ℝ) * ε N = C₁ * C * (N * qs) := by simp only [ε]; push_cast; ring
  rw [e4] at h3
  calc _ ≤ 2 * A * (N * qs) + ((C₁ * C * (N * qs) + N * qs)
        + C₁ * (A * (4 * Real.pi * D)) * (N * qs)) := by linarith
    _ = _ := by ring

end EffectiveSelfSimilarNormality
