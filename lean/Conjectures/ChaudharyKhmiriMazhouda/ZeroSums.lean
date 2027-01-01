import Conjectures.ChaudharyKhmiriMazhouda.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.PSeries

/-!
# Li sums of an entire function with the functional-equation symmetry

The symmetric cutoff sums `liCutoff F n T` run over the zeros of `F` with `|Im ρ| ≤ T`, with
multiplicity. For an entire function of subgaussian growth whose zeros lie in `0 < Re ρ < 1` and
which satisfies `F s = w * conj (F (1 - conj s))` with `w ≠ 0`, the real parts of the
cutoff sums for `n = 1, 2` converge to limits given by the logarithmic derivative at `1`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Metric Set Filter Topology ComplexConjugate

/-- The cutoff sum `∑_{|Im ρ| ≤ T} (1 - (1 - 1/ρ)^n)` over the zeros of `F`, with
multiplicity. -/
noncomputable def liCutoff (F : ℂ → ℂ) (n : ℕ) (T : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | F ρ = 0 ∧ |ρ.im| ≤ T}, (mult F ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n)

/-- The properties of the completed function that are used for the Li sums. -/
structure StripFunction (F : ℂ → ℂ) (w : ℂ) : Prop where
  diff : Differentiable ℂ F
  growth : SubGaussian F
  strip : ∀ ρ, F ρ = 0 → 0 < ρ.re ∧ ρ.re < 1
  unit : w ≠ 0
  symm : ∀ s, F s = w * conj (F (1 - conj s))

lemma mult_reflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a ≠ 0) {w c e : ℂ}
    (hw : w ≠ 0) (he : e ≠ 0) (hinv : ∀ s : ℂ, c + e * conj (c + e * conj s) = s)
    (hs : ∀ s, F s = w * conj (F (c + e * conj s))) (ρ : ℂ) :
    mult F (c + e * conj ρ) = mult F ρ := by
  obtain ⟨G, hG, hG0, hFG⟩ := exists_factor_at (mult F ρ) hF (ρ := ρ)
    (Nat.cast_analyticOrderNatAt (order_ne_top hF ha ρ)).symm
  have hGc : Differentiable ℂ (fun s => conj (G (c + e * conj s))) := by
    have h1 : Differentiable ℂ (fun s => G (c + e * s)) := by fun_prop
    intro s
    have h2 := (h1 (conj s)).conj_conj
    simpa [Function.comp_def] using h2
  have key : analyticOrderAt F (c + e * conj ρ) = (mult F ρ : ℕ) := by
    rw [(hF.analyticAt _).analyticOrderAt_eq_natCast]
    refine ⟨fun s => w * conj e ^ mult F ρ * conj (G (c + e * conj s)),
      ((hGc.const_mul _).analyticAt _), ?_, Eventually.of_forall fun s => ?_⟩
    · change w * conj e ^ mult F ρ * conj (G (c + e * conj (c + e * conj ρ))) ≠ 0
      rw [hinv]
      exact mul_ne_zero (mul_ne_zero hw (pow_ne_zero _ ((map_ne_zero _).2 he)))
        ((map_ne_zero _).2 hG0)
    · rw [hs s, hFG, map_mul, map_pow]
      have : c + e * conj s - ρ = e * conj (s - (c + e * conj ρ)) := by
        rw [map_sub]; linear_combination hinv ρ
      rw [this, map_mul, conj_conj, mul_pow, smul_eq_mul]; ring
  have h3 := Nat.cast_analyticOrderNatAt (order_ne_top hF ha (c + e * conj ρ))
  rw [key] at h3
  exact_mod_cast h3

/-- Partial sums over sets that eventually contain every point of the support. -/
lemma tendsto_sum_exhaust {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {a : E}
    (hf : HasSum f a) {S : ℝ → Finset ℂ} (hS : ∀ ρ, f ρ ≠ 0 → ∀ᶠ R in atTop, ρ ∈ S R) :
    Tendsto (fun R => ∑ ρ ∈ S R, f ρ) atTop (𝓝 a) := by
  classical
  intro U hU
  have h1 := hf hU
  simp only [SummationFilter.unconditional_filter, mem_map, mem_atTop_sets] at h1
  obtain ⟨A, hA⟩ := h1
  have h2 : ∀ᶠ R in atTop, ∀ ρ ∈ A.filter (f · ≠ 0), ρ ∈ S R :=
    (Finset.eventually_all _).2 fun ρ hρ => hS ρ (Finset.mem_filter.1 hρ).2
  change ∀ᶠ R in atTop, ∑ ρ ∈ S R, f ρ ∈ U
  filter_upwards [h2] with R hR
  have h3 := hA (S R ∪ A) Finset.subset_union_right
  have h4 : ∑ ρ ∈ S R ∪ A, f ρ = ∑ ρ ∈ S R, f ρ := by
    symm
    refine Finset.sum_subset Finset.subset_union_left fun ρ h5 h6 => ?_
    by_contra h7
    rcases Finset.mem_union.1 h5 with h | h
    · exact h6 h
    · exact h6 (hR ρ (Finset.mem_filter.2 ⟨h, h7⟩))
  simpa [h4] using h3

lemma summable_of_exhaust {f : ℂ → ℝ} (h0 : ∀ ρ, 0 ≤ f ρ) {S : ℝ → Finset ℂ} {L : ℝ}
    (hS : ∀ ρ, f ρ ≠ 0 → ∀ᶠ R in atTop, ρ ∈ S R)
    (hL : Tendsto (fun R => ∑ ρ ∈ S R, f ρ) atTop (𝓝 L)) : HasSum f L := by
  classical
  have h1 : Summable f := by
    refine summable_of_sum_le (c := L) h0 fun A => ?_
    have h2 : ∀ᶠ R in atTop, ∀ ρ ∈ A.filter (f · ≠ 0), ρ ∈ S R :=
      (Finset.eventually_all _).2 fun ρ hρ => hS ρ (Finset.mem_filter.1 hρ).2
    refine ge_of_tendsto hL ?_
    filter_upwards [h2] with R hR
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => h0 _
  have h2 := tendsto_sum_exhaust h1.hasSum hS
  rw [tendsto_nhds_unique hL h2]
  exact h1.hasSum

namespace StripFunction

variable {F : ℂ → ℂ} {w : ℂ}

lemma ne_zero_of_re (h : StripFunction F w) {s : ℂ} (hs : s.re ≤ 0 ∨ 1 ≤ s.re) : F s ≠ 0 := by
  intro h0
  have := h.strip s h0
  rcases hs with h1 | h1 <;> linarith [this.1, this.2]

lemma zero_ne (h : StripFunction F w) : F 0 ≠ 0 := h.ne_zero_of_re (by simp)
lemma one_ne (h : StripFunction F w) : F 1 ≠ 0 := h.ne_zero_of_re (by simp)

lemma mult_eq_zero (h : StripFunction F w) {ρ : ℂ} (hρ : F ρ ≠ 0) : mult F ρ = 0 := by
  have := (h.diff.analyticAt ρ).analyticOrderAt_eq_zero.2 hρ
  simp [mult, analyticOrderNatAt, this]

lemma mult_symm (h : StripFunction F w) (ρ : ℂ) : mult F (1 - conj ρ) = mult F ρ := by
  have := mult_reflect h.diff h.zero_ne h.unit (c := 1) (e := -1) (by simp) (by simp)
    (fun s => by rw [h.symm s]; ring_nf) ρ
  rw [← this]; ring_nf

lemma logDeriv_symm (h : StripFunction F w) : logDeriv F 1 = -conj (logDeriv F 0) := by
  have h1 : HasDerivAt (fun s => w * conj (F (1 - conj s))) (w * (-conj (deriv F 0))) 1 := by
    have h2 : HasDerivAt (fun s => F (1 - s)) (-deriv F 0) (conj 1) := by
      have := (h.diff (1 - conj (1 : ℂ))).hasDerivAt.comp (conj (1 : ℂ))
        ((hasDerivAt_id (conj (1 : ℂ))).const_sub 1)
      simpa [Function.comp_def] using this
    have h3 := h2.conj_conj
    simp only [conj_conj, map_neg] at h3
    simpa [Function.comp_def] using h3.const_mul w
  have h4 : deriv F 1 = w * (-conj (deriv F 0)) := by
    rw [← h1.deriv]; congr 1; funext s; exact h.symm s
  have h5 : F 1 = w * conj (F 0) := by rw [h.symm 1]; simp
  rw [logDeriv_apply, logDeriv_apply, h4, h5, map_div₀]
  have := h.unit
  have h6 : conj (F 0) ≠ 0 := (map_ne_zero _).2 h.zero_ne
  field_simp

lemma exists_gap (h : StripFunction F w) : ∃ δ > 0, ∀ ρ, F ρ = 0 → δ ≤ ‖ρ‖ := by
  have h1 := h.diff.continuous.continuousAt.eventually_ne h.zero_ne
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  by_contra hlt
  exact hb (by simpa using hlt) hρ

lemma mem_disk (h : StripFunction F w) {ρ : ℂ} (hρ : F ρ = 0) :
    ∀ᶠ R in atTop, ρ ∈ diskZeros F R := by
  filter_upwards [eventually_ge_atTop ‖ρ‖] with R hR
  exact (mem_diskZeros h.diff h.zero_ne).2 ⟨hρ, hR⟩

lemma root_of_mult (h : StripFunction F w) {ρ : ℂ} {x : ℂ} (hx : (mult F ρ : ℂ) * x ≠ 0) :
    F ρ = 0 := by
  by_contra h1
  exact hx (by rw [h.mult_eq_zero h1]; simp)

lemma root_of_multR (h : StripFunction F w) {ρ : ℂ} {x : ℝ} (hx : (mult F ρ : ℝ) * x ≠ 0) :
    F ρ = 0 := by
  by_contra h1
  exact hx (by rw [h.mult_eq_zero h1]; simp)

lemma re_one_div (z : ℂ) : (1 / z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [one_div, inv_re, normSq_apply]; ring_nf

/-- The sum over the zeros with nonnegative terms obtained from the first difference at a point
with real part at least one. -/
lemma hasSum_re (h : StripFunction F w) {z : ℂ} (hz : 1 ≤ z.re) :
    HasSum (fun ρ => (mult F ρ : ℝ) * (1 / (z - ρ) + 1 / ρ).re)
      (logDeriv F z - logDeriv F 0).re := by
  have hz0 : F z ≠ 0 := h.ne_zero_of_re (Or.inr hz)
  refine summable_of_exhaust (S := diskZeros F) ?_ ?_ ?_
  · intro ρ
    by_cases hρ : F ρ = 0
    · have := h.strip ρ hρ
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [add_re, re_one_div, re_one_div, sub_re]
      have h1 : 0 ≤ z.re - ρ.re := by linarith
      have h2 := this.1.le
      positivity
    · rw [h.mult_eq_zero hρ]; simp
  · intro ρ hρ
    exact h.mem_disk (h.root_of_multR hρ)
  · have := (continuous_re.tendsto _).comp (tendsto_sum_first h.diff h.zero_ne h.growth hz0)
    refine this.congr fun R => ?_
    simp [re_sum]

/-- The reflection `ρ ↦ 1 - conj ρ`. -/
noncomputable def reflect : ℂ ≃ ℂ where
  toFun ρ := 1 - conj ρ
  invFun ρ := 1 - conj ρ
  left_inv ρ := by simp
  right_inv ρ := by simp

lemma summable_sq (h : StripFunction F w) :
    Summable (fun ρ => (mult F ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_gap
  have h1 := (h.hasSum_re (z := 1) (by simp)).summable.mul_left (1 / δ ^ 2 + 1)
  refine h1.of_nonneg_of_le (fun ρ => by positivity) fun ρ => ?_
  by_cases hρ : F ρ = 0
  · have hst := h.strip ρ hρ
    have hg := hgap ρ hρ
    rw [show (1 / δ ^ 2 + 1) * ((mult F ρ : ℝ) * (1 / (1 - ρ) + 1 / ρ).re) =
      (mult F ρ : ℝ) * ((1 / δ ^ 2 + 1) * (1 / (1 - ρ) + 1 / ρ).re) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hn : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hpos : 0 < ‖ρ‖ ^ 2 := by have : 0 < ‖ρ‖ := by linarith
                                  positivity
    rw [add_re, re_one_div, re_one_div, sub_re, sub_im, one_re, one_im, hn]
    rw [hn] at hpos
    set β := ρ.re; set g := ρ.im
    have h2 : 1 / (1 + g ^ 2) ≤ (1 - β) / ((1 - β) ^ 2 + (0 - g) ^ 2) + β / (β ^ 2 + g ^ 2) := by
      have a1 : (1 - β) / (1 + g ^ 2) ≤ (1 - β) / ((1 - β) ^ 2 + (0 - g) ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith) (by nlinarith) (by nlinarith)
      have a2 : β / (1 + g ^ 2) ≤ β / (β ^ 2 + g ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith) hpos (by nlinarith)
      have : 1 / (1 + g ^ 2) = (1 - β) / (1 + g ^ 2) + β / (1 + g ^ 2) := by ring
      linarith
    have h3 : 1 / (β ^ 2 + g ^ 2) ≤ (1 / δ ^ 2 + 1) * (1 / (1 + g ^ 2)) := by
      rw [mul_one_div, div_le_div_iff₀ hpos (by positivity)]
      have h4 : δ ^ 2 ≤ β ^ 2 + g ^ 2 := by rw [← hn]; gcongr
      have h5 : 1 ≤ 1 / δ ^ 2 * (β ^ 2 + g ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg β]
    exact h3.trans (by gcongr)
  · rw [h.mult_eq_zero hρ]; simp

lemma hasSum_reflect (h : StripFunction F w) {f : ℂ → ℝ} {a : ℝ}
    (hf : HasSum (fun ρ => (mult F ρ : ℝ) * f ρ) a) :
    HasSum (fun ρ => (mult F ρ : ℝ) * f (1 - conj ρ)) a := by
  have := reflect.hasSum_iff.2 hf
  refine this.congr_fun fun ρ => ?_
  simp only [Function.comp, reflect, Equiv.coe_fn_mk, h.mult_symm]

/-- Equation (5), first half: `Re H'(1) = Re ∑ 1/ρ`, with an absolutely convergent sum. -/
theorem hasSum_re_inv (h : StripFunction F w) :
    HasSum (fun ρ => (mult F ρ : ℝ) * (1 / ρ).re) (logDeriv F 1).re := by
  have h1 := h.hasSum_re (z := 1) (by simp)
  have h2 : Summable (fun ρ => (mult F ρ : ℝ) * (1 / ρ).re) := by
    refine h1.summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
    · by_cases hρ : F ρ = 0
      · have := (h.strip ρ hρ).1.le
        rw [re_one_div]; positivity
      · rw [h.mult_eq_zero hρ]; simp
    · by_cases hρ : F ρ = 0
      · have := (h.strip ρ hρ).2.le
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [add_re, re_one_div (1 - ρ), sub_re, one_re]
        have h3 : 0 ≤ 1 - ρ.re := by linarith
        have : 0 ≤ (1 - ρ.re) / ((1 - ρ.re) ^ 2 + (1 - ρ).im ^ 2) := by positivity
        linarith
      · rw [h.mult_eq_zero hρ]; simp
  have h3 := h.hasSum_reflect h2.hasSum
  have h4 := h3.add h2.hasSum
  have h5 : (fun ρ => (mult F ρ : ℝ) * (1 / (1 - conj ρ)).re + (mult F ρ : ℝ) * (1 / ρ).re) =
      fun ρ => (mult F ρ : ℝ) * (1 / (1 - ρ) + 1 / ρ).re := by
    funext ρ
    rw [add_re, re_one_div (1 - ρ), re_one_div (1 - conj ρ)]; simp; ring
  rw [h5] at h4
  have h6 := h4.unique h1
  rw [sub_re, h.logDeriv_symm] at h6
  have h7 : ∑' ρ, (mult F ρ : ℝ) * (1 / ρ).re = (logDeriv F 1).re := by
    rw [h.logDeriv_symm]
    simp only [neg_re, conj_re] at h6 ⊢
    linarith
  rw [← h7]; exact h2.hasSum

lemma norm_mult_mul (ρ : ℂ) (x : ℂ) : ‖(mult F ρ : ℂ) * x‖ = (mult F ρ : ℝ) * ‖x‖ := by
  simp

lemma summable_inv_sq (h : StripFunction F w) :
    Summable (fun ρ => (mult F ρ : ℂ) * (1 / ρ ^ 2)) := by
  refine Summable.of_norm (h.summable_sq.congr fun ρ => ?_)
  rw [norm_mult_mul]; simp

/-- Equation (5), second half: `Re H''(1) = -Re ∑ 1/ρ²`. -/
theorem hasSum_re_inv_sq (h : StripFunction F w) :
    HasSum (fun ρ => (mult F ρ : ℝ) * (1 / ρ ^ 2).re) (-(deriv (logDeriv F) 1).re) := by
  have h1 := h.summable_inv_sq
  have h2 : Summable (fun ρ => (mult F ρ : ℝ) * (1 / ρ ^ 2).re) := by
    have := (Complex.hasSum_re h1.hasSum).summable
    refine this.congr fun ρ => ?_
    simp
  have h3 := h.hasSum_reflect (f := fun ρ => (1 / ρ ^ 2).re) h2.hasSum
  have h4 : ∀ ρ : ℂ, (1 / (1 - conj ρ) ^ 2).re = (1 / (1 - ρ) ^ 2).re := by
    intro ρ
    have : 1 / (1 - conj ρ) ^ 2 = conj (1 / (1 - ρ) ^ 2) := by simp
    rw [this, conj_re]
  simp only [h4] at h3
  have h5 := tendsto_sum_exhaust h3 (S := diskZeros F)
    (fun ρ hρ => h.mem_disk (h.root_of_multR hρ))
  have h6 := (continuous_re.tendsto _).comp
    (tendsto_sum_second h.diff h.zero_ne h.growth h.one_ne)
  have h7 := tendsto_nhds_unique h5 (h6.congr fun R => by simp [re_sum])
  rw [neg_re] at h7
  rw [← h7]; exact h2.hasSum

/-- The zeros with bounded ordinates are finite in number. -/
lemma finite_cutoff (h : StripFunction F w) (T : ℝ) : {ρ : ℂ | F ρ = 0 ∧ |ρ.im| ≤ T}.Finite := by
  refine (finite_zeros h.diff h.zero_ne (isCompact_closedBall (0 : ℂ) (1 + T))).subset ?_
  rintro ρ ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have := h.strip ρ h1
  rw [mem_closedBall_zero_iff]
  refine (norm_le_abs_re_add_abs_im ρ).trans ?_
  rw [abs_of_pos this.1]; linarith

/-- The zeros with `|Im ρ| ≤ T` as a finite set. -/
noncomputable def cutoffZeros (h : StripFunction F w) (T : ℝ) : Finset ℂ :=
  (h.finite_cutoff T).toFinset

lemma mem_cutoffZeros (h : StripFunction F w) {T : ℝ} {ρ : ℂ} :
    ρ ∈ h.cutoffZeros T ↔ F ρ = 0 ∧ |ρ.im| ≤ T := by simp [cutoffZeros]

lemma liCutoff_eq (h : StripFunction F w) (n : ℕ) (T : ℝ) :
    liCutoff F n T = ∑ ρ ∈ h.cutoffZeros T, (mult F ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n) :=
  finsum_mem_eq_finite_toFinset_sum _ (h.finite_cutoff T)

lemma mem_cutoff (h : StripFunction F w) {ρ : ℂ} (hρ : F ρ = 0) :
    ∀ᶠ T in atTop, ρ ∈ h.cutoffZeros T := by
  filter_upwards [eventually_ge_atTop |ρ.im|] with T hT
  exact h.mem_cutoffZeros.2 ⟨hρ, hT⟩

lemma exists_quadratic_bound (n : ℕ) (D : ℝ) :
    ∃ C, ∀ x : ℂ, ‖x‖ ≤ D → ‖1 - (1 - x) ^ n - n * x‖ ≤ C * ‖x‖ ^ 2 := by
  induction n with
  | zero => exact ⟨0, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨|C| * (1 + |D|) + n, fun x hx => ?_⟩
    have e : 1 - (1 - x) ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * x =
        (1 - (1 - x) ^ n - n * x) * (1 - x) - n * x ^ 2 := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖1 - x‖ ≤ 1 + |D| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [le_abs_self D]
    have h2 : ‖1 - (1 - x) ^ n - n * x‖ ≤ |C| * ‖x‖ ^ 2 :=
      (hC x hx).trans (by gcongr; exact le_abs_self C)
    have h3 : ‖(n : ℂ) * x ^ 2‖ = n * ‖x‖ ^ 2 := by simp
    rw [norm_mul, h3]
    nlinarith [mul_le_mul h2 h1 (norm_nonneg _) (by positivity)]

/-- The part of a Li term beyond its linear part is summable. -/
lemma summable_li_tail (h : StripFunction F w) (n : ℕ) :
    Summable (fun ρ => (mult F ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n - n * (1 / ρ))) := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_gap
  obtain ⟨C, hC⟩ := exists_quadratic_bound n (1 / δ)
  refine Summable.of_norm ((h.summable_sq.mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun ρ => ?_)
  rw [norm_mult_mul]
  by_cases hρ : F ρ = 0
  · have h1 : ‖1 / ρ‖ ≤ 1 / δ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hδ (hgap ρ hρ)
    have h2 := hC _ h1
    calc _ ≤ (mult F ρ : ℝ) * (C * ‖1 / ρ‖ ^ 2) := by gcongr
      _ = _ := by rw [norm_div, norm_one]; ring
  · rw [h.mult_eq_zero hρ]; simp

/-- Equation (6): the first two real Li coefficients and the logarithmic derivative at `1`. -/
theorem tendsto_li_one (h : StripFunction F w) :
    Tendsto (fun T => (liCutoff F 1 T).re) atTop (𝓝 (logDeriv F 1).re) := by
  refine (tendsto_sum_exhaust h.hasSum_re_inv (S := h.cutoffZeros)
    fun ρ hρ => h.mem_cutoff (h.root_of_multR hρ)).congr fun T => ?_
  rw [h.liCutoff_eq, re_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pow_one, sub_sub_cancel, ← ofReal_natCast, re_ofReal_mul]

theorem tendsto_li_two (h : StripFunction F w) :
    Tendsto (fun T => (liCutoff F 2 T).re) atTop
      (𝓝 (2 * (logDeriv F 1).re + (deriv (logDeriv F) 1).re)) := by
  have h1 := (h.hasSum_re_inv.mul_left 2).sub h.hasSum_re_inv_sq
  rw [sub_neg_eq_add] at h1
  refine (tendsto_sum_exhaust h1 (S := h.cutoffZeros) fun ρ hρ => h.mem_cutoff ?_).congr
    fun T => ?_
  · by_contra h3
    exact hρ (by rw [h.mult_eq_zero h3]; simp)
  · rw [h.liCutoff_eq, re_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have : 1 - (1 - 1 / ρ) ^ 2 = ((2 : ℝ) : ℂ) * (1 / ρ) - 1 / ρ ^ 2 := by push_cast; ring
    rw [this, ← ofReal_natCast, re_ofReal_mul, sub_re, re_ofReal_mul]; ring

end StripFunction

end ChaudharyKhmiriMazhouda
