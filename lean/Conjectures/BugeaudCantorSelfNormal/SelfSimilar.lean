import Conjectures.PisotRajchmanNormality.SelfSim
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Homogeneous self-similar probabilities

The law of `∑ r^i u_{ω i}` for independent letters, its power bound on intervals, exponential
separation, and affine images.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

/-- The coded point `∑ r^i u_{ω i}`. -/
noncomputable def code (r : ℝ) (u : Fin m → ℝ) (ω : Code m) : ℝ := ∑' i, r ^ i * u (ω i)

/-- The law of the coded point for independent letters with the weights `p`. -/
noncomputable def ssLaw (p : Fin m → ℝ) (r : ℝ) (u : Fin m → ℝ) : Measure ℝ :=
  (codeLaw p).map (code r u)

/-- The image of `0` under the composition of the maps `x ↦ r x + u_{w i}`, `i = 0, …, n - 1`. -/
noncomputable def psum (r : ℝ) (u : Fin m → ℝ) {n : ℕ} (w : Fin n → Fin m) : ℝ :=
  ∑ i : Fin n, r ^ (i : ℕ) * u (w i)

/-- The first `n` letters. -/
def pre (n : ℕ) (ω : Code m) : Fin n → Fin m := fun i => ω i

/-- The code without its first `n` letters. -/
def shift (n : ℕ) (ω : Code m) : Code m := fun i => ω (n + i)

/-- **Exponential separation.** For some `c ∈ (0, 1)` and arbitrarily large `n`, distinct words of
length `n` give images of `0` at distance at least `c ^ n`. -/
def ExpSep (r : ℝ) (u : Fin m → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ᶠ n : ℕ in atTop, ∀ v w : Fin n → Fin m, v ≠ w →
    c ^ n ≤ |psum r u v - psum r u w|

lemma code_eq_pt (r : ℝ) (u : Fin m → ℝ) : code r u = pt (fun _ => r) u := by
  funext ω; simp [code, pt, scale]

lemma pre_splice (ω ω' : Code m) (n : ℕ) : pre n (splice ω n ω') = pre n ω := by
  funext i; exact splice_lt i.2

lemma shift_splice (ω ω' : Code m) (n : ℕ) : shift n (splice ω n ω') = ω' := by
  funext i; exact splice_add _ _ _ _

lemma measurable_pre (n : ℕ) : Measurable (pre (m := m) n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

lemma measurable_shift (n : ℕ) : Measurable (shift (m := m) n) :=
  Measurable.of_eval fun i => measurable_pi_apply (n + i)

lemma map_shift {p : Fin m → ℝ} (hp : Weights p) (n : ℕ) :
    (codeLaw p).map (shift n) = codeLaw p := by
  have := hp.isProbabilityMeasure_code
  conv_lhs => rw [← map_splice hp n]
  rw [Measure.map_map (measurable_shift n) (measurable_splice n)]
  have : (shift n ∘ fun z : Code m × Code m => splice z.1 n z.2) = Prod.snd := by
    funext z; exact shift_splice _ _ _
  rw [this, Measure.map_snd_prod]; simp

lemma codeLaw_pre {p : Fin m → ℝ} (hp : Weights p) {n : ℕ} (w : Fin n → Fin m) :
    codeLaw p {ω | pre n ω = w} = ENNReal.ofReal (∏ i, p (w i)) := by
  classical
  have := hp.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have := hp.sum
    simp at this
  · let w' : ℕ → Fin m := fun i => if h : i < n then w ⟨i, h⟩ else ⟨0, hm⟩
    have h1 : {ω : Code m | pre n ω = w}
        = Set.pi (Finset.range n : Set ℕ) fun i => {w' i} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio, mem_singleton_iff]
      constructor
      · rintro rfl i hi; simp [w', hi, pre]
      · intro h; funext i
        have := h i i.2
        simpa [w', pre] using this
    rw [h1, codeLaw, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (hp.pos _).le, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : w' i = w i := by simp [w']
    rw [h2, letterLaw, Measure.finsetSum_apply, Finset.sum_eq_single (w i)]
    · simp
    · intro j _ hj; simp [hj]
    · simp

section

variable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Fin m → ℝ)
include hr0 hr1

lemma contracting_const : Contracting fun _ : Fin m => r := fun _ => by rwa [abs_of_pos hr0]

lemma code_split (ω : Code m) (n : ℕ) :
    code r u ω = psum r u (pre n ω) + r ^ n * code r u (shift n ω) := by
  rw [code_eq_pt, pt_eq (contracting_const hr0 hr1) u ω n]
  congr 1
  · simp [PisotRajchmanNormality.trans, psum, pre, scale, Finset.sum_range]
  · simp [scale]; left; rfl

lemma code_splice (ω ω' : Code m) (n : ℕ) :
    code r u (splice ω n ω') = psum r u (pre n ω) + r ^ n * code r u ω' := by
  rw [code_split hr0 hr1 u _ n, pre_splice, shift_splice]

omit hr0 hr1 in
@[fun_prop]
lemma measurable_code (r : ℝ) (u : Fin m → ℝ) : Measurable (code r u) := by
  rw [code_eq_pt]; exact measurable_pt _ _

lemma summable_code (ω : Code m) : Summable fun i => r ^ i * u (ω i) := by
  obtain ⟨c, D, -, -, -, -, h, -⟩ := exists_code_bounds (contracting_const hr0 hr1) u
  simpa [scale] using h ω

lemma exists_code_bound : ∃ D : ℝ, 0 < D ∧ ∀ ω, |code r u ω| ≤ D := by
  obtain ⟨c, D, -, -, hD, -, -, h⟩ := exists_code_bounds (contracting_const hr0 hr1) u
  exact ⟨D + 1, by linarith, fun ω => by rw [code_eq_pt]; linarith [h ω]⟩

/-- The coded point is the limit of the images of `0` under the compositions. -/
lemma tendsto_psum (ω : Code m) : Tendsto (fun n => psum r u (pre n ω)) atTop (𝓝 (code r u ω)) := by
  have := (summable_code hr0 hr1 u ω).hasSum.tendsto_sum_nat
  refine this.congr fun n => ?_
  simp [psum, pre, Finset.sum_range]

lemma code_mem (hu : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1) (ω : Code m) : code r u ω ∈ Icc (0 : ℝ) 1 := by
  have h := summable_code hr0 hr1 u ω
  have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_right (1 - r)
  rw [inv_mul_cancel₀ (by linarith)] at hg
  refine ⟨tsum_nonneg fun i => mul_nonneg (by positivity) (hu _).1, ?_⟩
  rw [← hg.tsum_eq]
  exact h.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (by linarith [(hu (ω i)).2])
    (by positivity)) hg.summable

/-- An affine image of a homogeneous self-similar law is a homogeneous self-similar law. -/
lemma ssLaw_map_affine (p : Fin m → ℝ) (a t : ℝ) :
    (ssLaw p r u).map (fun y => a * y + t) = ssLaw p r fun i => a * u i + t * (1 - r) := by
  rw [ssLaw, Measure.map_map (by fun_prop) (measurable_code r u), ssLaw]
  congr 1
  funext ω
  have h1 := (summable_code hr0 hr1 u ω).hasSum.mul_left a
  have h2 := (hasSum_geometric_of_lt_one hr0.le hr1).mul_right (t * (1 - r))
  have h3 := (h1.add h2).tsum_eq
  simp only [Function.comp, code]
  rw [show (1 - r)⁻¹ * (t * (1 - r)) = t by field_simp [(by linarith : (1 - r) ≠ 0)]] at h3
  rw [← h3]
  exact tsum_congr fun i => by ring

end

lemma isProbabilityMeasure_ssLaw {p : Fin m → ℝ} (hp : Weights p) (r : ℝ) (u : Fin m → ℝ) :
    IsProbabilityMeasure (ssLaw p r u) := by
  have := hp.isProbabilityMeasure_code
  exact (Measure.isProbabilityMeasure_map_iff (measurable_code r u).aemeasurable).2 this

lemma ssLaw_apply (p : Fin m → ℝ) (r : ℝ) (u : Fin m → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ssLaw p r u A = codeLaw p {ω | code r u ω ∈ A} := Measure.map_apply (measurable_code r u) hA

/-- A geometric bound along a geometric sequence of scales is a power bound. -/
lemma power_of_geometric {G : ℝ → ℝ} {ρ κ e A : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 < κ)
    (he : 0 < e) (hA : 0 ≤ A) (h : ∀ n : ℕ, ∀ x, 0 < x → x ≤ e * ρ ^ n → G x ≤ A * κ ^ n) {x : ℝ}
    (hx : 0 < x) (hxe : x ≤ e) (hs : 0 ≤ Real.log κ / Real.log ρ) :
    G x ≤ A * κ⁻¹ * (x / e) ^ (Real.log κ / Real.log ρ) := by
  have hl : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set s := Real.log κ / Real.log ρ with hsdef
  have hρs : ρ ^ s = κ := by
    rw [Real.rpow_def_of_pos hρ0, hsdef, mul_div_cancel₀ _ hl.ne, Real.exp_log hκ0]
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := x / e) (by positivity)
    ((div_le_one he).2 hxe) hρ0 hρ1
  have h1 := h n x hx (by rwa [div_le_iff₀ he, mul_comm] at hn2)
  refine h1.trans ?_
  have h2 : κ ^ (n + 1) ≤ (x / e) ^ s := by
    rw [← hρs, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_comm, Real.rpow_mul hρ0.le,
      Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hn1.le hs
  calc _ = A * κ⁻¹ * κ ^ (n + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := by gcongr

/-- One step of the contraction argument for the masses of short intervals. -/
lemma exists_contraction {p : Fin m → ℝ} (hp : Weights p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u : Fin m → ℝ} (hm : 2 ≤ m) (hu : Function.Injective u) :
    ∃ (l : ℕ) (e κ : ℝ), 1 ≤ l ∧ 0 < e ∧ 0 < κ ∧ κ < 1 ∧ ∀ n : ℕ, ∀ c h : ℝ,
      h ≤ e * (r ^ l) ^ n → ssLaw p r u (Icc c (c + h)) ≤ ENNReal.ofReal (κ ^ n) := by
  have hP := hp.isProbabilityMeasure_code
  have hP' := isProbabilityMeasure_ssLaw hp r u
  obtain ⟨D, hD0, hD⟩ := exists_code_bound hr0 hr1 u
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : u i0 ≠ u i1 := fun h => by simpa [i0, i1] using hu h
  set g := |u i0 - u i1| with hg
  have hg0 : 0 < g := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨l0, hl0⟩ := exists_pow_lt_of_lt_one (show 0 < g / (4 * D) by positivity) hr1
  set l := l0 + 1 with hl
  have hrl : r ^ l * D ≤ g / 4 := by
    have h1 : r ^ l ≤ r ^ l0 := pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ _)
    calc _ ≤ g / (4 * D) * D := by gcongr; exact h1.trans hl0.le
      _ = _ := by field_simp
  -- constant words
  have hps : ∀ i : Fin m, psum r u (fun _ : Fin l => i) = (∑ k ∈ Finset.range l, r ^ k) * u i := by
    intro i; rw [psum, Finset.sum_mul, Finset.sum_range]
  have hsum : 1 ≤ ∑ k ∈ Finset.range l, r ^ k := by
    rw [hl, Finset.sum_range_succ', pow_zero]
    have : 0 ≤ ∑ k ∈ Finset.range l0, r ^ (k + 1) := Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hgap : g ≤ |psum r u (fun _ : Fin l => i0) - psum r u (fun _ : Fin l => i1)| := by
    rw [hps, hps, ← mul_sub, abs_mul, abs_of_pos (by linarith)]
    exact le_mul_of_one_le_left hg0.le hsum
  set ε := min (p i0 ^ l) (p i1 ^ l) with hε
  have hε0 : 0 < ε := lt_min (pow_pos (hp.pos _) _) (pow_pos (hp.pos _) _)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp.sum]; exact Finset.single_le_sum (fun j _ => (hp.pos j).le) (Finset.mem_univ i)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ (hp.pos _).le (hp1 _))
  refine ⟨l, g / 4, max (1 - ε) (1 / 2), by omega, by positivity, by positivity,
    max_lt (by linarith) (by norm_num), fun n => ?_⟩
  set κ := max (1 - ε) (1 / 2) with hκ
  induction n with
  | zero => intro c h _; simpa using prob_le_one
  | succ n ih =>
    intro c h hh
    have hrl0 : 0 < r ^ l := by positivity
    have hh' : h ≤ g / 4 := hh.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hrl0.le (pow_le_one₀ hr0.le hr1.le)))
    -- one of the two constant words does not contribute
    obtain ⟨i, hi⟩ : ∃ i, ε ≤ p i ^ l ∧ ∀ ω', psum r u (fun _ : Fin l => i) + r ^ l * code r u ω'
        ∉ Icc c (c + h) := by
      by_contra! hc
      obtain ⟨ω0, h0⟩ := hc i0 (min_le_left _ _)
      obtain ⟨ω1, h1⟩ := hc i1 (min_le_right _ _)
      have hb : ∀ ω, |r ^ l * code r u ω| ≤ g / 4 := fun ω => by
        rw [abs_mul, abs_of_pos hrl0]
        exact (mul_le_mul_of_nonneg_left (hD ω) hrl0.le).trans hrl
      have h2 := abs_le.1 (hb ω0)
      have h3 := abs_le.1 (hb ω1)
      have h4 : |psum r u (fun _ : Fin l => i0) - psum r u (fun _ : Fin l => i1)| ≤ 3 * g / 4 :=
        abs_le.2 ⟨by linarith [h0.1, h0.2, h1.1, h1.2], by linarith [h0.1, h0.2, h1.1, h1.2]⟩
      linarith
    have hin : ∀ ω, codeLaw p {ω' | psum r u (pre l ω) + r ^ l * code r u ω' ∈ Icc c (c + h)}
        ≤ {ω | pre l ω = fun _ => i}ᶜ.indicator (fun _ => ENNReal.ofReal (κ ^ n)) ω := by
      intro ω
      by_cases hω : pre l ω = fun _ => i
      · rw [indicator_of_notMem (by simpa using hω), hω]
        have : {ω' | psum r u (fun _ : Fin l => i) + r ^ l * code r u ω' ∈ Icc c (c + h)} = ∅ :=
          eq_empty_of_forall_notMem hi.2
        rw [this, measure_empty]
      · rw [indicator_of_mem (by simpa using hω)]
        have h1 := ih ((c - psum r u (pre l ω)) / r ^ l) (h / r ^ l) (by
          rw [div_le_iff₀ hrl0, mul_assoc, ← pow_succ]; exact hh)
        rw [ssLaw_apply _ _ _ measurableSet_Icc] at h1
        refine le_trans (measure_mono fun ω' hω' => ?_) h1
        simp only [mem_ofPred_eq, mem_Icc] at hω' ⊢
        rw [← add_div, div_le_iff₀ hrl0, le_div_iff₀ hrl0]
        constructor <;> linarith [hω'.1, hω'.2]
    have hms : MeasurableSet {ω : Code m | pre l ω = fun _ => i} :=
      measurable_pre l (measurableSet_singleton _)
    have hmJ : MeasurableSet {ω : Code m | code r u ω ∈ Icc c (c + h)} :=
      measurable_code r u measurableSet_Icc
    rw [ssLaw_apply _ _ _ measurableSet_Icc]
    conv_lhs => rw [← map_splice hp l]
    rw [Measure.map_apply (measurable_splice l) hmJ, Measure.prod_apply (measurable_splice l hmJ)]
    refine (lintegral_mono (g := {ω | pre l ω = fun _ => i}ᶜ.indicator
      fun _ => ENNReal.ofReal (κ ^ n)) fun ω => ?_).trans ?_
    · refine le_trans (measure_mono fun ω' hω' => ?_) (hin ω)
      have h1 : code r u (splice ω l ω') ∈ Icc c (c + h) := hω'
      rwa [code_splice hr0 hr1 u] at h1
    rw [lintegral_indicator_const hms.compl, prob_compl_eq_one_sub hms, codeLaw_pre hp]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg (hp.pos i).le _),
      ← ENNReal.ofReal_mul (by positivity), pow_succ]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (by linarith [hi.1] : 1 - p i ^ l ≤ 1 - ε).trans (le_max_left _ _)

/-- **Power bound.** For at least two distinct maps the masses of intervals are bounded by a power
of their lengths. -/
theorem exists_frostman {p : Fin m → ℝ} (hp : Weights p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u : Fin m → ℝ} (hm : 2 ≤ m) (hu : Function.Injective u) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ c h : ℝ, 0 ≤ h →
      ssLaw p r u (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ α) := by
  have hP' := isProbabilityMeasure_ssLaw hp r u
  obtain ⟨l, e, κ0, hl, he, hκ0, hκ1, H⟩ := exists_contraction hp hr0 hr1 hm hu
  set ρ := r ^ l with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  set κ := max κ0 ρ with hκ
  have hκp : 0 < κ := lt_max_of_lt_left hκ0
  have hκl : κ < 1 := max_lt hκ1 hρ1
  have hlρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlκ : Real.log κ < 0 := Real.log_neg hκp hκl
  set α := Real.log κ / Real.log ρ with hα
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlκ hlρ
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one_of_neg hlρ]
    exact Real.log_le_log hρ0 (le_max_right _ _)
  refine ⟨max 1 (κ⁻¹ * (1 / e) ^ α), α, le_max_left _ _, hα0, hα1, fun c h hh => ?_⟩
  have hbound : ∀ n : ℕ, ∀ x, x ≤ e * ρ ^ n → (ssLaw p r u).real (Icc c (c + x)) ≤ κ ^ n := by
    intro n x hx
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((H n c x hx).trans ?_)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hκ0.le (le_max_left _ _) n)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hh.eq_or_lt with rfl | hh
  · rw [Real.zero_rpow hα0.ne', mul_zero]
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hκp.le hκl) fun n => ?_
    exact hbound n 0 (by positivity)
  · have hhα : 0 < h ^ α := by positivity
    rcases le_total h e with h1 | h1
    · have h2 := power_of_geometric (G := fun x => (ssLaw p r u).real (Icc c (c + x))) hρ0 hρ1 hκp
        he zero_le_one (fun n x _ hx => by simpa using hbound n x hx) hh h1 hα0.le
      refine h2.trans ?_
      rw [one_mul, ← hα, div_eq_mul_one_div, Real.mul_rpow hh.le (by positivity)]
      calc _ = κ⁻¹ * (1 / e) ^ α * h ^ α := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · refine measureReal_le_one.trans ?_
      have h2 : 1 ≤ (h / e) ^ α := Real.one_le_rpow ((one_le_div he).2 h1) hα0.le
      have h3 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκp).2 hκl.le
      have h4 : (h / e) ^ α = (1 / e) ^ α * h ^ α := by
        rw [div_eq_mul_one_div, Real.mul_rpow hh.le (by positivity)]; ring
      rw [h4] at h2
      calc 1 ≤ κ⁻¹ * ((1 / e) ^ α * h ^ α) := one_le_mul_of_one_le_of_one_le h3 h2
        _ = κ⁻¹ * (1 / e) ^ α * h ^ α := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Separation of all words from separation of the first letters: if distinct translations are at
distance at least `r` then distinct words of length `n` are at distance at least `r ^ n`. This is
the case of first-level intervals with disjoint interiors. -/
lemma psum_separated {r : ℝ} (hr0 : 0 < r) {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1)
    (hs : ∀ i j, i ≠ j → r ≤ |u i - u j|) (n : ℕ) :
    (∀ v : Fin n → Fin m, 0 ≤ psum r u v ∧ psum r u v + r ^ n ≤ 1) ∧
    ∀ v w : Fin n → Fin m, v ≠ w → r ^ n ≤ |psum r u v - psum r u w| := by
  induction n with
  | zero => exact ⟨fun v => by simp [psum], fun v w h => absurd (Subsingleton.elim v w) h⟩
  | succ n ih =>
    have hcons : ∀ v : Fin (n + 1) → Fin m,
        psum r u v = u (v 0) + r * psum r u (fun i => v i.succ) := by
      intro v
      rw [psum, Fin.sum_univ_succ, psum, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨fun v => ?_, fun v w h => ?_⟩
    · have h1 := ih.1 fun i => v i.succ
      have h2 := hu (v 0)
      rw [hcons, pow_succ]
      exact ⟨by have := mul_nonneg hr0.le h1.1; linarith [h2.1],
        by nlinarith [mul_le_mul_of_nonneg_left h1.2 hr0.le]⟩
    · have h1 := ih.1 fun i => v i.succ
      have h2 := ih.1 fun i => w i.succ
      have h3 := mul_le_mul_of_nonneg_left h1.2 hr0.le
      have h4 := mul_le_mul_of_nonneg_left h2.2 hr0.le
      have h5 := mul_nonneg hr0.le h1.1
      have h6 := mul_nonneg hr0.le h2.1
      rw [hcons, hcons, pow_succ]
      by_cases h0 : v 0 = w 0
      · have h7 : (fun i : Fin n => v i.succ) ≠ fun i : Fin n => w i.succ := fun h7 =>
          h (funext fun i => Fin.cases h0 (fun i => congrFun h7 i) i)
        have h8 := ih.2 _ _ h7
        rw [h0, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hr0, mul_comm]
        gcongr
      · rcases le_abs.1 (hs _ _ h0) with h9 | h9
        · refine le_trans ?_ (le_abs_self _); linarith
        · refine le_trans ?_ (neg_le_abs _); linarith

/-- First-level intervals with disjoint interiors give exponential separation. -/
theorem expSep_of_disjoint {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {u : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (u i) (u i + r)) (Ioo (u j) (u j + r))) : ExpSep r u := by
  refine ⟨r, hr0, hr1, Frequently.of_forall fun n => (psum_separated hr0 hu (fun i j hij => ?_) n).2⟩
  by_contra hc
  rw [not_le, abs_lt] at hc
  have h1 := hd i j hij
  rw [Set.disjoint_left] at h1
  refine h1 (a := (max (u i) (u j) + (min (u i) (u j) + r)) / 2) ?_ ?_
  · rcases le_total (u i) (u j) with h | h <;> simp only [h, max_eq_right, max_eq_left, min_eq_left,
      min_eq_right, mem_Ioo] <;> constructor <;> linarith
  · rcases le_total (u i) (u j) with h | h <;> simp only [h, max_eq_right, max_eq_left, min_eq_left,
      min_eq_right, mem_Ioo] <;> constructor <;> linarith

end BugeaudCantorSelfNormal
