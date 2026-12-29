import Conjectures.PisotRajchmanNormality.SelfSim
import Conjectures.PisotRajchmanNormality.Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Function.Floor

/-!
# Characteristic functions of letter sums and concentration

`nrm x` is the distance from `x` to the nearest integer. A pair of letters with different values
makes the characteristic function of a letter smaller than one, and a Fejér sum turns bounds for
finitely many characteristic values into a bound for the mass of short arcs.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

/-- The distance to the nearest integer. -/
noncomputable def nrm (x : ℝ) : ℝ := |x - round x|

lemma nrm_nonneg (x : ℝ) : 0 ≤ nrm x := abs_nonneg _

lemma nrm_le_half (x : ℝ) : nrm x ≤ 1 / 2 := abs_sub_round x

lemma nrm_le (x : ℝ) (n : ℤ) : nrm x ≤ |x - n| := round_le x n

lemma nrm_of_abs_le {x : ℝ} (h : |x| ≤ 1 / 2) : nrm x = |x| := by
  refine le_antisymm (by simpa using nrm_le x 0) ?_
  by_cases h0 : round x = 0
  · simp [nrm, h0]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : |(round x : ℝ)| ≤ nrm x + |x| := by
      calc |(round x : ℝ)| = |-(x - round x) + x| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg]; rfl)
    linarith

lemma nrm_neg (x : ℝ) : nrm (-x) = nrm x := by
  refine le_antisymm ?_ ?_
  · refine (nrm_le (-x) (-round x)).trans (le_of_eq ?_)
    rw [nrm, ← abs_neg]; congr 1; push_cast; ring
  · refine (nrm_le x (-round (-x))).trans (le_of_eq ?_)
    rw [nrm, ← abs_neg]; congr 1; push_cast; ring

lemma measurable_nrm : Measurable nrm := by
  have h : Measurable fun y : ℝ => ((⌊y + 1 / 2⌋ : ℤ) : ℝ) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  have h2 : nrm = fun y => |y - ((⌊y + 1 / 2⌋ : ℤ) : ℝ)| := by
    ext y; rw [nrm, round_eq]
  rw [h2]
  exact continuous_abs.measurable.comp (measurable_id.sub h)

/-- Two unit vectors whose phases differ lose length when added. -/
lemma norm_ex_add_ex_le (a b : ℝ) : ‖ex a + ex b‖ ≤ 2 - 4 * nrm (a - b) ^ 2 := by
  set δ := (a - b) - round (a - b) with hδ
  have h0 : |δ| ≤ 1 / 2 := abs_sub_round _
  have e1 : ex a + ex b = ex (b + δ / 2) * (2 * Real.cos (Real.pi * δ) : ℝ) := by
    have e2 : ex a = ex (b + δ / 2) * ex (δ / 2) := by
      rw [← ex_add, ← ex_add_int (b + δ / 2 + δ / 2) (round (a - b))]; congr 1; rw [hδ]; ring
    have e3 : ex b = ex (b + δ / 2) * ex (-(δ / 2)) := by rw [← ex_add]; congr 1; ring
    rw [e2, e3, ← mul_add]
    congr 1
    rw [ex_eq, ex_eq, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    rw [show 2 * Real.pi * (δ / 2) = Real.pi * δ by ring,
      show 2 * Real.pi * -(δ / 2) = -(Real.pi * δ) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h1 : |Real.pi * δ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have h2 : 0 ≤ Real.cos (Real.pi * δ) := Real.cos_nonneg_of_mem_Icc (abs_le.1 h1)
  have h3 := Real.cos_le_one_sub_mul_cos_sq (h1.trans (by linarith [Real.pi_pos]))
  rw [e1, norm_mul, norm_ex, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h4 : 2 / Real.pi ^ 2 * (Real.pi * δ) ^ 2 = 2 * δ ^ 2 := by field_simp
  rw [h4] at h3
  rw [nrm, sq_abs]; linarith

variable {m : ℕ} {p : Fin m → ℝ}

/-- Loss of a characteristic value from one pair of letters. -/
lemma norm_char_le (hp : Weights p) (θ : Fin m → ℝ) (α β : Fin m) {w : ℝ} (hw0 : 0 ≤ w)
    (hα : w ≤ p α) (hβ : w ≤ p β) :
    ‖∑ k, (p k : ℂ) * ex (θ k)‖ ≤ 1 - 4 * w * nrm (θ β - θ α) ^ 2 := by
  classical
  by_cases hab : α = β
  · subst hab
    rw [sub_self, nrm_of_abs_le (by norm_num)]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [abs_of_pos (hp.pos _), hp.sum]
  let q : Fin m → ℝ := fun k => p k - if k = α ∨ k = β then w else 0
  have hq : ∀ k, 0 ≤ q k := fun k => by
    simp only [q]
    split_ifs with h
    · rcases h with rfl | rfl <;> linarith
    · linarith [hp.pos k]
  have hs : ∀ f : Fin m → ℂ, ∑ k, ((if k = α ∨ k = β then w else 0 : ℝ) : ℂ) * f k
      = w * f α + w * f β := by
    intro f
    rw [← sum_subset (subset_univ {α, β}) fun k _ hk => by
      simp only [mem_insert, mem_singleton] at hk; simp [hk], sum_pair hab]
    simp
  have e1 : ∑ k, (p k : ℂ) * ex (θ k) = ∑ k, (q k : ℂ) * ex (θ k) + w * (ex (θ β) + ex (θ α)) := by
    have := hs fun k => ex (θ k)
    rw [mul_add, add_comm ((w : ℂ) * ex (θ β)), ← this, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [q]; push_cast; ring
  have e2 : ∑ k, q k = 1 - 2 * w := by
    have h := hs fun _ => 1
    have h' : ∑ k, (if k = α ∨ k = β then w else 0) = 2 * w := by
      have : ((∑ k, (if k = α ∨ k = β then w else 0) : ℝ) : ℂ) = ((2 * w : ℝ) : ℂ) := by
        push_cast at h ⊢; simp only [mul_one] at h; rw [h]; ring
      exact_mod_cast this
    simp only [q, sum_sub_distrib, hp.sum, h']
  rw [e1]
  calc _ ≤ ∑ k, q k + w * (2 - 4 * nrm (θ β - θ α) ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
          rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg (hq k)]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
          exact mul_le_mul_of_nonneg_left (norm_ex_add_ex_le _ _) hw0
    _ = _ := by rw [e2]; ring

@[fun_prop]
lemma measurable_len (l : Fin m → ℝ) (n : ℕ) : Measurable fun ω : Code m => len l ω n := by
  unfold len
  exact Finset.measurable_sum _ fun i _ => (measurable_of_finite l).comp (measurable_pi_apply i)

lemma len_splice_add (l : Fin m → ℝ) (ω ω' : Code m) (n i : ℕ) :
    len l (splice ω n ω') (n + i) = len l ω n + len l ω' i := by
  unfold len
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [splice_lt (mem_range.1 hk)]
  · exact sum_congr rfl fun k _ => by rw [splice_add]

/-- The integral over a code as an iterated integral over a prefix and a tail. -/
lemma integral_splice (hp : Weights p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : Code m → ℕ} (hτ : Stopping τ) {F : Code m → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ ω, F ω ∂codeLaw p = ∫ ω, ∫ ω', F (splice ω (τ ω) ω') ∂codeLaw p ∂codeLaw p := by
  have h1 := hp.isProbabilityMeasure_code
  conv_lhs => rw [← map_splice_stopping hp hτ]
  rw [integral_map (measurable_splice_stopping hτ).aemeasurable hF.aestronglyMeasurable,
    integral_prod]
  exact Integrable.of_bound
    (hF.comp_measurable (measurable_splice_stopping hτ)).aestronglyMeasurable C
    (ae_of_all _ fun z => hC _)

lemma stopping_const (n : ℕ) : Stopping fun _ : Code m => n := fun _ _ _ => rfl

/-- The characteristic function of a letter sum. -/
lemma integral_ex_len (hp : Weights p) (l : Fin m → ℝ) (θ : ℝ) (n : ℕ) :
    ∫ ω, ex (θ * len l ω n) ∂codeLaw p = (∑ k, (p k : ℂ) * ex (θ * l k)) ^ n := by
  have h1 := hp.isProbabilityMeasure_code
  have h2 := hp.isProbabilityMeasure
  induction n with
  | zero => simp [len]
  | succ n ih =>
    have hm : Measurable fun ω : Code m => ex (θ * len l ω (n + 1)) :=
      continuous_ex.measurable.comp ((measurable_len l (n + 1)).const_mul θ)
    rw [integral_splice hp (stopping_const n) hm.stronglyMeasurable (C := 1)
      fun ω => (norm_ex _).le]
    have e1 : ∀ ω ω' : Code m, ex (θ * len l (splice ω n ω') (n + 1))
        = ex (θ * len l ω n) * ex (θ * l (ω' 0)) := by
      intro ω ω'
      rw [len_splice_add, mul_add, ex_add]; simp [len]
    simp only [e1]
    have e2 : ∫ ω' : Code m, ex (θ * l (ω' 0)) ∂codeLaw p = ∑ k, (p k : ℂ) * ex (θ * l k) := by
      have e4 := integral_map (μ := codeLaw p) (φ := fun ω' : Code m => ω' 0)
        (measurable_pi_apply 0).aemeasurable (f := fun j => ex (θ * l j))
        (measurable_of_finite _).aestronglyMeasurable
      rw [← e4, codeLaw, (measurePreserving_eval_infinitePi (fun _ => letterLaw p) 0).map_eq,
        integral_letterLaw hp]
      exact sum_congr rfl fun k _ => by rw [Complex.real_smul]
    simp only [integral_const_mul, e2]
    rw [integral_mul_const, ih, pow_succ]

/-- Decay of the characteristic function of a letter sum. -/
lemma norm_integral_ex_len_le (hp : Weights p) (l : Fin m → ℝ) (θ : ℝ) (n : ℕ) (α β : Fin m)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : ∀ k, w ≤ p k) :
    ‖∫ ω, ex (θ * len l ω n) ∂codeLaw p‖
      ≤ Real.exp (-(4 * w * n * nrm (θ * (l β - l α)) ^ 2)) := by
  rw [integral_ex_len hp, norm_pow]
  have h1 := norm_char_le hp (fun k => θ * l k) α β hw0 (hw α) (hw β)
  rw [← mul_sub] at h1
  have h2 : 1 - 4 * w * nrm (θ * (l β - l α)) ^ 2
      ≤ Real.exp (-(4 * w * nrm (θ * (l β - l α)) ^ 2)) := by
    linarith [Real.add_one_le_exp (-(4 * w * nrm (θ * (l β - l α)) ^ 2))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) n).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; ring

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma re_ex (t : ℝ) : (ex t).re = Real.cos (2 * Real.pi * t) := by
  rw [ex_eq, Complex.exp_ofReal_mul_I_re]

/-- **Fejér concentration.** The mass of a short arc from characteristic values. -/
lemma measureReal_nrm_le {X : Ω → ℝ} (hX : Measurable X) {H : ℕ} (hH : 0 < H) {ρ : ℕ → ℝ}
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρ : ∀ h, 1 ≤ h → h < H → ‖∫ ω, ex (h * X ω) ∂P‖ ≤ ρ h) (x : ℝ) :
    P.real {ω | nrm (X ω - x) ≤ 1 / (6 * H)} ≤ 4 / H * (1 + 2 * ∑ h ∈ range H, ρ h) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  let A : Ω → ℂ := fun ω => ∑ k ∈ range H, ex (k * (X ω - x))
  have hexm : ∀ c : ℝ, Measurable fun ω => ex (c * (X ω - x)) := fun c =>
    continuous_ex.measurable.comp ((hX.sub_const x).const_mul c)
  have hAm : Measurable A := Finset.measurable_sum _ fun k _ => hexm k
  have hAb : ∀ ω, ‖A ω‖ ≤ H := fun ω => (norm_sum_le_of_le _ fun k _ => (norm_ex _).le).trans (by simp)
  -- the event
  have hev : ∀ ω, nrm (X ω - x) ≤ 1 / (6 * H) → (H : ℝ) ^ 2 / 4 ≤ ‖A ω‖ ^ 2 := by
    intro ω hω
    have h1 : (H : ℝ) / 2 ≤ (A ω).re := by
      simp only [A, Complex.re_sum]
      calc (H : ℝ) / 2 = ∑ _k ∈ range H, (1 / 2 : ℝ) := by simp; ring
        _ ≤ _ := sum_le_sum fun k hk => ?_
      set δ := (X ω - x) - round (X ω - x) with hδ
      have h2 : ex (k * (X ω - x)) = ex (k * δ) := by
        rw [← ex_add_int (k * δ) (k * round (X ω - x))]; congr 1; rw [hδ]; push_cast; ring
      rw [h2, re_ex, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * _)]
      have hk' : (k : ℝ) ≤ H := by exact_mod_cast (mem_range.1 hk).le
      have h3 : |2 * Real.pi * (k * δ)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, Nat.abs_cast]
        have h4 : |δ| ≤ 1 / (6 * H) := hω
        calc _ ≤ 2 * Real.pi * (H * (1 / (6 * H))) := by gcongr
          _ = _ := by field_simp; norm_num
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
    have h2 := h1.trans (Complex.re_le_norm _)
    nlinarith
  -- the second moment
  have hρ' : ∀ k l : ℕ, k < H → l < H → k ≠ l →
      ‖∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P‖ ≤ ρ (max k l - min k l) := by
    have key : ∀ h : ℕ, 1 ≤ h → h < H → ‖∫ ω, ex ((h : ℝ) * (X ω - x)) ∂P‖ ≤ ρ h := by
      intro h h1 h2
      have : ∀ ω, ex ((h : ℝ) * (X ω - x)) = ex (-(h * x)) * ex (h * X ω) := fun ω => by
        rw [← ex_add]; congr 1; ring
      simp only [this, integral_const_mul, norm_mul, norm_ex, one_mul]
      exact hρ h h1 h2
    intro k l hk hl hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      have h3 := key (l - k) (by omega) (by omega)
      rw [Nat.cast_sub h.le] at h3
      have : ∀ ω, ex (((k : ℝ) - l) * (X ω - x)) = starRingEnd ℂ (ex (((l : ℝ) - k) * (X ω - x))) :=
        fun ω => by rw [← ex_neg]; congr 1; ring
      simp only [this]
      rw [integral_conj, RCLike.norm_conj]; exact h3
    · rw [max_eq_left h.le, min_eq_right h.le]
      have h3 := key (k - l) (by omega) (by omega)
      rwa [Nat.cast_sub h.le] at h3
  have hrow : ∀ k, k < H → ∑ l ∈ range H, ‖∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P‖
      ≤ 1 + 2 * ∑ h ∈ range H, ρ h := by
    intro k hk
    have e0 : range H = (range k ∪ {k}) ∪ Ico (k + 1) H := by
      ext i; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
    have h1 : ∑ l ∈ range k, ‖∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P‖ ≤ ∑ h ∈ range H, ρ h := by
      calc _ ≤ ∑ l ∈ range k, ρ (k - l) := sum_le_sum fun l hl => by
            have hl := mem_range.1 hl
            have := hρ' k l hk (by omega) (by omega)
            rwa [max_eq_left hl.le, min_eq_right hl.le] at this
        _ = ∑ h ∈ (range k).image (fun l => k - l), ρ h := by
            rw [sum_image]; intro a ha b hb hab
            have := mem_range.1 ha; have := mem_range.1 hb
            simp only at hab; omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun h hh => by
            simp only [mem_image, mem_range] at hh ⊢; omega) fun h _ _ => hρ0 h
    have h2 : ∑ l ∈ Ico (k + 1) H, ‖∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P‖
        ≤ ∑ h ∈ range H, ρ h := by
      calc _ ≤ ∑ l ∈ Ico (k + 1) H, ρ (l - k) := sum_le_sum fun l hl => by
            have hl := mem_Ico.1 hl
            have := hρ' k l hk (by omega) (by omega)
            rwa [max_eq_right (by omega), min_eq_left (by omega)] at this
        _ = ∑ h ∈ (Ico (k + 1) H).image (fun l => l - k), ρ h := by
            rw [sum_image]; intro a ha b hb hab
            have := mem_Ico.1 ha; have := mem_Ico.1 hb
            simp only at hab; omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun h hh => by
            simp only [mem_image, mem_Ico, mem_range] at hh ⊢; omega) fun h _ _ => hρ0 h
    set T := ∑ h ∈ range H, ρ h
    rw [e0, sum_union (disjoint_left.2 fun i => by
      simp only [mem_union, mem_range, mem_singleton, mem_Ico]; omega),
      sum_union (disjoint_left.2 fun i => by simp only [mem_range, mem_singleton]; omega)]
    have h3 : ∑ l ∈ {k}, ‖∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P‖ = 1 := by simp
    linarith
  have hsq : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ H * (1 + 2 * ∑ h ∈ range H, ρ h) := by
    have e1 : ((∫ ω, ‖A ω‖ ^ 2 ∂P : ℝ) : ℂ)
        = ∑ k ∈ range H, ∑ l ∈ range H, ∫ ω, ex (((k : ℝ) - l) * (X ω - x)) ∂P := by
      rw [← integral_complex_ofReal]
      have : ∀ ω, ((‖A ω‖ ^ 2 : ℝ) : ℂ)
          = ∑ k ∈ range H, ∑ l ∈ range H, ex (((k : ℝ) - l) * (X ω - x)) := by
        intro ω
        push_cast
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [← ex_neg, ← ex_add]; congr 1; ring
      have hi : ∀ c : ℝ, Integrable (fun ω => ex (c * (X ω - x))) P := fun c =>
        Integrable.of_bound (hexm c).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_ex _).le)
      simp only [this]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi _]
      exact sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hi _
    have e2 := le_abs_self (∫ ω, ‖A ω‖ ^ 2 ∂P)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1] at e2
    refine e2.trans ((norm_sum_le_of_le _ fun k hk =>
      (norm_sum_le _ _).trans (hrow k (mem_range.1 hk))).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hE : MeasurableSet {ω | nrm (X ω - x) ≤ 1 / (6 * H)} := by
    exact measurableSet_le (measurable_nrm.comp (hX.sub_const x)) measurable_const
  have hAi : Integrable (fun ω => ‖A ω‖ ^ 2) P :=
    Integrable.of_bound (hAm.norm.pow_const 2).aestronglyMeasurable ((H : ℝ) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hAb ω) 2)
  have h5 : (H : ℝ) ^ 2 / 4 * P.real {ω | nrm (X ω - x) ≤ 1 / (6 * H)} ≤ ∫ ω, ‖A ω‖ ^ 2 ∂P := by
    calc _ = ∫ _ω in {ω | nrm (X ω - x) ≤ 1 / (6 * H)}, (H : ℝ) ^ 2 / 4 ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | nrm (X ω - x) ≤ 1 / (6 * H)}, ‖A ω‖ ^ 2 ∂P :=
          setIntegral_mono_on (integrable_const _).integrableOn hAi.integrableOn hE hev
      _ ≤ _ := setIntegral_le_integral hAi (ae_of_all _ fun ω => by
          simp only [Pi.zero_apply]; positivity)
  have h6 := h5.trans hsq
  set S := 1 + 2 * ∑ h ∈ range H, ρ h
  rw [div_mul_eq_mul_div, le_div_iff₀ hH']
  have h7 : (H : ℝ) * (P.real {ω | nrm (X ω - x) ≤ 1 / (6 * H)} * H) ≤ H * (4 * S) := by
    linarith
  exact le_of_mul_le_mul_left h7 hH'

end

/-- **Concentration of small letter errors.** If two letters have values at distance `d`, the sum of
`L` letters gives mass `O(1 / √L)` to every interval of length `C₁ d`. -/
lemma exists_concentration {w C₁ : ℝ} (hw0 : 0 < w) (hC₁ : 1 ≤ C₁) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {m : ℕ} {p : Fin m → ℝ} (_ : Weights p) (_ : ∀ k, w ≤ p k)
      (D : Fin m → ℝ) (α β : Fin m) (d : ℝ) (_ : 0 < d) (_ : |D β - D α| = d) (L : ℕ) (_ : 0 < L)
      (x : ℝ), (codeLaw p).real {ω | x ≤ len D ω L ∧ len D ω L ≤ x + C₁ * d} ≤ C₂ / √L := by
  set a₀ := √w / (3 * C₁) with ha₀
  have ha0 : 0 < a₀ := by positivity
  have hr1 : Real.exp (-(2 * a₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set S := Real.exp 1 * (1 - Real.exp (-(2 * a₀)))⁻¹ with hS
  have hS0 : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (by linarith))
  refine ⟨4 * (1 + 2 * S), by positivity, ?_⟩
  intro m p hp hw D α β d hd hαβ L hL x
  have h1 := hp.isProbabilityMeasure_code
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL'
  set H := ⌈√L⌉₊ with hH
  have hH1 : √L ≤ H := Nat.le_ceil _
  have hH2 : (H : ℝ) ≤ 2 * √L := by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg L)]
  have hH0 : (0 : ℝ) < H := by linarith
  have hHpos : 0 < H := by exact_mod_cast hH0
  set lam := 1 / (3 * C₁ * d * H) with hlam
  have hl0 : 0 < lam := by positivity
  let ρ : ℕ → ℝ := fun h => Real.exp 1 * Real.exp (-(2 * a₀)) ^ h
  have hρ : ∀ h : ℕ, 1 ≤ h → h < H →
      ‖∫ ω, ex (h * (lam * len D ω L)) ∂codeLaw p‖ ≤ ρ h := by
    intro h h1 h2
    have h2' : (h : ℝ) ≤ H := by exact_mod_cast h2.le
    simp only [← mul_assoc]
    refine (norm_integral_ex_len_le hp D (h * lam) L α β hw0.le hw).trans ?_
    have h3 : |h * lam * (D β - D α)| = h * lam * d := by
      rw [abs_mul, hαβ, abs_of_nonneg (by positivity)]
    have h4 : h * lam * d ≤ 1 / 2 := by
      calc _ ≤ H * lam * d := by gcongr
        _ = 1 / (3 * C₁) := by rw [hlam]; field_simp
        _ ≤ 1 / 2 := by
            refine one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [nrm_of_abs_le (h3 ▸ h4), h3]
    simp only [ρ]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h5 : (a₀ * h) ^ 2 ≤ 4 * w * L * (h * lam * d) ^ 2 := by
      have e1 : 4 * w * L * (h * lam * d) ^ 2 = (2 * √w * √L * (h * lam * d)) ^ 2 := by
        rw [mul_pow (2 * √w * √L), mul_pow (2 * √w), mul_pow 2, Real.sq_sqrt hw0.le,
          Real.sq_sqrt (by positivity)]; ring
      rw [e1]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have e2 : 2 * √w * √L * (h * lam * d) = a₀ * h * (2 * √L / H) := by
        rw [hlam, ha₀]; field_simp
      rw [e2]
      refine le_mul_of_one_le_right (by positivity) ?_
      rwa [one_le_div hH0]
    nlinarith [sq_nonneg (a₀ * h - 1)]
  have key := measureReal_nrm_le (P := codeLaw p) (X := fun ω => lam * len D ω L)
    ((measurable_len D L).const_mul lam) hHpos (ρ := ρ) (fun h => by positivity) hρ
    (lam * (x + C₁ * d / 2))
  have hsum : ∑ h ∈ range H, ρ h ≤ S := by
    simp only [ρ, ← mul_sum, hS]
    gcongr
    exact Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr1) |>.trans
      (tsum_geometric_of_lt_one (Real.exp_pos _).le hr1).le
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (key.trans ?_)
  · obtain ⟨h3, h4⟩ := hω
    refine (nrm_le _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, ← mul_sub, abs_mul, abs_of_pos hl0]
    have h5 : |len D ω L - (x + C₁ * d / 2)| ≤ C₁ * d / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ lam * (C₁ * d / 2) := by gcongr
      _ = _ := by rw [hlam]; field_simp; norm_num
  · rw [div_mul_eq_mul_div]
    gcongr

end EffectiveSelfSimilarNormality
