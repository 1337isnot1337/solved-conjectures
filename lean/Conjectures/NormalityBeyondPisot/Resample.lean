import Conjectures.NormalityBeyondPisot.Entropy
import Conjectures.NormalityBeyondPisot.Fiber
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# One step of the resampling criterion

The entropy of the first coordinate at the scale `2 ^ (-n)` when the second coordinate is
replaced and the slope `κ b ^ t` is almost independent of the observed cells.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The uniform probability on `[0, l]`. -/
noncomputable def unif (l : ℝ) : Measure ℝ := (ENNReal.ofReal l)⁻¹ • volume.restrict (Icc 0 l)

lemma isProbabilityMeasure_unif {l : ℝ} (hl : 0 < l) : IsProbabilityMeasure (unif l) := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using hl) ENNReal.ofReal_ne_top]

section phase

variable {b κ l : ℝ}

/-- The constant in the estimate for a common projection. -/
noncomputable def phaseC (b κ l : ℝ) : ℝ := 3 + 8 * (1 + |κ| * b ^ l) / (l * |κ| * log b)

lemma phaseC_pos (hb : 1 < b) (hκ : κ ≠ 0) (hl : 0 < l) : 0 < phaseC b κ l := by
  have := Real.log_pos hb
  have := abs_pos.2 hκ
  have : 0 < b ^ l := Real.rpow_pos_of_pos (by linarith) _
  unfold phaseC; positivity

lemma log_mul_sub_le (hb : 1 < b) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    log b * (t - s) ≤ b ^ t - b ^ s := by
  have hb0 : 0 < b := by linarith
  have h1 : 1 ≤ b ^ s := Real.one_le_rpow hb.le hs
  have h2 : log b * (t - s) + 1 ≤ b ^ (t - s) := by
    rw [Real.rpow_def_of_pos hb0]; exact Real.add_one_le_exp _
  have h3 : b ^ t = b ^ s * b ^ (t - s) := by rw [← Real.rpow_add hb0]; congr 1; ring
  have h4 : 0 ≤ log b * (t - s) := mul_nonneg (Real.log_pos hb).le (by linarith)
  rw [h3]; nlinarith

/-- Two different pairs have a common projection only for a small set of phases. -/
lemma phase_match_le (hb : 1 < b) (hκ : κ ≠ 0) (hl : 0 < l) (d₁ d₂ : ℤ) :
    (unif l).real {t | |(d₁ : ℝ) + κ * b ^ t * d₂| < 1}
      ≤ phaseC b κ l / (1 + max |d₁| |d₂| : ℤ) := by
  have := isProbabilityMeasure_unif hl
  have hb0 : 0 < b := by linarith
  have hlog := Real.log_pos hb
  have hκ' := abs_pos.2 hκ
  set s : ℝ := |κ| * b ^ l with hs
  have hs0 : 0 < s := mul_pos hκ' (Real.rpow_pos_of_pos hb0 _)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, max |d₁| |d₂| = r :=
    Int.eq_ofNat_of_zero_le (le_max_of_le_left (abs_nonneg _))
  have h1r : |(d₁ : ℝ)| ≤ r := by exact_mod_cast hr ▸ le_max_left |d₁| |d₂|
  have h2r : |(d₂ : ℝ)| ≤ r := by exact_mod_cast hr ▸ le_max_right |d₁| |d₂|
  have hC : 3 ≤ phaseC b κ l := by
    unfold phaseC; rw [← hs]; have : 0 ≤ 8 * (1 + s) / (l * |κ| * log b) := by positivity
    linarith
  rw [hr]; push_cast
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have h3' : (r : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 h3
    have := measureReal_le_one (μ := unif l) (s := {t | |(d₁ : ℝ) + κ * b ^ t * d₂| < 1})
    nlinarith [measureReal_nonneg (μ := unif l) (s := {t | |(d₁ : ℝ) + κ * b ^ t * d₂| < 1})]
  have h3' : (3 : ℝ) ≤ r := by exact_mod_cast h3
  have hslope : ∀ t ∈ Icc (0 : ℝ) l, |κ * b ^ t| ≤ s := fun t ht => by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 t)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb.le ht.2) hκ'.le
  set M : Set ℝ := {t | |(d₁ : ℝ) + κ * b ^ t * d₂| < 1} with hM
  have hreal : (unif l).real M = l⁻¹ * (volume (M ∩ Icc 0 l)).toReal := by
    rw [Measure.real, unif, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hl.le, Measure.restrict_apply' measurableSet_Icc]
  rcases le_or_gt (|(d₂ : ℝ)| * (2 * (1 + s))) r with h | h
  · -- the slope is too small for a match
    have hempty : M ∩ Icc 0 l = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, hM, mem_ofPred_eq]
      intro h4 ht
      exfalso
      have h5 : |κ * b ^ t * d₂| ≤ r / 2 := by
        rw [abs_mul]
        calc _ ≤ s * |(d₂ : ℝ)| := mul_le_mul_of_nonneg_right (hslope t ht) (abs_nonneg _)
          _ ≤ r / 2 := by nlinarith [abs_nonneg (d₂ : ℝ)]
      have h6 : |(d₁ : ℝ)| = r := by
        have : (max |(d₁ : ℝ)| |(d₂ : ℝ)|) = r := by exact_mod_cast hr
        rcases max_choice |(d₁ : ℝ)| |(d₂ : ℝ)| with h7 | h7
        · rw [← h7, this]
        · rw [this] at h7; rw [← h7] at h; nlinarith
      have := abs_sub_abs_le_abs_sub (d₁ : ℝ) (-(κ * b ^ t * d₂))
      rw [abs_neg, sub_neg_eq_add, h6] at this
      linarith
    rw [hreal, hempty]; simp; linarith
  · have hd2 : 0 < |(d₂ : ℝ)| := by
      by_contra h4
      have : |(d₂ : ℝ)| = 0 := le_antisymm (not_lt.1 h4) (abs_nonneg _)
      rw [this, zero_mul] at h; linarith
    set D : ℝ := 2 / (|(d₂ : ℝ)| * |κ| * log b) with hD
    have hD0 : 0 < D := by positivity
    have hvol : volume (M ∩ Icc 0 l) ≤ ENNReal.ofReal D := by
      refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t ht u hu => ?_)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have key : ∀ t u : ℝ, t ∈ M ∩ Icc 0 l → u ∈ M ∩ Icc 0 l → t ≤ u → u - t ≤ D := by
        intro t u ht hu htu
        have h4 := log_mul_sub_le hb ht.2.1 htu
        have h5 : |κ| * (b ^ u - b ^ t) * |(d₂ : ℝ)| ≤ 2 := by
          have e : |κ| * (b ^ u - b ^ t) * |(d₂ : ℝ)|
              = |((d₁ : ℝ) + κ * b ^ u * d₂) - (d₁ + κ * b ^ t * d₂)| := by
            rw [show ((d₁ : ℝ) + κ * b ^ u * d₂) - (d₁ + κ * b ^ t * d₂)
              = κ * (b ^ u - b ^ t) * d₂ by ring, abs_mul, abs_mul,
              abs_of_nonneg (a := b ^ u - b ^ t)]
            exact (mul_nonneg hlog.le (by linarith)).trans h4
          rw [e]
          have h6 : |(d₁ : ℝ) + κ * b ^ u * d₂| < 1 := hu.1
          have h7 : |(d₁ : ℝ) + κ * b ^ t * d₂| < 1 := ht.1
          exact (abs_sub _ _).trans (by linarith)
        rw [hD, le_div_iff₀ (by positivity)]
        calc _ = |κ| * (log b * (u - t)) * |(d₂ : ℝ)| := by ring
          _ ≤ |κ| * (b ^ u - b ^ t) * |(d₂ : ℝ)| := by gcongr
          _ ≤ 2 := h5
      rcases le_total t u with h4 | h4
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key t u ht hu h4
      · rw [abs_of_nonneg (by linarith)]; exact key u t hu ht h4
    have h4 : (volume (M ∩ Icc 0 l)).toReal ≤ D :=
      ENNReal.toReal_le_of_le_ofReal hD0.le hvol
    have h5 : D * |(d₂ : ℝ)| = 2 / (|κ| * log b) := by rw [hD]; field_simp
    have h6 : D * r ≤ 4 * (1 + s) / (|κ| * log b) := by
      calc D * r ≤ D * (|(d₂ : ℝ)| * (2 * (1 + s))) := mul_le_mul_of_nonneg_left h.le hD0.le
        _ = D * |(d₂ : ℝ)| * (2 * (1 + s)) := by ring
        _ = _ := by rw [h5]; ring
    rw [hreal]
    calc l⁻¹ * (volume (M ∩ Icc 0 l)).toReal * (1 + r) ≤ l⁻¹ * D * (2 * r) := by
          gcongr; linarith
      _ = l⁻¹ * 2 * (D * r) := by ring
      _ ≤ l⁻¹ * 2 * (4 * (1 + s) / (|κ| * log b)) := by gcongr
      _ = 8 * (1 + s) / (l * |κ| * log b) := by field_simp; ring
      _ ≤ _ := by unfold phaseC; rw [← hs]; linarith

end phase

/-- Triples of cells of length `2 ^ (-n)`. -/
abbrev Tri (n : ℕ) := Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1)

/-- The projection of a triple of cells for the slope `s`, in units of `2 ^ (-n)`. -/
noncomputable def proj {n : ℕ} (s : ℝ) (g : Tri n) : ℤ :=
  ⌊((g.1 : ℕ) : ℝ) + s * (((g.2.2 : ℕ) : ℝ) - ((g.2.1 : ℕ) : ℝ))⌋

/-- An integer as an element of `Fin (2 * B + 1)`, centred at `0`. -/
def clip (B : ℕ) (j : ℤ) : Fin (2 * B + 1) :=
  ⟨min (j + B).toNat (2 * B), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma clip_val {B : ℕ} {j : ℤ} (h : |j| ≤ B) : ((clip B j : ℕ) : ℤ) - B = j := by
  have := abs_le.1 h
  simp only [clip]; omega

lemma proj_match {n : ℕ} {s : ℝ} {g g' : Tri n} (h : proj s g = proj s g') :
    |((du g g' : ℤ) : ℝ) + s * (dv g g' : ℤ)| < 1 := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  convert! this using 2
  unfold du dv; push_cast; ring

section step

variable {Ω : Type*} {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The conditional law of a function of a finite observable and of known quantities. -/
lemma cp_fun {G J : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] (hm : m ≤ mΩ) {W : Ω → G}
    (hW : Measurable W) {F : Ω → G → J} (hF : ∀ g, Measurable[m] fun ω => F ω g) {A : Set Ω}
    (hA : MeasurableSet A) (j : J) :
    ∀ᵐ ω ∂P, cp P m ({ω | F ω (W ω) = j} ∩ A) ω
      = ∑ g, if F ω g = j then cp P m (W ⁻¹' {g} ∩ A) ω else 0 := by
  classical
  have hE : ∀ g, MeasurableSet (W ⁻¹' {g} ∩ A) := fun g => (hW (measurableSet_singleton g)).inter hA
  have hS : ∀ g, MeasurableSet[m] {ω | F ω g = j} := fun g => hF g (measurableSet_singleton j)
  have e : ({ω | F ω (W ω) = j} ∩ A).indicator (fun _ => (1 : ℝ))
      = ∑ g, ({ω | F ω g = j}.indicator fun _ => (1 : ℝ))
        * (W ⁻¹' {g} ∩ A).indicator fun _ => (1 : ℝ) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (W ω) (fun g _ hg => by
      rw [Pi.mul_apply, indicator_of_notMem (s := W ⁻¹' {g} ∩ A)
        (fun h => hg (by simpa using h.1.symm)), mul_zero]) (by simp)]
    by_cases h1 : F ω (W ω) = j <;> by_cases h2 : ω ∈ A <;> simp [h1, h2, indicator]
  have hi : ∀ g, Integrable (({ω | F ω g = j}.indicator fun _ => (1 : ℝ))
        * (W ⁻¹' {g} ∩ A).indicator fun _ => (1 : ℝ)) P := fun g => by
    refine ((integrable_ind (hE g)).indicator (hm _ (hS g))).congr (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ {ω | F ω g = j}
    · rw [indicator_of_mem h, Pi.mul_apply, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, Pi.mul_apply, indicator_of_notMem h, zero_mul]
  have h1 := condExp_finsetSum (μ := P) (s := Finset.univ) (fun g _ => hi g) m
  have h2 : ∀ g, _ := fun g => condExp_mul_of_aestronglyMeasurable_left (μ := P) (m := m)
    (stronglyMeasurable_const.indicator (hS g)).aestronglyMeasurable (hi g) (integrable_ind (hE g))
  filter_upwards [h1, ae_all_iff.2 h2] with ω h3 h4
  rw [cp, e, h3, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h4 g, Pi.mul_apply]
  by_cases h : F ω g = j <;> simp [h, cp, indicator]

/-- The number of bits lost on an event. -/
lemma loss_le {N : ℕ} (hN : 0 < N) {ν a : Fin N → ℝ} (ha0 : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ ν u) :
    ∑ u, (ν u - a u) * -log (ν u) ≤ (∑ u, (ν u - a u)) * log N + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ u, (ν u - a u) * -log (ν u) ≤ (ν u - a u) * log N + (N : ℝ)⁻¹ := fun u => by
    rcases ((ha0 u).trans (ha u)).eq_or_lt with h | h
    · rw [← h]; simp; have := ha u; have := ha0 u
      rw [← h] at *; rw [show a u = 0 by linarith]; simp
    · have h2 := Real.log_le_sub_one_of_pos (x := (ν u * N)⁻¹) (by positivity)
      rw [Real.log_inv, Real.log_mul h.ne' hN'.ne'] at h2
      have h3 : -log (ν u) ≤ log N + (ν u * N)⁻¹ := by linarith
      calc _ ≤ (ν u - a u) * (log N + (ν u * N)⁻¹) :=
            mul_le_mul_of_nonneg_left h3 (by linarith [ha u])
        _ = (ν u - a u) * log N + (ν u - a u) * (ν u * N)⁻¹ := by ring
        _ ≤ (ν u - a u) * log N + ν u * (ν u * N)⁻¹ := by
            gcongr; linarith [ha0 u]
        _ = _ := by field_simp
  calc _ ≤ ∑ u, ((ν u - a u) * log N + (N : ℝ)⁻¹) := Finset.sum_le_sum fun u _ => h1 u
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']

omit [IsProbabilityMeasure P] in
lemma ae_mem_Icc_of_map {t : Ω → ℝ} (ht : Measurable t) {l : ℝ} (htl : P.map t = unif l) :
    ∀ᵐ ω ∂P, t ω ∈ Icc 0 l := by
  have h : ∀ᵐ x ∂(P.map t), x ∈ Icc 0 l := by
    rw [htl, unif]; exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  exact ae_of_ae_map ht.aemeasurable h

lemma abs_proj_le {n : ℕ} {s s₀ : ℝ} (h : |s| ≤ s₀) (g : Tri n) :
    |proj s g| ≤ (⌈(2 : ℝ) ^ n * (1 + s₀)⌉₊ + 1 : ℕ) := by
  have h1 : ((g.1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 g.1.2
  have h2 : ((g.2.1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 g.2.1.2
  have h3 : ((g.2.2 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 g.2.2.2
  have p1 : (0 : ℝ) ≤ (g.1 : ℕ) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ (g.2.1 : ℕ) := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ (g.2.2 : ℕ) := Nat.cast_nonneg _
  set y := ((g.1 : ℕ) : ℝ) + s * (((g.2.2 : ℕ) : ℝ) - ((g.2.1 : ℕ) : ℝ)) with hy
  have h4 : |y| ≤ 2 ^ n * (1 + s₀) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg p1]
    have h5 : |((g.2.2 : ℕ) : ℝ) - ((g.2.1 : ℕ) : ℝ)| ≤ 2 ^ n := abs_le.2 ⟨by linarith, by linarith⟩
    have := mul_le_mul h h5 (abs_nonneg _) ((abs_nonneg _).trans h)
    linarith
  have h5 := h4.trans (Nat.le_ceil _)
  have h6 := abs_le.1 h5
  rw [proj, ← hy, abs_le]
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · have : ((⌊y⌋ : ℤ) : ℝ) ≤ ((⌈(2 : ℝ) ^ n * (1 + s₀)⌉₊ + 1 : ℕ) : ℤ) := by
      push_cast; linarith [Int.floor_le y]
    exact_mod_cast this

/-- What has probability zero given less has probability zero given more. -/
lemma cp_eq_zero (hmm : m ≤ m') (hm' : m' ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E) :
    ∀ᵐ ω ∂P, cp P m E ω = 0 → cp P m' E ω = 0 := by
  have hm := hmm.trans hm'
  have hZ : MeasurableSet[m] {ω | cp P m E ω = 0} :=
    stronglyMeasurable_cp.measurable (measurableSet_singleton 0)
  have h1 := integral_mul_cp_le (P := P) hmm hm' hE
    (φ := {ω | cp P m E ω = 0}.indicator fun _ => (1 : ℝ))
    (stronglyMeasurable_const.indicator hZ) (integrable_ind (hm _ hZ))
  have h2 : ∫ ω, {ω | cp P m E ω = 0}.indicator (fun _ => (1 : ℝ)) ω * cp P m E ω ∂P = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans (integral_zero _ _)
    by_cases h : ω ∈ {ω | cp P m E ω = 0}
    · have : cp P m E ω = 0 := h
      simp [this]
    · simp [indicator_of_notMem h]
  rw [h2, integral_eq_zero_iff_of_nonneg_ae] at h1
  · filter_upwards [h1] with ω h h0
    rw [indicator_of_mem (show ω ∈ {ω | cp P m E ω = 0} from h0), one_mul] at h; exact h
  · filter_upwards [cp_nonneg (P := P) (m := m') (E := E)] with ω h
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) h
  · refine ((integrable_cp (P := P) (m := m') (E := E)).indicator (hm _ hZ)).congr
      (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ {ω | cp P m E ω = 0}
    · simp only [indicator_of_mem h, one_mul]
    · simp only [indicator_of_notMem h, zero_mul]

/-- The tower property for a logarithmic weight. -/
lemma tower_log (hmm : m ≤ m') (hm' : m' ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E) {q : Ω → ℝ}
    (hq : Measurable[m] q) (h : ∀ᵐ ω ∂P, cp P m E ω ≤ q ω ∧ q ω ≤ 1) :
    Integrable (fun ω => cp P m E ω * log (q ω)) P ∧
    Integrable (fun ω => cp P m' E ω * log (q ω)) P ∧
      ∫ ω, cp P m' E ω * log (q ω) ∂P = ∫ ω, cp P m E ω * log (q ω) ∂P := by
  have hm := hmm.trans hm'
  have hφ : Measurable[m] fun ω => |log (q ω)| := 
    continuous_abs.measurable.comp (Real.measurable_log.comp hq)
  have hi : Integrable (fun ω => |log (q ω)| * cp P m E ω) P := by
    refine Integrable.of_bound ((hφ.mono hm le_rfl).mul (measurable_cp hm)).aestronglyMeasurable 1 ?_
    filter_upwards [h, cp_nonneg (P := P) (m := m) (E := E)] with ω h1 h2
    have h3 := negMulLog_mem (h2.trans h1.1) h1.2
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) h2)]
    calc _ ≤ |log (q ω)| * q ω := mul_le_mul_of_nonneg_left h1.1 (abs_nonneg _)
      _ = negMulLog (q ω) := by
          rw [abs_of_nonpos (Real.log_nonpos (h2.trans h1.1) h1.2), negMulLog]; ring
      _ ≤ 1 := h3.2
  obtain ⟨h1, h2⟩ := integral_mul_cp_of_nonneg hmm hm' hE hφ (fun _ => abs_nonneg _) hi
  have e : ∀ m₂ : MeasurableSpace Ω, (fun ω => cp P m₂ E ω * log (q ω))
      =ᵐ[P] fun ω => -(|log (q ω)| * cp P m₂ E ω) := fun m₂ => by
    filter_upwards [h, cp_nonneg (P := P) (m := m) (E := E)] with ω h1 h2
    rw [abs_of_nonpos (Real.log_nonpos (h2.trans h1.1) h1.2)]; ring
  refine ⟨hi.neg.congr (e m).symm, h1.neg.congr (e m').symm, ?_⟩
  rw [integral_congr_ae (e m), integral_congr_ae (e m'), integral_neg, integral_neg, h2]

/-- The entropy of the projected cell, restricted to an event. -/
lemma entropy_proj_le {n c B : ℕ} (hmm : m ≤ m') (hm' : m' ≤ mΩ) {G : Ω → Tri n} (hG : Measurable G)
    {U' : Ω → Fin (2 ^ n + 1)} (hU' : Measurable U') {A : Set Ω} (hA : MeasurableSet A)
    {j : Ω → Tri n → ℤ} (hj : ∀ g, Measurable[m'] fun ω => j ω g)
    (hc : ∀ᵐ ω ∂P, |j ω (G ω) - ((U' ω : ℕ) : ℤ)| ≤ c) :
    ∫ ω, ∑ i, negMulLog (∑ g, if clip B (j ω g) = i then cp P m' (G ⁻¹' {g} ∩ A) ω else 0) ∂P
      ≤ H P m U' + log (2 * c + 1) + log 2 := by
  classical
  set a : Ω → Bool := fun ω => decide (ω ∈ A) with ha
  have ham : Measurable a := by
    refine measurable_to_bool ?_
    have : a ⁻¹' {true} = A := by ext; simp [ha]
    rwa [this]
  have hjG : Measurable fun ω => j ω (G ω) :=
    (measurable_from_prod_countable_left (f := fun x : Ω × Tri n => j x.1 x.2)
      fun g => (hj g).mono hm' le_rfl).comp (measurable_id.prodMk hG)
  have hclip : ∀ B, Measurable (clip B) := fun B => measurable_of_countable _
  set J : Ω → Fin (2 * B + 1) := fun ω => clip B (j ω (G ω)) with hJ
  have hJm : Measurable J := (hclip B).comp hjG
  set D : Ω → Fin (2 * c + 1) := fun ω => clip c (j ω (G ω) - ((U' ω : ℕ) : ℤ)) with hD
  have hU'' : Measurable fun ω => ((U' ω : ℕ) : ℤ) :=
    (measurable_of_countable fun u : Fin (2 ^ n + 1) => ((u : ℕ) : ℤ)).comp hU'
  have hDm : Measurable D := (hclip c).comp (hjG.sub hU'')
  have h1 : ∫ ω, ∑ i, negMulLog (∑ g, if clip B (j ω g) = i then cp P m' (G ⁻¹' {g} ∩ A) ω else 0) ∂P
      ≤ H P m' fun ω => (J ω, a ω) := by
    have hJa := hJm.prodMk ham
    have key : ∀ᵐ ω ∂P, ∀ i, cp P m' ((fun ω => (J ω, a ω)) ⁻¹' {(i, true)}) ω
        = ∑ g, if clip B (j ω g) = i then cp P m' (G ⁻¹' {g} ∩ A) ω else 0 :=
      ae_all_iff.2 fun i => by
        have := cp_fun (P := P) hm' hG (F := fun ω g => clip B (j ω g))
          (fun g => (hclip B).comp (hj g)) hA i
        filter_upwards [this] with ω h
        rw [← h]; congr 2; ext x; simp [hJ, ha]
    have hle : ∀ᵐ ω ∂P, ∑ i, negMulLog (∑ g, if clip B (j ω g) = i
          then cp P m' (G ⁻¹' {g} ∩ A) ω else 0)
        ≤ ∑ w, negMulLog (cp P m' ((fun ω => (J ω, a ω)) ⁻¹' {w}) ω) := by
      filter_upwards [key, cp_prob (P := P) hm' hJa] with ω h2 h3
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.sum_bool, h2]
      linarith [(negMulLog_mem (h3.1 (i, false)) (h3.2.1 (i, false))).1]
    refine integral_mono_ae ?_ (integrable_finsetSum _ fun w _ => integrable_term hm' hJa w) hle
    refine integrable_finsetSum _ fun i _ => ?_
    refine (integrable_term (P := P) hm' hJa (i, true)).congr ?_
    filter_upwards [key] with ω h; rw [h]
  have h2 : H P m' (fun ω => (J ω, a ω)) ≤ H P m' fun ω => (U' ω, (D ω, a ω)) := by
    set f : Fin (2 ^ n + 1) × Fin (2 * c + 1) × Bool → Fin (2 * B + 1) × Bool :=
      fun x => (clip B (((x.1 : ℕ) : ℤ) + (((x.2.1 : ℕ) : ℤ) - c)), x.2.2) with hf
    have e : (fun ω => (J ω, a ω)) =ᵐ[P] fun ω => f (U' ω, (D ω, a ω)) := by
      filter_upwards [hc] with ω h
      simp only [hf, hD, hJ, clip_val h, add_sub_cancel]
    have e2 : H P m' (fun ω => (J ω, a ω)) = H P m' fun ω => f (U' ω, (D ω, a ω)) := by
      have : ∀ w, cp P m' ((fun ω => (J ω, a ω)) ⁻¹' {w})
          =ᵐ[P] cp P m' ((fun ω => f (U' ω, (D ω, a ω))) ⁻¹' {w}) := fun w => by
        refine condExp_congr_ae ?_
        filter_upwards [e] with ω h
        simp only [indicator, mem_preimage, h]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 this] with ω h
      simp only [h]
    rw [e2]
    exact H_comp_le hm' (hU'.prodMk (hDm.prodMk ham)) f
  have h3 := H_prod_le (P := P) hm' hU' (hDm.prodMk ham)
  have h4 := H_prod_le (P := P) hm' hDm ham
  have h5 := H_le_log (P := P) hm' hDm
  have h6 := H_le_log (P := P) hm' ham
  have h7 := H_anti (P := P) hmm hm' hU'
  simp only [Fintype.card_fin, Fintype.card_bool] at h5 h6
  push_cast at h5 h6
  linarith

/-- The mean of the normalising sum: the phase is independent of what is known. -/
lemma integral_match_le {n : ℕ} {t : Ω → ℝ} (hm : m ≤ mΩ) (ht : Measurable t)
    (hind : Indep (MeasurableSpace.comap t inferInstance) m P) {J : Type*} [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    {f : ℝ → Tri n → J} (hf : ∀ g, Measurable fun s => f s g) {q Φ : Tri n → Ω → ℝ} {T S₀ : ℝ}
    (hq : ∀ g, Measurable[m] (q g)) (hΦ : ∀ g, Measurable[m] (Φ g))
    (hb : ∀ᵐ ω ∂P, ∀ g, 0 ≤ q g ω ∧ q g ω ≤ 1 ∧ 0 ≤ Φ g ω ∧ q g ω * Φ g ω ≤ T)
    (hS : ∀ᵐ ω ∂P, ∑ g, q g ω * (∑ g', q g' ω * P.real {ω | f (t ω) g' = f (t ω) g}) * Φ g ω ≤ S₀) :
    Integrable (fun ω => ∑ g, q g ω * (∑ g', if f (t ω) g' = f (t ω) g then q g' ω else 0) * Φ g ω) P ∧
    ∫ ω, ∑ g, q g ω * (∑ g', if f (t ω) g' = f (t ω) g then q g' ω else 0) * Φ g ω ∂P ≤ S₀ := by
  classical
  set E : Tri n → Tri n → Set Ω := fun g g' => {ω | f (t ω) g' = f (t ω) g} with hE
  have hEt : ∀ g g', MeasurableSet[MeasurableSpace.comap t inferInstance] (E g g') := fun g g' =>
    ⟨{s | f s g' = f s g}, measurableSet_eq_fun (hf g') (hf g), rfl⟩
  have hEm : ∀ g g', MeasurableSet (E g g') := fun g g' => ht.comap_le _ (hEt g g')
  set F : Tri n → Tri n → Ω → ℝ := fun g g' ω => q g ω * Φ g ω * q g' ω with hF
  have hFm : ∀ g g', Measurable[m] (F g g') := fun g g' => ((hq g).mul (hΦ g)).mul (hq g')
  have hFi : ∀ g g', Integrable (F g g') P := fun g g' => by
    refine Integrable.of_bound ((hFm g g').mono hm le_rfl).aestronglyMeasurable T ?_
    filter_upwards [hb] with ω h
    have h1 := h g; have h2 := h g'
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1.1 h1.2.2.1) h2.1)]
    calc _ ≤ q g ω * Φ g ω * 1 :=
          mul_le_mul_of_nonneg_left h2.2.1 (mul_nonneg h1.1 h1.2.2.1)
      _ ≤ T := by rw [mul_one]; exact h1.2.2.2
  have hFE : ∀ g g', Integrable (fun ω => F g g' ω * (E g g').indicator (fun _ => (1 : ℝ)) ω) P :=
    fun g g' => ((hFi g g').indicator (hEm g g')).congr (Eventually.of_forall fun ω => by
      by_cases h : ω ∈ E g g' <;> simp [h])
  have hint : ∀ g g', ∫ ω, F g g' ω * (E g g').indicator (fun _ => (1 : ℝ)) ω ∂P
      = ∫ ω, F g g' ω * P.real (E g g') ∂P := fun g g' => by
    rw [← integral_mul_cp hm (hEm g g') (hFm g g').stronglyMeasurable (hFi g g')]
    refine integral_congr_ae ?_
    have := MeasureTheory.condExp_indep_eq (μ := P) ht.comap_le hm
      (f := (E g g').indicator fun _ => (1 : ℝ)) (stronglyMeasurable_const.indicator (hEt g g')) hind
    filter_upwards [this] with ω h
    rw [cp, h, integral_ind (hEm g g')]
  have e1 : (fun ω => ∑ g, q g ω * (∑ g', if f (t ω) g' = f (t ω) g then q g' ω else 0) * Φ g ω)
      = fun ω => ∑ g, ∑ g', F g g' ω * (E g g').indicator (fun _ => (1 : ℝ)) ω := by
    ext ω
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    by_cases h : f (t ω) g' = f (t ω) g
    · simp only [hF, hE, h, indicator, mem_ofPred_eq, ite_true]; ring
    · simp [hE, h, indicator]
  rw [e1]
  refine ⟨integrable_finsetSum _ fun g _ => integrable_finsetSum _ fun g' _ => hFE g g', ?_⟩
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun g' _ => hFE g g']
  simp only [integral_finsetSum _ fun g' _ => hFE _ g', hint]
  have h1 : ∀ g, ∑ g', ∫ ω, F g g' ω * P.real (E g g') ∂P
      = ∫ ω, ∑ g', F g g' ω * P.real (E g g') ∂P := fun g =>
    (integral_finsetSum _ fun g' _ => (hFi g g').mul_const _).symm
  simp only [h1]
  rw [← integral_finsetSum _ fun g _ => integrable_finsetSum _ fun g' _ => (hFi g g').mul_const _]
  calc _ ≤ ∫ _, S₀ ∂P := by
        refine integral_mono_ae (integrable_finsetSum _ fun g _ =>
          integrable_finsetSum _ fun g' _ => (hFi g g').mul_const _) (integrable_const _) ?_
        filter_upwards [hS] with ω h
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_)) h
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g' _ => by simp only [hF, hE]; ring
    _ = S₀ := by simp

/-- **One step.** `U`, `V`, `V'` are the cells of the three points and `U'` is the cell of the
projected point, which has the same conditional entropy as `U`. The regularity hypothesis on the
event `A` is only needed for finitely many blocks of cells. -/
theorem resample_step {n c : ℕ} {t : Ω → ℝ} {U V V' U' : Ω → Fin (2 ^ n + 1)} {A : Set Ω}
    {b κ l K σ δ γ : ℝ} (hb : 1 < b) (hκ : κ ≠ 0) (hl : 0 < l) (hK : 0 ≤ K) (hσ : 0 < σ)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ δ / 2) (hγσ : γ ≤ σ * δ / 2)
    (hm : m ≤ mΩ) (ht : Measurable t) (hm₁ : m' = m ⊔ MeasurableSpace.comap t inferInstance)
    (htl : P.map t = unif l) (hind : Indep (MeasurableSpace.comap t inferInstance) m P)
    (hU : Measurable U) (hV : Measurable V) (hV' : Measurable V') (hU' : Measurable U')
    (hA : MeasurableSet A) (hUU : H P m U' = H P m U)
    (hproj : ∀ᵐ ω ∂P, |proj (κ * b ^ t ω) (U ω, V ω, V' ω) - ((U' ω : ℕ) : ℤ)| ≤ c)
    (hreg : ∀ (u : Fin (2 ^ n + 1)) (d : ℤ), ∀ k ≤ n + 1, ∀ᵐ ω ∂P,
      cp P m ({ω | |((u : ℕ) : ℤ) - (U ω : ℕ)| ≤ (2 ^ k : ℕ) ∧
          |d - (((V' ω : ℕ) : ℤ) - (V ω : ℕ))| ≤ (2 ^ k : ℕ)} ∩ A) ω
        ≤ K * (2 : ℝ) ^ (σ * ((k : ℝ) - n))
          * cp P m {ω | |((u : ℕ) : ℤ) - (U ω : ℕ)| ≤ (2 ^ k : ℕ)} ω) :
    γ * n * log 2 * ((∫ ω, ∑ u, (if (2 : ℝ) ^ (-((1 - δ) * n)) ≤ cp P m (U ⁻¹' {u}) ω
        then cp P m (U ⁻¹' {u}) ω else 0) ∂P) - P.real Aᶜ)
      ≤ P.real Aᶜ * log (2 ^ n + 1)
        + 2 * (H P m (fun ω => (U ω, V ω, V' ω)) - H P m' (fun ω => (U ω, V ω, V' ω)))
        + log (phaseC b κ l * (8 + 6 * (K * (2 : ℝ) ^ σ) + 6 * K) * (n + 2))
        + log (2 * c + 1) + 10 := by
  classical
  have hb0 : 0 < b := by linarith
  have hm1 : m' ≤ mΩ := hm₁ ▸ sup_le hm ht.comap_le
  have hmm : m ≤ m' := hm₁ ▸ le_sup_left
  have htm : Measurable[m'] t := (comap_measurable t).mono (hm₁ ▸ le_sup_right) le_rfl
  set G : Ω → Tri n := fun ω => (U ω, V ω, V' ω) with hG
  have hGm : Measurable G := hU.prodMk (hV.prodMk hV')
  set a : Ω → Bool := fun ω => decide (ω ∈ A) with ha
  have ham : Measurable a := by
    refine measurable_to_bool ?_
    have : a ⁻¹' {true} = A := by ext; simp [ha]
    rwa [this]
  set W : Ω → Tri n × Bool := fun ω => (G ω, a ω) with hW
  have hWm : Measurable W := hGm.prodMk ham
  have hWt : ∀ g, W ⁻¹' {(g, true)} = G ⁻¹' {g} ∩ A := fun g => by ext ω; simp [hW, ha]
  set ν : Fin (2 ^ n + 1) → Ω → ℝ := fun u => cp P m (U ⁻¹' {u}) with hν
  set p : Tri n × Bool → Ω → ℝ := fun w => cp P m (W ⁻¹' {w}) with hp
  set r : Tri n × Bool → Ω → ℝ := fun w => cp P m' (W ⁻¹' {w}) with hr
  set θ : ℝ := (2 : ℝ) ^ (-((1 - δ) * n)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  set T : ℝ := (2 : ℝ) ^ (γ * n) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have hlT : log T = γ * n * log 2 := by rw [hT, Real.log_rpow (by norm_num)]
  set Φ : Tri n → Ω → ℝ := fun g ω => (ν g.1 ω)⁻¹ * if θ ≤ ν g.1 ω then T else 1 with hΦ
  set B : ℕ := ⌈(2 : ℝ) ^ n * (1 + |κ| * b ^ l)⌉₊ + 1 with hB
  set jt : ℝ → Tri n → Fin (2 * B + 1) := fun s g => clip B (proj (κ * b ^ s) g) with hjt
  set S₀ : ℝ := phaseC b κ l * (8 + 6 * (K * (2 : ℝ) ^ σ) + 6 * K) * (n + 2) with hS₀
  have hC := phaseC_pos hb hκ hl
  have hC3 : 3 ≤ phaseC b κ l := by
    unfold phaseC
    have := Real.log_pos hb
    have := abs_pos.2 hκ
    have h2 : 0 < b ^ l := Real.rpow_pos_of_pos (by linarith) _
    have h3 : 0 ≤ 8 * (1 + |κ| * b ^ l) / (l * |κ| * log b) := by positivity
    linarith
  have hS1 : 1 ≤ S₀ := by
    have h1 : (8 : ℝ) ≤ 8 + 6 * (K * (2 : ℝ) ^ σ) + 6 * K := by
      have : 0 ≤ K * (2 : ℝ) ^ σ := by positivity
      linarith
    have h2 : (2 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : (3 : ℝ) * 8 * 2 ≤ S₀ := by rw [hS₀]; gcongr
    linarith
  have hS0 : 0 < S₀ := by linarith
  -- almost sure facts
  have hpf := cp_prob (P := P) hm hWm
  have hrf := cp_prob (P := P) hm1 hWm
  have hνf := cp_prob (P := P) hm hU
  have htI := ae_mem_Icc_of_map ht htl
  have hslope : ∀ s ∈ Icc 0 l, |κ * b ^ s| ≤ |κ| * b ^ l := fun s h => by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb.le h.2) (abs_nonneg _)
  have hmsW : ∀ w, MeasurableSet (W ⁻¹' {w}) := fun w => hWm (measurableSet_singleton w)
  have hmsU : ∀ u, MeasurableSet (U ⁻¹' {u}) := fun u => hU (measurableSet_singleton u)
  have hpm : ∀ w, Measurable[m] (p w) := fun w => stronglyMeasurable_cp.measurable
  have hνm : ∀ u, Measurable[m] (ν u) := fun u => stronglyMeasurable_cp.measurable
  have hpν1 : ∀ᵐ ω ∂P, ∀ g, p (g, true) ω ≤ ν g.1 ω := ae_all_iff.2 fun g => by
    refine cp_mono (hmsW _) (hmsU _) ?_
    rw [hWt]; rintro ω ⟨h, -⟩
    have h : G ω = g := h
    simp [← h, hG]
  have hpν : ∀ᵐ ω ∂P, ∀ u, ∑ x, p ((u, x), true) ω ≤ ν u ω := ae_all_iff.2 fun u => by
    have h1 := cp_biUnion (P := P) (m := m) Finset.univ (A := fun x => W ⁻¹' {((u, x), true)})
      (fun x _ => hmsW _) (fun x _ y _ hxy => by
        simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff]
        intro ω h1 h2; rw [h1] at h2; simp at h2; exact hxy h2)
    have h2 := cp_mono (P := P) (m := m) (E := ⋃ x ∈ Finset.univ, W ⁻¹' {((u, x), true)})
      (Finset.measurableSet_biUnion _ fun x _ => hmsW _) (hmsU u) (by
        intro ω h
        obtain ⟨x, -, hx⟩ := mem_iUnion₂.1 h
        have hx : W ω = ((u, x), true) := hx
        have := congrArg (fun w => w.1.1) hx
        exact this)
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3] at h4; exact h4
  have hrp : ∀ᵐ ω ∂P, ∀ w, p w ω = 0 → r w ω = 0 :=
    ae_all_iff.2 fun w => cp_eq_zero hmm hm1 (hmsW w)
  have hregω : ∀ᵐ ω ∂P, ∀ g : Tri n, ∀ k ≤ n + 1,
      ∑ g', (if |du g g'| ≤ (2 ^ k : ℕ) ∧ |dv g g'| ≤ (2 ^ k : ℕ) then p (g', true) ω else 0)
        ≤ K * (2 : ℝ) ^ (σ * ((k : ℝ) - n)) *
          ∑ u' : Fin (2 ^ n + 1), if |((g.1 : ℕ) : ℤ) - (u' : ℕ)| ≤ (2 ^ k : ℕ) then ν u' ω else 0 := by
    refine ae_all_iff.2 fun g => ae_all_iff.2 fun k => ?_
    by_cases hk : k ≤ n + 1
    swap; · exact Eventually.of_forall fun _ h => (hk h).elim
    set I₁ : Finset (Tri n) := Finset.univ.filter fun g' =>
      |du g g'| ≤ (2 ^ k : ℕ) ∧ |dv g g'| ≤ (2 ^ k : ℕ) with hI₁
    set I₂ : Finset (Fin (2 ^ n + 1)) := Finset.univ.filter fun u' =>
      |((g.1 : ℕ) : ℤ) - (u' : ℕ)| ≤ (2 ^ k : ℕ) with hI₂
    have h1 := cp_biUnion (P := P) (m := m) I₁ (A := fun g' => W ⁻¹' {(g', true)})
      (fun x _ => hmsW _) (fun x _ y _ hxy => by
        simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff]
        intro ω h1 h2; rw [h1] at h2; simp at h2; exact hxy h2)
    have h2 := cp_biUnion (P := P) (m := m) I₂ (A := fun u' => U ⁻¹' {u'})
      (fun x _ => hmsU _) (fun x _ y _ hxy => by
        simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff]
        intro ω h1 h2; exact hxy (h1.symm.trans h2))
    have e1 : (⋃ g' ∈ I₁, W ⁻¹' {(g', true)}) = {ω | |((g.1 : ℕ) : ℤ) - (U ω : ℕ)| ≤ (2 ^ k : ℕ) ∧
          |((g.2.2 : ℕ) - (g.2.1 : ℕ) : ℤ) - (((V' ω : ℕ) : ℤ) - (V ω : ℕ))| ≤ (2 ^ k : ℕ)} ∩ A := by
      ext ω
      simp only [hWt, mem_iUnion, hI₁, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff,
        mem_preimage, mem_singleton_iff, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨g', h, h', h''⟩
        rw [← h'] at h; exact ⟨h, h''⟩
      · rintro ⟨h, h'⟩; exact ⟨G ω, h, rfl, h'⟩
    have e2 : (⋃ u' ∈ I₂, U ⁻¹' {u'}) = {ω | |((g.1 : ℕ) : ℤ) - (U ω : ℕ)| ≤ (2 ^ k : ℕ)} := by
      ext ω; simp [hI₂]
    rw [e1] at h1; rw [e2] at h2
    filter_upwards [h1, h2, hreg g.1 ((g.2.2 : ℕ) - (g.2.1 : ℕ)) k hk] with ω h3 h4 h5 _
    rw [h3, h4, hI₁, hI₂, Finset.sum_filter, Finset.sum_filter] at h5
    exact h5
  -- the match probabilities
  have hjtm : ∀ g, Measurable fun s => jt s g := fun g => by
    refine (measurable_of_countable (clip B)).comp (Int.measurable_floor.comp ?_)
    have : Measurable fun s : ℝ => b ^ s := measurable_const.pow measurable_id
    fun_prop
  have hmatch : ∀ g g' : Tri n, P.real {ω | jt (t ω) g' = jt (t ω) g}
      ≤ phaseC b κ l / (1 + max (|du g g'| : ℤ) (|dv g g'| : ℤ) : ℤ) := fun g g' => by
    refine le_trans ?_ (phase_match_le hb hκ hl (du g g') (dv g g'))
    have hMm : MeasurableSet {s : ℝ | |((du g g' : ℤ) : ℝ) + κ * b ^ s * (dv g g' : ℤ)| < 1} := by
      have : Measurable fun s : ℝ => b ^ s := measurable_const.pow measurable_id
      exact measurableSet_lt (continuous_abs.measurable.comp (by fun_prop)) measurable_const
    rw [← htl, map_measureReal_apply ht hMm]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [htI] with ω h h1
    have h1 : jt (t ω) g' = jt (t ω) g := h1
    refine proj_match ?_
    have h2 := clip_val (abs_proj_le (hslope _ h) g)
    have h3 := clip_val (abs_proj_le (hslope _ h) g')
    rw [← h2, ← h3]
    exact congrArg (fun x : Fin (2 * B + 1) => ((x : ℕ) : ℤ) - (B : ℕ)) h1.symm
  have hΦ0 : ∀ᵐ ω ∂P, ∀ g, 0 ≤ Φ g ω := by
    filter_upwards [hνf] with ω h g
    refine mul_nonneg (inv_nonneg.2 (h.1 _)) ?_
    split_ifs <;> positivity
  have hS := integral_match_le (P := P) hm ht hind (f := jt) hjtm (q := fun g => p (g, true))
    (Φ := Φ) (T := T) (S₀ := S₀) (fun g => hpm _) (fun g => (hνm _).inv.mul
      (Measurable.ite (measurableSet_le measurable_const (hνm _)) measurable_const measurable_const))
    (by
      filter_upwards [hpf, hΦ0, hpν1, hνf] with ω h1 h2 h3 h4 g
      refine ⟨h1.1 _, h1.2.1 _, h2 g, ?_⟩
      have h5 : p (g, true) ω * (ν g.1 ω)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (h3 g) (h4.1 _)
      have h6 : (if θ ≤ ν g.1 ω then T else 1) ≤ T := by split_ifs <;> linarith
      calc _ = p (g, true) ω * (ν g.1 ω)⁻¹ * (if θ ≤ ν g.1 ω then T else 1) := by
            simp only [hΦ, mul_assoc]
        _ ≤ 1 * T := mul_le_mul h5 h6 (by split_ifs <;> positivity) zero_le_one
        _ = T := one_mul _)
    (by
      filter_upwards [hpf, hpν, hνf, hregω] with ω h1 h2 h3 h4
      exact phase_sum_le (p := fun g => p (g, true) ω) (ν := fun u => ν u ω) hC.le hK hσ hγ hγσ
        (fun g => h1.1 _) h3.1 h3.2.2.le h2 hmatch h4)
  -- the inequality on each fibre
  have hfib : ∀ᵐ ω ∂P, ∑ w, negMulLog (r w ω) + ∑ w, r w ω * log (p w ω)
      + 1 / 2 * ∑ g, r (g, true) ω * log (Φ g ω)
      ≤ 1 / 2 * ∑ j, negMulLog (∑ g, if jt (t ω) g = j then r (g, true) ω else 0)
        + 1 / 2 * log S₀ + 1 / 2
        + (∑ g, p (g, true) ω * (∑ g', if jt (t ω) g' = jt (t ω) g then p (g', true) ω else 0)
          * Φ g ω) / (2 * S₀) := by
    filter_upwards [hpf, hrf, hrp, hΦ0, hpν1] with ω h1 h2 h3 h4 h5
    have h6 := fiber_ineq (r := fun w => r w ω) (p := fun w => p w ω) (jt (t ω))
      (Φ := fun g => Φ g ω) hS0 h2.1 h2.2.2 h1.1 h1.2.2 h3 h4 (fun g hg => by
        refine mul_pos (inv_pos.2 (hg.trans_le (h5 g))) ?_
        split_ifs <;> positivity)
    have h7 : ∑ g, r (g, true) ω ≤ 1 := by
      rw [← h2.2.2]
      refine (Finset.sum_le_sum fun g _ => ?_).trans_eq
        (Fintype.sum_prod_type fun w : Tri n × Bool => r w ω).symm
      rw [Fintype.sum_bool]; linarith [h2.1 (g, false)]
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Real.log_nonneg hS1))
    linarith
  -- the terms after integration
  have hlogp : ∀ w, Integrable (fun ω => p w ω * log (p w ω)) P ∧
      Integrable (fun ω => r w ω * log (p w ω)) P ∧
      ∫ ω, r w ω * log (p w ω) ∂P = ∫ ω, p w ω * log (p w ω) ∂P := fun w =>
    tower_log hmm hm1 (hmsW w) (hpm w) (hpf.mono fun ω h => ⟨le_rfl, h.2.1 w⟩)
  have hX2 : ∫ ω, ∑ w, r w ω * log (p w ω) ∂P = -H P m W := by
    rw [integral_finsetSum _ fun w _ => (hlogp w).2.1, H_eq_sum hm hWm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(hlogp w).2.2, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [negMulLog, hp])
  have hlΦ : ∀ g ω, log (Φ g ω) = -log (ν g.1 ω) + if θ ≤ ν g.1 ω then log T else 0 := fun g ω => by
    simp only [hΦ]
    split_ifs with h
    · rw [Real.log_mul (inv_pos.2 (hθ0.trans_le h)).ne' hT0.ne', Real.log_inv]
    · rw [mul_one, Real.log_inv, add_zero]
  have hite : ∀ g : Tri n, StronglyMeasurable[m] fun ω => if θ ≤ ν g.1 ω then log T else 0 := fun g =>
    (Measurable.ite (measurableSet_le measurable_const (hνm _)) measurable_const
      measurable_const).stronglyMeasurable
  have hitei : ∀ g : Tri n, Integrable (fun ω => if θ ≤ ν g.1 ω then log T else 0) P := fun g =>
    Integrable.of_bound ((hite g).mono hm).aestronglyMeasurable (log T)
      (Eventually.of_forall fun ω => by
        have := Real.log_nonneg hT1
        split_ifs <;> simp [abs_of_nonneg this, this])
  have hcpb : ∀ {m₂ : MeasurableSpace Ω}, m₂ ≤ mΩ → ∀ (w : Tri n × Bool) {φ : Ω → ℝ},
      Integrable φ P → Integrable (fun ω => cp P m₂ (W ⁻¹' {w}) ω * φ ω) P := by
    intro m₂ h₂ w φ hφ
    refine hφ.bdd_mul (measurable_cp h₂).aestronglyMeasurable (c := 1) ?_
    filter_upwards [cp_nonneg (P := P) (m := m₂) (E := W ⁻¹' {w}),
      cp_le_one (P := P) h₂ (hmsW w)] with ω h1 h2
    rwa [Real.norm_of_nonneg h1]
  have hX3g : ∀ g, Integrable (fun ω => p (g, true) ω * log (Φ g ω)) P ∧
      Integrable (fun ω => r (g, true) ω * log (Φ g ω)) P ∧
      ∫ ω, r (g, true) ω * log (Φ g ω) ∂P = ∫ ω, p (g, true) ω * log (Φ g ω) ∂P := fun g => by
    obtain ⟨h1, h2, h3⟩ := tower_log (P := P) hmm hm1 (hmsW (g, true)) (hνm g.1) (by
      filter_upwards [hpν1, hνf] with ω h h' using ⟨h g, h'.2.1 _⟩)
    have h4 := integral_mul_cp_le (P := P) hmm hm1 (hmsW (g, true)) (hite g) (hitei g)
    have e : ∀ x : Tri n × Bool → Ω → ℝ, (fun ω => x (g, true) ω * log (Φ g ω)) = fun ω =>
        -(x (g, true) ω * log (ν g.1 ω)) + x (g, true) ω * if θ ≤ ν g.1 ω then log T else 0 :=
      fun x => by ext ω; rw [hlΦ]; ring
    have h5 := hcpb hm (g, true) (hitei g)
    have h6 := hcpb hm1 (g, true) (hitei g)
    refine ⟨by rw [e]; exact h1.neg.add h5, by rw [e]; exact h2.neg.add h6, ?_⟩
    simp only [e]
    have h1' : Integrable (fun ω => -(p (g, true) ω * log (ν g.1 ω))) P := h1.neg
    have h2' : Integrable (fun ω => -(r (g, true) ω * log (ν g.1 ω))) P := h2.neg
    rw [integral_add h2' h6, integral_add h1' h5, integral_neg, integral_neg, h3]
    congr 1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _))
      (h4.trans (integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)))
  have hAe : (⋃ g ∈ (Finset.univ : Finset (Tri n)), W ⁻¹' {(g, true)}) = A := by
    ext ω; simp [hWt]
  have hsA : ∀ᵐ ω ∂P, cp P m A ω = ∑ g, p (g, true) ω := by
    have h1 := cp_biUnion (P := P) (m := m) Finset.univ (A := fun g => W ⁻¹' {(g, true)})
      (fun x _ => hmsW _) (fun x _ y _ hxy => by
        simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff]
        intro ω h1 h2; rw [h1] at h2; simp at h2; exact hxy h2)
    rw [hAe] at h1; exact h1
  have hAc : P.real Aᶜ = 1 - ∫ ω, cp P m A ω ∂P := by
    rw [integral_cp hm hA, measureReal_compl hA, probReal_univ]
  have hνi : ∀ u, Integrable (fun ω => if θ ≤ ν u ω then ν u ω else 0) P := fun u => by
    refine Integrable.of_bound (((Measurable.ite (measurableSet_le measurable_const (hνm u)) (hνm u)
      measurable_const).mono hm le_rfl).aestronglyMeasurable) 1 ?_
    filter_upwards [hνf] with ω h
    split_ifs
    · rw [Real.norm_of_nonneg (h.1 u)]; exact h.2.1 u
    · simp
  have hX3 : H P m U - (P.real Aᶜ * log (2 ^ n + 1) + 1)
      + log T * ((∫ ω, ∑ u, (if θ ≤ ν u ω then ν u ω else 0) ∂P) - P.real Aᶜ)
      ≤ ∫ ω, ∑ g, r (g, true) ω * log (Φ g ω) ∂P := by
    have e1 : ∫ ω, ∑ g, r (g, true) ω * log (Φ g ω) ∂P
        = ∫ ω, ∑ g, p (g, true) ω * log (Φ g ω) ∂P := by
      rw [integral_finsetSum _ fun g _ => (hX3g g).2.1, integral_finsetSum _ fun g _ => (hX3g g).1]
      exact Finset.sum_congr rfl fun g _ => (hX3g g).2.2
    have i1 : Integrable (fun ω => ∑ u, negMulLog (ν u ω)) P :=
      integrable_finsetSum _ fun u _ => integrable_term hm hU u
    have i2 : Integrable (fun ω => ∑ u, if θ ≤ ν u ω then ν u ω else 0) P :=
      integrable_finsetSum _ fun u _ => hνi u
    have i3 : Integrable (fun ω => 1 - cp P m A ω) P := (integrable_const _).sub integrable_cp
    have e2 : H P m U - (P.real Aᶜ * log (2 ^ n + 1) + 1)
        + log T * ((∫ ω, ∑ u, (if θ ≤ ν u ω then ν u ω else 0) ∂P) - P.real Aᶜ)
        = ∫ ω, ((∑ u, negMulLog (ν u ω)) - ((1 - cp P m A ω) * log (2 ^ n + 1) + 1)
          + log T * ((∑ u, if θ ≤ ν u ω then ν u ω else 0) - (1 - cp P m A ω))) ∂P := by
      have i4 : Integrable (fun ω => (1 - cp P m A ω) * log (2 ^ n + 1) + 1) P :=
        (i3.mul_const _).add (integrable_const _)
      have i5 : Integrable (fun ω => log T *
          ((∑ u, if θ ≤ ν u ω then ν u ω else 0) - (1 - cp P m A ω))) P := (i2.sub i3).const_mul _
      have i6 : Integrable (fun ω => (∑ u, negMulLog (ν u ω))
          - ((1 - cp P m A ω) * log (2 ^ n + 1) + 1)) P := i1.sub i4
      rw [integral_add i6 i5, integral_sub i1 i4,
        integral_add (i3.mul_const _) (integrable_const _), integral_mul_const, integral_const_mul,
        integral_sub i2 i3, integral_sub (integrable_const _) integrable_cp, hAc]
      simp [H, hν]
    rw [e1, e2]
    refine integral_mono_ae ((i1.sub ((i3.mul_const _).add (integrable_const _))).add
      ((i2.sub i3).const_mul _)) (integrable_finsetSum _ fun g _ => (hX3g g).1) ?_
    filter_upwards [hpf, hνf, hpν, hsA] with ω h1 h2 h3 h4
    set α : Fin (2 ^ n + 1) → ℝ := fun u => ∑ x, p ((u, x), true) ω with hα
    have hα0 : ∀ u, 0 ≤ α u := fun u => Finset.sum_nonneg fun x _ => h1.1 _
    have k1 := loss_le (N := 2 ^ n + 1) (Nat.succ_pos _) (ν := fun u => ν u ω) (a := α) hα0 h3
    have k2 : ∑ u, (ν u ω - α u) = 1 - cp P m A ω := by
      rw [Finset.sum_sub_distrib, h2.2.2, h4, Fintype.sum_prod_type]
    have k3 : ∑ g, p (g, true) ω * log (Φ g ω)
        = ∑ u, α u * -log (ν u ω) + log T * ∑ u, if θ ≤ ν u ω then α u else 0 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hlΦ, hα]
      rw [Finset.sum_mul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      have : ∀ x, p ((u, x), true) ω * (-log (ν u ω) + if θ ≤ ν u ω then log T else 0)
          - p ((u, x), true) ω * -log (ν u ω) = p ((u, x), true) ω
            * if θ ≤ ν u ω then log T else 0 := fun x => by ring
      simp only [this]
      rw [← Finset.sum_mul]
      split_ifs <;> ring
    have k4 : (∑ u, if θ ≤ ν u ω then ν u ω else 0) - (1 - cp P m A ω)
        ≤ ∑ u, if θ ≤ ν u ω then α u else 0 := by
      rw [← k2, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · linarith
      · linarith [h3 u]
    have k5 := mul_le_mul_of_nonneg_left k4 (Real.log_nonneg hT1)
    have k6 : ∑ u, (ν u ω - α u) * -log (ν u ω)
        = ∑ u, negMulLog (ν u ω) - ∑ u, α u * -log (ν u ω) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [negMulLog]; ring
    rw [k6, k2] at k1
    push_cast at k1
    rw [k3]; linarith
  have hX4 := entropy_proj_le (P := P) (B := B) hmm hm1 hGm hU' hA
    (j := fun ω g => proj (κ * b ^ t ω) g) (fun g => by
      refine Int.measurable_floor.comp ?_
      have : Measurable[m'] fun ω => b ^ t ω := measurable_const.pow htm
      exact measurable_const.add ((measurable_const.mul this).mul measurable_const)) hproj
  have hJi : Integrable (fun ω => ∑ j, negMulLog (∑ g, if jt (t ω) g = j then r (g, true) ω else 0)) P := by
    refine integrable_finsetSum _ fun j _ => integrable_negMulLog
      (Finset.measurable_sum _ fun g _ => ?_).aestronglyMeasurable ?_
    · exact Measurable.ite ((hjtm g).comp ht (measurableSet_singleton j)) (measurable_cp hm1)
        measurable_const
    · filter_upwards [hrf] with ω h
      refine ⟨Finset.sum_nonneg fun g _ => by
        split_ifs; exacts [h.1 _, le_rfl], ?_⟩
      rw [← h.2.2]
      refine (Finset.sum_le_sum fun g _ => ?_).trans_eq
        (Fintype.sum_prod_type fun w : Tri n × Bool => r w ω).symm
      rw [Fintype.sum_bool]
      have h1 := h.1 (g, true); have h2 := h.1 (g, false)
      split_ifs <;> linarith
  have hmain := integral_mono_ae (((integrable_finsetSum _ fun w _ => integrable_term hm1 hWm w).add
      (integrable_finsetSum _ fun w _ => (hlogp w).2.1)).add
        ((integrable_finsetSum _ fun g _ => (hX3g g).2.1).const_mul (1 / 2)))
    (((((hJi.const_mul (1 / 2)).add (integrable_const (1 / 2 * log S₀))).add
      (integrable_const (1 / 2)))).add (hS.1.div_const (2 * S₀))) hfib
  simp only [Pi.add_apply] at hmain
  have j1 := integrable_finsetSum Finset.univ fun w _ => integrable_term (P := P) hm1 hWm w
  have j2 := integrable_finsetSum Finset.univ fun w _ => (hlogp w).2.1
  have j3 := (integrable_finsetSum Finset.univ fun g _ => (hX3g g).2.1).const_mul (1 / 2)
  have j12 : Integrable (fun ω => ∑ w, negMulLog (r w ω) + ∑ w, r w ω * log (p w ω)) P := j1.add j2
  have j4 := hJi.const_mul (1 / 2)
  have j45 : Integrable (fun ω => 1 / 2 * ∑ j, negMulLog
      (∑ g, if jt (t ω) g = j then r (g, true) ω else 0) + 1 / 2 * log S₀) P :=
    j4.add (integrable_const _)
  have j456 : Integrable (fun ω => 1 / 2 * ∑ j, negMulLog
      (∑ g, if jt (t ω) g = j then r (g, true) ω else 0) + 1 / 2 * log S₀ + 1 / 2) P :=
    j45.add (integrable_const _)
  rw [integral_add j12 j3, integral_add j1 j2, integral_add j456 (hS.1.div_const _),
    integral_add j45 (integrable_const _), integral_add j4 (integrable_const _),
    integral_const_mul, integral_const_mul, hX2] at hmain
  have q1 : (∫ ω, ∑ g, p (g, true) ω * (∑ g', if jt (t ω) g' = jt (t ω) g then p (g', true) ω else 0)
      * Φ g ω ∂P) / (2 * S₀) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hS.2]
  have q2 : H P m' G ≤ H P m' W := H_comp_le hm1 hWm Prod.fst
  have q3 : H P m W ≤ H P m G + H P m a := H_prod_le hm hGm ham
  have q4 := H_le_log (P := P) hm ham
  simp only [Fintype.card_bool, Nat.cast_ofNat] at q4
  have q5 : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have q6 : ∫ ω, ∑ w, negMulLog (r w ω) ∂P = H P m' W := rfl
  have q7 : ∫ ω, ∑ j, negMulLog (∑ g, if jt (t ω) g = j then r (g, true) ω else 0) ∂P
      ≤ H P m U' + log (2 * c + 1) + log 2 := by
    refine le_trans (le_of_eq ?_) hX4
    simp only [hr, hWt, hjt]
  have q8 : ∫ ω, (∑ g, p (g, true) ω * (∑ g', if jt (t ω) g' = jt (t ω) g then p (g', true) ω
      else 0) * Φ g ω) / (2 * S₀) ∂P ≤ 1 / 2 := by rw [integral_div]; exact q1
  simp only [integral_const, probReal_univ, one_smul] at hmain
  rw [hlT] at hX3
  rw [q6] at hmain
  have q9 : γ * n * log 2 * ((∫ ω, ∑ u, (if θ ≤ ν u ω then ν u ω else 0) ∂P) - P.real Aᶜ)
      ≤ P.real Aᶜ * log (2 ^ n + 1) + 2 * (H P m G - H P m' G) + log S₀ + log (2 * c + 1) + 10 := by
    linarith
  exact q9

/-- A cell of small conditional mass contributes to the entropy. -/
theorem entropy_ge {n : ℕ} {U : Ω → Fin (2 ^ n + 1)} {δ : ℝ} (hm : m ≤ mΩ) (hU : Measurable U) :
    (1 - δ) * n * log 2 * (1 - ∫ ω, ∑ u, (if (2 : ℝ) ^ (-((1 - δ) * n)) ≤ cp P m (U ⁻¹' {u}) ω
        then cp P m (U ⁻¹' {u}) ω else 0) ∂P) ≤ H P m U := by
  set θ : ℝ := (2 : ℝ) ^ (-((1 - δ) * n)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hlθ : log θ = -((1 - δ) * n * log 2) := by
    rw [hθ, Real.log_rpow (by norm_num)]; ring
  have hνf := cp_prob (P := P) hm hU
  have hi : ∀ u, Integrable (fun ω => if θ ≤ cp P m (U ⁻¹' {u}) ω
      then cp P m (U ⁻¹' {u}) ω else 0) P := fun u => by
    have h1 := measurable_cp (P := P) (E := U ⁻¹' {u}) hm
    refine Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const h1) h1
      measurable_const).aestronglyMeasurable 1 ?_
    filter_upwards [hνf] with ω h
    split_ifs
    · rw [Real.norm_of_nonneg (h.1 u)]; exact h.2.1 u
    · simp
  have hI := integrable_finsetSum (μ := P) Finset.univ fun u _ => hi u
  have h1 : (1 - δ) * n * log 2 * (1 - ∫ ω, ∑ u, (if θ ≤ cp P m (U ⁻¹' {u}) ω
        then cp P m (U ⁻¹' {u}) ω else 0) ∂P)
      = ∫ ω, (1 - δ) * n * log 2 * (1 - ∑ u, (if θ ≤ cp P m (U ⁻¹' {u}) ω
        then cp P m (U ⁻¹' {u}) ω else 0)) ∂P := by
    rw [integral_const_mul, integral_sub (integrable_const _) hI]; simp
  rw [h1]
  refine integral_mono_ae (((integrable_const _).sub hI).const_mul _)
    (integrable_finsetSum _ fun u _ => integrable_term hm hU u) ?_
  filter_upwards [hνf] with ω h
  have e1 : 1 - ∑ u, (if θ ≤ cp P m (U ⁻¹' {u}) ω then cp P m (U ⁻¹' {u}) ω else 0)
      = ∑ u, (cp P m (U ⁻¹' {u}) ω
        - if θ ≤ cp P m (U ⁻¹' {u}) ω then cp P m (U ⁻¹' {u}) ω else 0) := by
    rw [Finset.sum_sub_distrib, h.2.2]
  rw [e1, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs with h2
  · rw [sub_self, mul_zero]; exact (negMulLog_mem (h.1 u) (h.2.1 u)).1
  · rw [sub_zero]
    rcases (h.1 u).eq_or_lt with h3 | h3
    · simp [← h3]
    · have := Real.log_le_log h3 (not_le.1 h2).le
      rw [hlθ] at this
      rw [negMulLog]
      linarith [mul_le_mul_of_nonneg_left this h3.le]

/-- Comparison of conditional probabilities through a finer σ-algebra. -/
lemma cp_le_of_cp_le (hmm : m ≤ m') (hm' : m' ≤ mΩ) {E F : Set Ω}
    (hF : MeasurableSet F) {C : ℝ}
    (h : ∀ᵐ ω ∂P, cp P m' E ω ≤ C * F.indicator (fun _ => 1) ω) :
    ∀ᵐ ω ∂P, cp P m E ω ≤ C * cp P m F ω := by
  have h1 := condExp_mono (m := m) (integrable_cp (P := P) (m := m') (E := E))
    ((integrable_ind (P := P) hF).const_mul C) h
  have h2 := condExp_smul (μ := P) (m := m) C (F.indicator fun _ => (1 : ℝ))
  filter_upwards [h1, h2, cp_tower (P := P) (E := E) hmm hm'] with ω h3 h4 h5
  rw [h5] at h3
  exact h3.trans_eq h4

end step

end NormalityBeyondPisot
