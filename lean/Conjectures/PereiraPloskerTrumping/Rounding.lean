module

public import Conjectures.PereiraPloskerTrumping.Multiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Cumulative sums, directional rounding and grid multipliers -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {J : Type*}

lemma abs_tsum_le {f g : J → ℝ} (hg : Summable g) (h : ∀ j, |f j| ≤ g j) :
    |∑' j, f j| ≤ ∑' j, g j :=
  tsum_of_norm_bounded (f := f) hg.hasSum h

/-- The cumulative sum `U(t) = ∑_{λ_j ≤ t} a_j`. -/
noncomputable def cum (a lam : J → ℝ) (t : ℝ) : ℝ := ∑' j, if lam j ≤ t then a j else 0

lemma summable_ite {a : J → ℝ} (ha : Summable fun j => |a j|) (p : J → Prop) [DecidablePred p] :
    Summable fun j => if p j then a j else 0 := by
  refine Summable.of_norm_bounded ha fun j => ?_
  rw [Real.norm_eq_abs]; split_ifs <;> simp

lemma abs_cum_le {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) (t : ℝ) :
    |cum a lam t| ≤ ∑' j, |a j| := by
  refine abs_tsum_le ha fun j => ?_
  split_ifs <;> simp

lemma cum_monotone {a : J → ℝ} (ha : Summable fun j => |a j|) (h0 : ∀ j, 0 ≤ a j) (lam : J → ℝ) :
    Monotone (cum a lam) := by
  intro s t hst
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_ite ha _) (summable_ite ha _)
  split_ifs with h1 h2 <;> first | exact le_rfl | exact h0 j | exact absurd (h1.trans hst) h2

lemma measurable_cum {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) :
    Measurable (cum a lam) := by
  have hp : Summable fun j => |max (a j) 0| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)) ha
  have hn : Summable fun j => |max (-a j) 0| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)) ha
  have e : cum a lam = fun t => cum (fun j => max (a j) 0) lam t - cum (fun j => max (-a j) 0) lam t := by
    funext t
    unfold cum
    rw [← Summable.tsum_sub (summable_ite hp _) (summable_ite hn _)]
    refine tsum_congr fun j => ?_
    split_ifs
    · rcases le_total 0 (a j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · ring
  rw [e]
  exact (cum_monotone hp (fun _ => le_max_right _ _) lam).measurable.sub
    (cum_monotone hn (fun _ => le_max_right _ _) lam).measurable

lemma cum_eq_zero {a lam : J → ℝ} {c t : ℝ} (h : ∀ j, a j ≠ 0 → c ≤ lam j) (ht : t < c) :
    cum a lam t = 0 := by
  unfold cum
  refine (tsum_congr fun j => ?_).trans tsum_zero
  by_cases hj : a j = 0
  · simp [hj]
  · exact ite_eq_right (by have := h j hj; exact not_le.2 (ht.trans_le this))

/-- The transform of a cumulative sum. -/
lemma integral_exp_cum [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|)
    (hlam : ∀ j, 0 ≤ lam j) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * cum a lam t =
      (∑' j, a j * Real.exp (-u * lam j)) / u := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-u * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hF : ∀ j, (fun t => Real.exp (-u * t) * (if lam j ≤ t then a j else 0)) =
      (Ici (lam j)).indicator fun t => Real.exp (-u * t) * a j := by
    intro j; funext t
    by_cases h : lam j ≤ t
    · rw [indicator_of_mem (mem_Ici.2 h), ite_eq_left h]
    · rw [indicator_of_notMem (by simpa using h), ite_eq_right h, mul_zero]
  have hIoi : ∀ (j) (c : ℝ), ∫ t in Ioi (0 : ℝ),
      (Ici (lam j)).indicator (fun t => Real.exp (-u * t) * c) t = c * Real.exp (-u * lam j) / u := by
    intro j c
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici, Ici_inter_Ici,
      sup_eq_right.2 (hlam j), integral_Ici_eq_integral_Ioi, integral_mul_const,
      integral_exp_mul_Ioi (by linarith)]
    field_simp
  have hi : ∀ j, IntegrableOn (fun t => Real.exp (-u * t) * (if lam j ≤ t then a j else 0))
      (Ioi 0) := by
    intro j; rw [hF]; exact (hint.mul_const _).indicator measurableSet_Ici
  have hnorm : ∀ j, ∫ t in Ioi (0 : ℝ), ‖Real.exp (-u * t) * (if lam j ≤ t then a j else 0)‖ =
      |a j| * Real.exp (-u * lam j) / u := by
    intro j
    rw [← hIoi j |a j|]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    by_cases h : lam j ≤ t
    · rw [indicator_of_mem (mem_Ici.2 h), ite_eq_left h, Real.norm_eq_abs]
    · rw [indicator_of_notMem (by simpa using h), ite_eq_right h, norm_zero, mul_zero]
  have hs : Summable fun j => ∫ t in Ioi (0 : ℝ),
      ‖Real.exp (-u * t) * (if lam j ≤ t then a j else 0)‖ := by
    simp only [hnorm]
    refine Summable.div_const (Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) ha) _
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [hlam j]))
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have e1 : ∀ t, ∑' j, Real.exp (-u * t) * (if lam j ≤ t then a j else 0) =
      Real.exp (-u * t) * cum a lam t := fun t => tsum_mul_left
  simp only [e1] at h
  rw [← h.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  rw [hF, hIoi]

/-! ### Directional rounding -/

/-- Values on the grid of the cumulative sum after rounding positive atoms up and negative
atoms down. -/
noncomputable def grid (a lam : J → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑' j, ((if lam j ≤ n * δ then max (a j) 0 else 0) -
    if lam j < (n + 1) * δ then max (-a j) 0 else 0)

lemma summable_pos {a : J → ℝ} (ha : Summable fun j => |a j|) :
    Summable fun j => |max (a j) 0| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)) ha

lemma summable_neg {a : J → ℝ} (ha : Summable fun j => |a j|) :
    Summable fun j => |max (-a j) 0| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)) ha

lemma max_sub_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma summable_grid {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) (δ : ℝ) (n : ℕ) :
    Summable fun j => ((if lam j ≤ n * δ then max (a j) 0 else 0) -
    if lam j < (n + 1) * δ then max (-a j) 0 else 0) :=
  (summable_ite (summable_pos ha) _).sub (summable_ite (summable_neg ha) _)

lemma abs_grid_le {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) (δ : ℝ) (n : ℕ) :
    |grid a lam δ n| ≤ ∑' j, |a j| := by
  refine abs_tsum_le ha fun j => ?_
  rcases le_total 0 (a j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; split_ifs <;> simp
  · rw [max_eq_right h, max_eq_left (by linarith)]; split_ifs <;> simp

lemma grid_err_bounds {δ x t : ℝ} (lj : ℝ) {n : ℕ} (h1 : n * δ ≤ t) (h2 : t < (n + 1) * δ) :
    0 ≤ (if lj ≤ t then x else 0) - ((if lj ≤ n * δ then max x 0 else 0) -
      if lj < (n + 1) * δ then max (-x) 0 else 0) ∧
    (if lj ≤ t then x else 0) - ((if lj ≤ n * δ then max x 0 else 0) -
      if lj < (n + 1) * δ then max (-x) 0 else 0) ≤
      (Icc (lj - δ) (lj + δ)).indicator (fun _ => |x|) t := by
  have hd : lj ≤ n * δ → lj ≤ t := fun h => h.trans h1
  have hd' : lj ≤ t → lj < (n + 1) * δ := fun h => h.trans_lt h2
  by_cases hA : lj ≤ n * δ
  · have hB := hd hA
    have hC := hd' hB
    rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, max_sub_max, sub_self]
    exact ⟨le_rfl, indicator_nonneg (fun _ _ => abs_nonneg _) _⟩
  · by_cases hC : lj < (n + 1) * δ
    · have hm : t ∈ Icc (lj - δ) (lj + δ) := by
        push Not at hA; constructor <;> linarith
      rw [ite_eq_right hA, ite_eq_left hC, indicator_of_mem hm]
      rcases le_total 0 x with h | h
      · rw [max_eq_right (by linarith : -x ≤ 0), abs_of_nonneg h]
        split_ifs <;> constructor <;> linarith
      · rw [max_eq_left (by linarith : 0 ≤ -x), abs_of_nonpos h]
        split_ifs <;> constructor <;> linarith
    · have hB : ¬ lj ≤ t := fun h => hC (hd' h)
      rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC]
      simp only [sub_self, le_refl, true_and]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _

lemma cum_sub_grid {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) (δ t : ℝ) (n : ℕ) :
    cum a lam t - grid a lam δ n = ∑' j, ((if lam j ≤ t then a j else 0) -
      ((if lam j ≤ n * δ then max (a j) 0 else 0) -
        if lam j < (n + 1) * δ then max (-a j) 0 else 0)) :=
  (Summable.tsum_sub (summable_ite ha _) (summable_grid ha _ _ _)).symm

lemma grid_le_cum {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) {δ t : ℝ} {n : ℕ}
    (h1 : n * δ ≤ t) (h2 : t < (n + 1) * δ) : grid a lam δ n ≤ cum a lam t := by
  rw [← sub_nonneg, cum_sub_grid ha]
  exact tsum_nonneg fun j => (grid_err_bounds (lam j) h1 h2).1

lemma floor_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (⌊t / δ⌋₊ : ℝ) * δ ≤ t ∧ t < (⌊t / δ⌋₊ + 1) * δ := by
  constructor
  · exact (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity))
  · exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)

/-- The rounded cumulative sum. -/
noncomputable def rcum (a lam : J → ℝ) (δ t : ℝ) : ℝ := grid a lam δ ⌊t / δ⌋₊

lemma measurable_rcum (a lam : J → ℝ) (δ : ℝ) : Measurable (rcum a lam δ) :=
  (measurable_from_nat (f := grid a lam δ)).comp
    (Nat.measurable_floor.comp (measurable_id.div_const δ))

lemma lintegral_cum_sub_rcum [Countable J] {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (cum a lam t - rcum a lam δ t) ≤
      ENNReal.ofReal (2 * δ * ∑' j, |a j|) := by
  calc ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (cum a lam t - rcum a lam δ t)
      ≤ ∫⁻ t in Ici (0 : ℝ), ∑' j, (Icc (lam j - δ) (lam j + δ)).indicator
          (fun _ => ENNReal.ofReal |a j|) t := by
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        obtain ⟨h1, h2⟩ := floor_bounds hδ ht
        have hs := (summable_ite ha (fun j => lam j ≤ t)).sub (summable_grid ha lam δ ⌊t / δ⌋₊)
        rw [rcum, cum_sub_grid ha, ENNReal.ofReal_tsum_of_nonneg
          (fun j => (grid_err_bounds (lam j) h1 h2).1) hs]
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (ENNReal.ofReal_le_ofReal (grid_err_bounds (lam j) h1 h2).2).trans (le_of_eq ?_)
        by_cases h : t ∈ Icc (lam j - δ) (lam j + δ)
        · rw [indicator_of_mem h, indicator_of_mem h]
        · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
    _ ≤ ∫⁻ t, ∑' j, (Icc (lam j - δ) (lam j + δ)).indicator
          (fun _ => ENNReal.ofReal |a j|) t := setLIntegral_le_lintegral _ _
    _ = ∑' j, ENNReal.ofReal (2 * δ * |a j|) := by
        rw [lintegral_tsum fun j => (measurable_const.indicator measurableSet_Icc).aemeasurable]
        refine tsum_congr fun j => ?_
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (ha.mul_left _), tsum_mul_left]

lemma cum_sub_rcum_integrable [Countable J] {a : J → ℝ} (ha : Summable fun j => |a j|)
    (lam : J → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => cum a lam t - rcum a lam δ t) (Ici 0) ∧
    ∫ t in Ici (0 : ℝ), (cum a lam t - rcum a lam δ t) ≤ 2 * δ * ∑' j, |a j| := by
  have hm : Measurable fun t => cum a lam t - rcum a lam δ t :=
    (measurable_cum ha lam).sub (measurable_rcum a lam δ)
  have h0 : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] fun t => cum a lam t - rcum a lam δ t := by
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    obtain ⟨h1, h2⟩ := floor_bounds hδ ht
    exact sub_nonneg.2 (grid_le_cum ha lam h1 h2)
  have hV : 0 ≤ 2 * δ * ∑' j, |a j| := mul_nonneg (by linarith) (tsum_nonneg fun _ => abs_nonneg _)
  have hl := lintegral_cum_sub_rcum ha lam hδ
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hV hl

/-- Integrals of step functions on the grid against exponentials. -/
lemma step_integral {δ : ℝ} (hδ : 0 < δ) (v : ℕ → ℝ) (u : ℝ)
    (hint : IntegrableOn (fun t : ℝ => Real.exp (-u * t) * v ⌊t / δ⌋₊) (Ici 0)) :
    HasSum (fun n : ℕ => v n * Real.exp (-u * δ) ^ n)
      ((∫ t in Ici (0 : ℝ), Real.exp (-u * t) * v ⌊t / δ⌋₊) /
        ∫ t in Ico (0 : ℝ) δ, Real.exp (-u * t)) := by
  have hU : (⋃ n : ℕ, Ico (n * δ) ((n + 1 : ℕ) * δ)) = Ici (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨n, h, -⟩; exact le_trans (by positivity) h
    · intro ht; exact ⟨⌊t / δ⌋₊, by have := floor_bounds hδ ht; push_cast; exact this⟩
  have hfl : ∀ (n : ℕ) (t : ℝ), t ∈ Ico (n * δ) ((n + 1 : ℕ) * δ) → ⌊t / δ⌋₊ = n := by
    intro n t ht
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hδ.le)]
    constructor
    · rw [le_div_iff₀ hδ]; exact ht.1
    · rw [div_lt_iff₀ hδ]; have := ht.2; push_cast at this; exact this
  have hdis : Pairwise (Function.onFun Disjoint fun n : ℕ => Ico (n * δ) ((n + 1 : ℕ) * δ)) := by
    intro m n hmn
    refine disjoint_left.2 fun t h1 h2 => hmn ?_
    rw [← hfl m t h1, ← hfl n t h2]
  have h := hasSum_integral_iUnion (μ := volume) (fun n : ℕ => measurableSet_Ico) hdis
    (f := fun t : ℝ => Real.exp (-u * t) * v ⌊t / δ⌋₊) (by rw [hU]; exact hint)
  rw [hU] at h
  have hκ : 0 < ∫ t in Ico (0 : ℝ) δ, Real.exp (-u * t) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable
      (by fun_prop) _ _) (fun t => Real.exp_pos _) hδ
  have hn : ∀ n : ℕ, ∫ t in Ico (n * δ) ((n + 1 : ℕ) * δ), Real.exp (-u * t) * v ⌊t / δ⌋₊ =
      v n * Real.exp (-u * δ) ^ n * ∫ t in Ico (0 : ℝ) δ, Real.exp (-u * t) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun t => Real.exp (-u * t) * v n)
      (fun t ht => by dsimp only; rw [hfl n t ht]), integral_mul_const,
      integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hδ.le, ← intervalIntegral.integral_of_le (by
        push_cast; nlinarith)]
    have e : (fun t => Real.exp (-u * (t + n * δ))) =
        fun t => Real.exp (-u * δ) ^ n * Real.exp (-u * t) := by
      funext t; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := δ)
      (fun t => Real.exp (-u * t)) (n * δ)
    rw [e, intervalIntegral.integral_const_mul] at h2
    rw [show ((n + 1 : ℕ) : ℝ) * δ = δ + n * δ by push_cast; ring]
    rw [zero_add] at h2
    rw [← h2]; ring
  simp only [hn] at h
  have h3 := h.div_const (∫ t in Ico (0 : ℝ) δ, Real.exp (-u * t))
  simpa only [mul_div_assoc, div_self hκ.ne', mul_one] using h3

end PereiraPloskerTrumping
