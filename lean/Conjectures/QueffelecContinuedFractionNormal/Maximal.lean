import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A maximal inequality and bounded Birkhoff sums

For an ergodic map and an integrable function of negative mean, almost every sequence of Birkhoff
sums is bounded above. The proof is Garsia's. Applied to a function shifted by a constant this gives
the pointwise ergodic theorem.
-/

namespace QueffelecContinuedFractionNormal

open MeasureTheory Filter Topology

variable {X : Type*} {T : X → X} {g : X → ℝ}

/-- The running maximum of the first `n` Birkhoff sums, including the empty one. -/
def runMax (T : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (g x + runMax T g n (T x))

theorem runMax_nonneg (n : ℕ) (x : X) : 0 ≤ runMax T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem runMax_mono (x : X) : Monotone fun n => runMax T g n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing x with
  | zero => exact runMax_nonneg 1 x
  | succ n ih => exact max_le_max le_rfl (by linarith [ih (T x)])

theorem birkhoffSum_le_runMax (n : ℕ) (x : X) : birkhoffSum T g n x ≤ runMax T g n x := by
  induction n generalizing x with
  | zero => simp [runMax]
  | succ n ih =>
    rw [birkhoffSum_succ']
    exact le_max_of_le_right (by simpa using ih (T x))

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_runMax (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (runMax T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hg.add (ih.comp hT))

theorem integrable_runMax (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (runMax T g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih => exact (integrable_zero _ _ _).sup (hg.add (hT.integrable_comp_of_integrable ih))

theorem setIntegral_nonneg_of_runMax (hT : MeasurePreserving T μ μ) (hgm : Measurable g)
    (hg : Integrable g μ) (n : ℕ) : 0 ≤ ∫ x in {x | 0 < runMax T g (n + 1) x}, g x ∂μ := by
  set E := {x | 0 < runMax T g (n + 1) x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_runMax hT.measurable hgm (n + 1))
  have i1 := integrable_runMax hT hg (n + 1)
  have i0 := integrable_runMax hT hg n
  have i0' := hT.integrable_comp_of_integrable i0
  have e1 : ∫ x in E, g x ∂μ =
      ∫ x in E, runMax T g (n + 1) x ∂μ - ∫ x in E, runMax T g n (T x) ∂μ := by
    have := integral_sub i1.integrableOn (i0'.integrableOn (s := E))
    simp only [Function.comp_apply] at this
    rw [← this]
    refine setIntegral_congr_fun hE fun x hx => ?_
    have h : 0 < max 0 (g x + runMax T g n (T x)) := hx
    have h' : runMax T g (n + 1) x = g x + runMax T g n (T x) := by
      rcases lt_max_iff.1 h with h | h
      · exact absurd h (lt_irrefl _)
      · exact max_eq_right h.le
    simp only [h']; ring
  have e2 : ∫ x in E, runMax T g (n + 1) x ∂μ = ∫ x, runMax T g (n + 1) x ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact le_antisymm (not_lt.1 hx) (runMax_nonneg _ _)
  have e3 : ∫ x in E, runMax T g n (T x) ∂μ ≤ ∫ x, runMax T g n (T x) ∂μ :=
    setIntegral_le_integral i0' (Eventually.of_forall fun x => runMax_nonneg _ _)
  have e4 : ∫ x, runMax T g n (T x) ∂μ = ∫ x, runMax T g n x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable
      (measurable_runMax hT.measurable hgm n).aestronglyMeasurable, hT.map_eq]
  have e5 : ∫ x, runMax T g n x ∂μ ≤ ∫ x, runMax T g (n + 1) x ∂μ :=
    integral_mono i0 i1 fun x => runMax_mono x (Nat.le_succ n)
  linarith

/-- Birkhoff sums of a function with negative mean are almost surely bounded above. -/
theorem ae_bddAbove_birkhoffSum (hT : Ergodic T μ) (hgm : Measurable g)
    (hg : Integrable g μ) (hneg : ∫ x, g x ∂μ < 0) :
    ∀ᵐ x ∂μ, ∃ B, ∀ n, birkhoffSum T g n x ≤ B := by
  set U := {x | ∃ B : ℕ, ∀ n, runMax T g n x ≤ B} with hU
  have hUm : MeasurableSet U := by
    have : U = ⋃ B : ℕ, ⋂ n, {x | runMax T g n x ≤ B} := by ext; simp [hU]
    rw [this]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (measurable_runMax hT.measurable hgm n) measurable_const
  have hinv : T ⁻¹' U = U := by
    ext x
    constructor
    · rintro ⟨B, hB⟩
      obtain ⟨C, hC⟩ := exists_nat_ge (|g x| + B)
      refine ⟨C, fun n => ?_⟩
      have hC0 : (0 : ℝ) ≤ C := by positivity
      cases n with
      | zero => exact hC0
      | succ n => exact max_le hC0 (by linarith [le_abs_self (g x), hB n])
    · rintro ⟨B, hB⟩
      obtain ⟨C, hC⟩ := exists_nat_ge (|g x| + B)
      refine ⟨C, fun n => ?_⟩
      have := (le_max_right 0 (g x + runMax T g n (T x))).trans (hB (n + 1))
      linarith [neg_abs_le (g x)]
  have hfin : ∀ᵐ x ∂μ, x ∈ U → ∃ B, ∀ n, birkhoffSum T g n x ≤ B :=
    Eventually.of_forall fun x ⟨B, hB⟩ => ⟨B, fun n => (birkhoffSum_le_runMax n x).trans (hB n)⟩
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem hUm.nullMeasurableSet hinv.eventuallyEq with h | h
  · filter_upwards [h, hfin] with x h1 h2 using h2 h1
  · exfalso
    set E : ℕ → Set X := fun n => {x | 0 < runMax T g (n + 1) x}
    have hEm : ∀ n, MeasurableSet (E n) := fun n =>
      measurableSet_lt measurable_const (measurable_runMax hT.measurable hgm (n + 1))
    have hmono : Monotone E := fun m n hmn x hx =>
      lt_of_lt_of_le hx (runMax_mono x (Nat.succ_le_succ hmn))
    have hlim := tendsto_setIntegral_of_monotone hEm hmono hg.integrableOn
    have hfull : ∫ x in ⋃ n, E n, g x ∂μ = ∫ x, g x ∂μ := by
      rw [← setIntegral_univ (μ := μ)]
      refine setIntegral_congr_set ?_
      filter_upwards [h] with x hx
      refine propext ⟨fun _ => trivial, fun _ => ?_⟩
      by_contra hc
      refine hx ⟨0, fun n => ?_⟩
      have h1 : ¬ 0 < runMax T g (n + 1) x := fun h2 => hc (Set.mem_iUnion.2 ⟨n, h2⟩)
      push_cast
      exact (runMax_mono x (Nat.le_succ n)).trans (not_lt.1 h1)
    rw [hfull] at hlim
    have := ge_of_tendsto' hlim fun n =>
      setIntegral_nonneg_of_runMax hT.toMeasurePreserving hgm hg n
    linarith

/-- The pointwise ergodic theorem, for a measurable integrable function on a probability space. -/
theorem ae_tendsto_birkhoffSum_div [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hgm : Measurable g)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T g n x / n) atTop (𝓝 (∫ x, g x ∂μ)) := by
  set m := ∫ x, g x ∂μ with hm
  have shift : ∀ (σ c : ℝ) (n : ℕ) (x : X),
      birkhoffSum T (fun y => σ * g y - c) n x = σ * birkhoffSum T g n x - n * c := by
    intro σ c n x
    simp [birkhoffSum, Finset.sum_sub_distrib, Finset.mul_sum]
  have one : ∀ (σ : ℝ) (k : ℕ), ∀ᵐ x ∂μ, ∃ B, ∀ n : ℕ,
      σ * birkhoffSum T g n x - n * (σ * m + 1 / (k + 1)) ≤ B := by
    intro σ k
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    have := ae_bddAbove_birkhoffSum (g := fun y => σ * g y - (σ * m + 1 / (k + 1))) hT
      ((hgm.const_mul σ).sub_const _) ((hg.const_mul σ).sub (integrable_const _)) (by
        rw [integral_sub (hg.const_mul σ) (integrable_const _), integral_const_mul,
          integral_const]
        simp only [probReal_univ, one_smul, ← hm]
        linarith)
    simpa only [shift] using this
  have two : ∀ᵐ x ∂μ, ∀ k : ℕ, (∃ B, ∀ n : ℕ,
      1 * birkhoffSum T g n x - n * (1 * m + 1 / (k + 1)) ≤ B) ∧ ∃ B, ∀ n : ℕ,
      (-1) * birkhoffSum T g n x - n * ((-1) * m + 1 / (k + 1)) ≤ B :=
    ae_all_iff.2 fun k => (one 1 k).and (one (-1) k)
  filter_upwards [two] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨⟨B, hB⟩, C, hC⟩ := hx k
  obtain ⟨N, hN⟩ := exists_nat_gt ((|B| + |C|) / (ε / 2))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have h1 : |B| + |C| < n * (ε / 2) := by
    have := (div_lt_iff₀ (half_pos hε)).1 (hN.trans_le hnN)
    linarith
  have h2 : (n : ℝ) * (1 / (k + 1)) ≤ n * (ε / 2) := mul_le_mul_of_nonneg_left hk.le hn0.le
  rw [Real.dist_eq, abs_lt]
  have b1 := hB n
  have b2 := hC n
  constructor
  · rw [neg_lt_sub_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hn0]
    nlinarith [le_abs_self C, abs_nonneg B]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn0]
    nlinarith [le_abs_self B, abs_nonneg C]

end QueffelecContinuedFractionNormal
