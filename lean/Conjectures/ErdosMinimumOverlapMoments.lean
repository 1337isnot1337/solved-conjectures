import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Window-mass moments for the minimum-overlap constant

For a balanced measurable density `f : [0,2] → [0,1]` with complement `g = 1 - f`, both extended by
zero, let `C(t) = ∫ f(x) g(x+t) dx`, and let `cStar` be the infimum of `sup_t C(t)`.  The number
`momentBound n m` is the infimum of the caps of a finite relaxation by first and second moments of
the color masses in a randomly displaced grid.

* `moment_sandwich`: `L_{n,m} ≤ c_* ≤ (n L_{n,m} + 2m)/(n+m) + 1/(6m²)`.
* `moment_rate`, `moment_rate_explicit`: the error at `m = ⌈n^{1/3}⌉` is `O(n^{-2/3})`.
* `reconstruction_spec`, `cStar_le_of_cappedTable`: reconstruction with an arbitrary aggregate
  variance.
* `secant_sandwich`: the finite union of convex branches.
* `central_overlap_bound`, `central_overlap_eq_of_native`: the lag-zero inequality and its equality
  case.
* `two_prefix_test`: the variance test for two prefix masses.

Nothing here identifies `cStar` with the limit in the discrete problem of Erdős.
-/

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace ErdosMinimumOverlapMoments

noncomputable section

/-! ## The continuous minimum-overlap constant -/

/-- A measurable density `f : [0,2] → [0,1]`.  Only the values on the board `[0,2]` matter. -/
structure IsDensity (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  mem_unit : ∀ x ∈ Set.Icc (0 : ℝ) 2, f x ∈ Set.Icc (0 : ℝ) 1

/-- A balanced density has mass one, half the length of the board. -/
structure IsBalancedDensity (f : ℝ → ℝ) : Prop extends IsDensity f where
  mass : ∫ x in (0 : ℝ)..2, f x = 1

/-- The two colors on the board, extended by zero: `true` is `f`, `false` is `g = 1 - f`. -/
def color (f : ℝ → ℝ) : Bool → ℝ → ℝ
  | true => (Set.Icc (0 : ℝ) 2).indicator f
  | false => (Set.Icc (0 : ℝ) 2).indicator fun x => 1 - f x

/-- `C(t) = ∫ f(x) g(x+t) dx`. -/
def overlap (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, color f true x * color f false (x + t)

/-- The peak overlap `sup_t C(t)`. -/
def peak (f : ℝ → ℝ) : ℝ := ⨆ t : ℝ, overlap f t

/-- The constant `c_*`: the infimum of the peak overlap over balanced measurable densities. -/
def cStar : ℝ := sInf (peak '' {f | IsBalancedDensity f})

/-! ## Degree-two moment tables -/

/-- Formal cell masses: `(true, i)` is `A_i` and `(false, i)` is `B_i`, for `0 ≤ i ≤ n`. -/
abbrev Cell (n : ℕ) := Bool × Fin (n + 1)

/-- Affine polynomials in the formal cell masses. -/
abbrev Aff (n : ℕ) := MvPolynomial.restrictTotalDegree (Cell n) ℝ 1

/-- Polynomials of degree at most two in the formal cell masses. -/
abbrev Quad (n : ℕ) := MvPolynomial.restrictTotalDegree (Cell n) ℝ 2

/-- The constant polynomial one. -/
def quadOne (n : ℕ) : Quad n :=
  ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)⟩

/-- An affine polynomial has degree at most two. -/
def affQuad {n : ℕ} (p : Aff n) : Quad n :=
  ⟨p.1, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (((MvPolynomial.mem_restrictTotalDegree _ _ _).1 p.2).trans one_le_two)⟩

/-- The product of two affine polynomials. -/
def affMul {n : ℕ} (p q : Aff n) : Quad n :=
  ⟨p.1 * q.1, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    ((MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 p.2)
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 q.2)))⟩

/-- The variable `A_i` (`c = true`) or `B_i` (`c = false`), zero outside `0, …, n`. -/
def cell (n : ℕ) (c : Bool) (i : ℤ) : Aff n :=
  if h : 0 ≤ i ∧ i ≤ n then
    ⟨MvPolynomial.X (c, ⟨i.toNat, by omega⟩),
      (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)⟩
  else 0

/-- The window sum `W_i = ∑_{h < m} A_{i+h}`, or the corresponding sum of the `B`'s. -/
def window (n m : ℕ) (c : Bool) (i : ℤ) : Aff n := ∑ h ∈ Finset.range m, cell n c (i + h)

/-- `Var_L(W) = L(W²) - L(W)²`. -/
def tableVar {n : ℕ} (L : Quad n →ₗ[ℝ] ℝ) (W : Aff n) : ℝ := L (affMul W W) - L (affQuad W) ^ 2

/-- The mean capacity `b_i` of a randomly displaced cell. -/
def capacity (n : ℕ) (i : ℤ) : ℝ := if i = 0 ∨ i = n then 1 / 2 else 1

/-- A moment table: a normalized linear functional on polynomials of degree at most two which is
nonnegative on squares of affine polynomials. -/
structure IsMomentTable {n : ℕ} (L : Quad n →ₗ[ℝ] ℝ) : Prop where
  one : L (quadOne n) = 1
  sq_nonneg : ∀ q : Aff n, 0 ≤ L (affMul q q)

/-- Conditions 1 and 2 of the relaxation, with cap `U`. -/
structure IsCappedTable {n : ℕ} (L : Quad n →ₗ[ℝ] ℝ) (U : ℝ) : Prop extends IsMomentTable L where
  mean_nonneg : ∀ c, ∀ i ∈ Finset.Icc (0 : ℤ) n, 0 ≤ L (affQuad (cell n c i))
  mean_add : ∀ i ∈ Finset.Icc (0 : ℤ) n,
    L (affQuad (cell n true i)) + L (affQuad (cell n false i)) = capacity n i
  mean_total : ∀ c, ∑ i ∈ Finset.Icc (0 : ℤ) n, L (affQuad (cell n c i)) = n / 2
  cap_nonneg : 0 ≤ U
  lag : ∀ j : ℤ, 2 / (n : ℝ) *
    ∑ i ∈ Finset.Icc (0 : ℤ) n, L (affMul (cell n true i) (cell n false (i + j))) ≤ U

/-- The aggregate window variance `T`. -/
def aggregateVar {n : ℕ} (m : ℕ) (L : Quad n →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 - m : ℤ) n,
    (tableVar L (window n m true i) + tableVar L (window n m false i))

/-- Feasibility for the relaxation, including the aggregate variance constraint (2). -/
structure IsFeasible {n : ℕ} (m : ℕ) (L : Quad n →ₗ[ℝ] ℝ) (U : ℝ) : Prop
    extends IsCappedTable L U where
  variance : aggregateVar m L ≤ ((n : ℝ) + m) / 6

/-- `L_{n,m}`: the infimum of the feasible caps. -/
def momentBound (n m : ℕ) : ℝ := sInf {U | ∃ L : Quad n →ₗ[ℝ] ℝ, IsFeasible m L U}

/-! ## Elementary facts about the colors -/

lemma IsDensity.color_measurable {f : ℝ → ℝ} (hf : IsDensity f) (c : Bool) :
    Measurable (color f c) := by
  cases c
  · exact (measurable_const.sub hf.measurable).indicator measurableSet_Icc
  · exact hf.measurable.indicator measurableSet_Icc

lemma IsDensity.color_nonneg {f : ℝ → ℝ} (hf : IsDensity f) (c : Bool) (x : ℝ) :
    0 ≤ color f c x := by
  cases c <;> simp only [color] <;> refine Set.indicator_nonneg (fun y hy => ?_) x
  · linarith [(hf.mem_unit y hy).2]
  · exact (hf.mem_unit y hy).1

lemma IsDensity.color_le_one {f : ℝ → ℝ} (hf : IsDensity f) (c : Bool) (x : ℝ) :
    color f c x ≤ 1 := by
  cases c <;> simp only [color] <;> refine Set.indicator_le' (fun y hy => ?_) (fun _ _ => zero_le_one) x
  · linarith [(hf.mem_unit y hy).1]
  · exact (hf.mem_unit y hy).2

lemma color_eq_zero {f : ℝ → ℝ} (c : Bool) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 2) :
    color f c x = 0 := by
  cases c <;> simp [color, hx]

lemma color_add (f : ℝ → ℝ) (x : ℝ) :
    color f true x + color f false x = (Set.Icc (0 : ℝ) 2).indicator (fun _ => 1) x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 2 <;> simp [color, hx]

lemma IsDensity.color_integrable {f : ℝ → ℝ} (hf : IsDensity f) (c : Bool) :
    Integrable (color f c) := by
  have h : Integrable ((Set.Icc (0 : ℝ) 2).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine h.mono' (hf.color_measurable c).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf.color_nonneg c x)]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
  · simpa [hx] using hf.color_le_one c x
  · simp [color_eq_zero c hx, hx]

lemma IsDensity.overlap_integrable {f : ℝ → ℝ} (hf : IsDensity f) (t : ℝ) :
    Integrable fun x => color f true x * color f false (x + t) := by
  refine (hf.color_integrable true).mono'
    ((hf.color_measurable true).mul
      ((hf.color_measurable false).comp (measurable_id.add_const t))).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf.color_nonneg _ _) (hf.color_nonneg _ _))]
  exact mul_le_of_le_one_right (hf.color_nonneg _ _) (hf.color_le_one _ _)

lemma IsDensity.overlap_nonneg {f : ℝ → ℝ} (hf : IsDensity f) (t : ℝ) : 0 ≤ overlap f t :=
  integral_nonneg fun _ => mul_nonneg (hf.color_nonneg _ _) (hf.color_nonneg _ _)

lemma IsDensity.overlap_bdd {f : ℝ → ℝ} (hf : IsDensity f) : BddAbove (Set.range (overlap f)) := by
  refine ⟨∫ x, color f true x, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact integral_mono (hf.overlap_integrable t) (hf.color_integrable true) fun x =>
    mul_le_of_le_one_right (hf.color_nonneg _ _) (hf.color_le_one _ _)

lemma IsDensity.overlap_le_peak {f : ℝ → ℝ} (hf : IsDensity f) (t : ℝ) : overlap f t ≤ peak f :=
  le_ciSup hf.overlap_bdd t

lemma IsDensity.peak_nonneg {f : ℝ → ℝ} (hf : IsDensity f) : 0 ≤ peak f :=
  (hf.overlap_nonneg 0).trans (hf.overlap_le_peak 0)

lemma cStar_le {f : ℝ → ℝ} (hf : IsBalancedDensity f) : cStar ≤ peak f :=
  csInf_le ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact hg.toIsDensity.peak_nonneg⟩ ⟨f, hf, rfl⟩

lemma isBalancedDensity_half : IsBalancedDensity fun _ => 1 / 2 where
  measurable := measurable_const
  mem_unit := fun _ _ => by constructor <;> norm_num
  mass := by simp

lemma cStar_nonneg : 0 ≤ cStar :=
  le_csInf ⟨_, _, isBalancedDensity_half, rfl⟩
    (by rintro _ ⟨g, hg, rfl⟩; exact hg.toIsDensity.peak_nonneg)

lemma cell_of_not_mem {n : ℕ} (c : Bool) {i : ℤ} (hi : i ∉ Finset.Icc (0 : ℤ) n) :
    cell n c i = 0 := by
  rw [Finset.mem_Icc] at hi
  exact dite_eq_right hi

/-! ## Step profiles -/

lemma integral_cells {H : ℝ → ℝ} (hH : Integrable H) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (h0 : ∀ x, x ∉ Set.Ico (0 : ℝ) (N * δ) → H x = 0) :
    ∫ x, H x = ∫ y in (0 : ℝ)..δ, ∑ k ∈ Finset.range N, H (y + k * δ) := by
  have h1 : ∫ x, H x = ∫ x in (0 : ℝ)..(N * δ), H x := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  rw [h1, intervalIntegral.integral_finsetSum]
  · have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := H)
      (a := fun k : ℕ => (k : ℝ) * δ) (n := N) (fun k _ => hH.intervalIntegrable)
    simp only [Nat.cast_zero, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_comp_add_right (fun x => H x)]
    congr 1 <;> push_cast <;> ring
  · intro k _
    exact (hH.comp_add_right ((k : ℝ) * δ)).intervalIntegrable

/-- The step function with value `P k` on `[kδ,(k+1)δ)`. -/
def stepFun (δ : ℝ) (P : ℤ → ℝ) (x : ℝ) : ℝ := P ⌊x / δ⌋

lemma stepFun_measurable (δ : ℝ) (P : ℤ → ℝ) : Measurable (stepFun δ P) :=
  (measurable_of_countable P).comp (Int.measurable_floor.comp (measurable_id.div_const δ))

lemma stepFun_add {δ : ℝ} (hδ : 0 < δ) (P : ℤ → ℝ) (y : ℝ) (k : ℕ) :
    stepFun δ P (y + k * δ) = P (k + ⌊y / δ⌋) := by
  unfold stepFun
  rw [add_div, mul_div_cancel_right₀ _ hδ.ne', Int.floor_add_natCast, add_comm]

lemma stepFun_zero {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {P : ℤ → ℝ}
    (h0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → P i = 0) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) (N * δ)) :
    stepFun δ P x = 0 := by
  apply h0
  rintro ⟨h1, h2⟩
  apply hx
  rw [Int.floor_nonneg] at h1
  have h3 : x / δ < N := by
    have := Int.floor_lt.1 h2
    simpa using this
  exact ⟨by simpa [div_mul_cancel₀ _ hδ.ne'] using mul_nonneg h1 hδ.le, (div_lt_iff₀ hδ).1 h3⟩

lemma floor_div_zero {δ y : ℝ} (hδ : 0 < δ) (hy : y ∈ Set.Ioo 0 δ) : ⌊y / δ⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  exact ⟨(div_pos hy.1 hδ).le, (div_lt_one hδ).2 hy.2⟩

lemma stepFun_integrable {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {P : ℤ → ℝ}
    (h0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → P i = 0) (hP : ∀ i, 0 ≤ P i) (hP1 : ∀ i, P i ≤ 1) :
    Integrable (stepFun δ P) := by
  have h : Integrable ((Set.Ico (0 : ℝ) (N * δ)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp [ENNReal.mul_eq_top]))
  refine h.mono' (stepFun_measurable δ P).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ stepFun δ P x from hP _)]
  by_cases hx : x ∈ Set.Ico (0 : ℝ) (N * δ)
  · rw [Set.indicator_of_mem hx]; exact hP1 _
  · rw [stepFun_zero hδ h0 hx, Set.indicator_of_notMem hx]

lemma integral_stepFun {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {P : ℤ → ℝ}
    (h0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → P i = 0) (hP : ∀ i, 0 ≤ P i) (hP1 : ∀ i, P i ≤ 1) :
    ∫ x, stepFun δ P x = δ * ∑ k ∈ Finset.range N, P k := by
  rw [integral_cells (stepFun_integrable hδ h0 hP hP1) hδ N fun x hx => stepFun_zero hδ h0 hx]
  have : ∫ y in (0 : ℝ)..δ, ∑ k ∈ Finset.range N, stepFun δ P (y + k * δ)
      = ∫ _ in (0 : ℝ)..δ, ∑ k ∈ Finset.range N, P k := by
    refine intervalIntegral.integral_congr_Ioo_of_le hδ.le fun y hy => ?_
    simp only [stepFun_add hδ, floor_div_zero hδ hy, add_zero]
  rw [this]; simp

lemma integral_stepFun_mul_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {P Q : ℤ → ℝ}
    (h0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → P i = 0) (hP : ∀ i, 0 ≤ P i) (hP1 : ∀ i, P i ≤ 1)
    (hQ : ∀ i, 0 ≤ Q i) (hQ1 : ∀ i, Q i ≤ 1) {M : ℝ}
    (hM : ∀ j : ℤ, ∑ k ∈ Finset.range N, P k * Q (k + j) ≤ M) (t : ℝ) :
    Integrable (fun x => stepFun δ P x * stepFun δ Q (x + t)) ∧
    ∫ x, stepFun δ P x * stepFun δ Q (x + t) ≤ δ * M := by
  have hi : Integrable (fun x => stepFun δ P x * stepFun δ Q (x + t)) := by
    refine (stepFun_integrable hδ h0 hP hP1).mono' ((stepFun_measurable δ P).mul
      ((stepFun_measurable δ Q).comp (measurable_id.add_const t))).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ stepFun δ P x * stepFun δ Q (x + t) from
      mul_nonneg (hP _) (hQ _))]
    exact mul_le_of_le_one_right (hP _) (hQ1 _)
  refine ⟨hi, ?_⟩
  rw [integral_cells hi hδ N fun x hx => by rw [stepFun_zero hδ h0 hx, zero_mul]]
  have h2 : ∫ y in (0 : ℝ)..δ, M = δ * M := by simp
  rw [← h2]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hδ.le ?_ (by simp) fun y hy => ?_
  · refine (IntervalIntegrable.sum (Finset.range N)
      (f := fun k y => stepFun δ P (y + k * δ) * stepFun δ Q (y + k * δ + t)) fun k _ => ?_).congr
      (fun y _ => by simp)
    exact (hi.comp_add_right ((k : ℝ) * δ)).intervalIntegrable
  · have : ∀ k ∈ Finset.range N, stepFun δ P (y + k * δ) * stepFun δ Q (y + k * δ + t)
        = P k * Q (k + ⌊(y + t) / δ⌋) := fun k _ => by
      rw [add_right_comm, stepFun_add hδ, stepFun_add hδ, floor_div_zero hδ hy, add_zero]
    rw [Finset.sum_congr rfl this]
    exact hM _

/-- The density `p + d = (1 + p - q)/2` obtained from two step functions `p, q` with cells of length
`δ` by adding `d = (1 - p - q)/2` to both colors. -/
def completedStep (δ : ℝ) (P Q : ℤ → ℝ) (x : ℝ) : ℝ := (1 + stepFun δ P x - stepFun δ Q x) / 2

/-- Two step profiles of equal mass `δS` with `P + Q ≤ 1` are completed to a balanced density by
splitting the missing capacity equally between the colors. -/
theorem completedStep_spec {N : ℕ} (hN : 0 < N) {P Q : ℤ → ℝ} {S M : ℝ}
    (hP0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → P i = 0) (hQ0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → Q i = 0)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hPQ : ∀ i, P i + Q i ≤ 1)
    (hSP : ∑ k ∈ Finset.range N, P k = S) (hSQ : ∑ k ∈ Finset.range N, Q k = S)
    (hM : ∀ j : ℤ, ∑ k ∈ Finset.range N, P k * Q (k + j) ≤ M) :
    IsBalancedDensity (completedStep (2 / N) P Q) ∧
      peak (completedStep (2 / N) P Q) ≤ 2 / N * M + (2 - 2 * (2 / N * S)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 / N := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hNδ : (N : ℝ) * δ = 2 := by rw [hδdef]; field_simp
  rw [← hδdef]
  have hP1 : ∀ i, P i ≤ 1 := fun i => by linarith [hPQ i, hQ i]
  have hQ1 : ∀ i, Q i ≤ 1 := fun i => by linarith [hPQ i, hP i]
  set p := stepFun δ P with hp
  set q := stepFun δ Q with hq
  have hpi : Integrable p := stepFun_integrable hδ hP0 hP hP1
  have hqi : Integrable q := stepFun_integrable hδ hQ0 hQ hQ1
  have hpI : ∫ x, p x = δ * S := by rw [hp, integral_stepFun hδ hP0 hP hP1, hSP]
  have hqI : ∫ x, q x = δ * S := by rw [hq, integral_stepFun hδ hQ0 hQ hQ1, hSQ]
  let e : ℝ → ℝ := (Set.Icc (0 : ℝ) 2).indicator fun _ => (1 : ℝ)
  have hei : Integrable e :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have heI : ∫ x, e x = 2 := by
    simp only [e]; rw [integral_indicator measurableSet_Icc]; simp
  have hp0 : ∀ x, x ∉ Set.Icc (0 : ℝ) 2 → p x = 0 := fun x hx =>
    stepFun_zero hδ hP0 fun h => hx ⟨h.1, by rw [← hNδ]; exact h.2.le⟩
  have hq0 : ∀ x, x ∉ Set.Icc (0 : ℝ) 2 → q x = 0 := fun x hx =>
    stepFun_zero hδ hQ0 fun h => hx ⟨h.1, by rw [← hNδ]; exact h.2.le⟩
  let d : ℝ → ℝ := fun x => (e x - p x - q x) / 2
  have hdi : Integrable d := ((hei.sub hpi).sub hqi).div_const 2
  have hdI : ∫ x, d x = 1 - δ * S := by
    simp only [d]
    have h1 : Integrable fun x => e x - p x := hei.sub hpi
    rw [integral_div, integral_sub h1 hqi, integral_sub hei hpi, heI, hpI, hqI]; ring
  let f : ℝ → ℝ := fun x => (1 + p x - q x) / 2
  have hfm : Measurable f :=
    ((measurable_const.add (stepFun_measurable δ P)).sub (stepFun_measurable δ Q)).div_const 2
  have hfA : ∀ x, color f true x = p x + d x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · simp only [color, f, d, e, Set.indicator_of_mem hx]; ring
    · simp only [color, f, d, e, Set.indicator_of_notMem hx, hp0 x hx, hq0 x hx]; ring
  have hfB : ∀ x, color f false x = q x + d x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · simp only [color, f, d, e, Set.indicator_of_mem hx]; ring
    · simp only [color, f, d, e, Set.indicator_of_notMem hx, hp0 x hx, hq0 x hx]; ring
  have hd0 : ∀ x, 0 ≤ d x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · simp only [d, e, Set.indicator_of_mem hx]; have := hPQ ⌊x / δ⌋
      simp only [hp, hq, stepFun]; linarith
    · simp only [d, e, Set.indicator_of_notMem hx, hp0 x hx, hq0 x hx]; norm_num
  have hden : IsDensity f := ⟨hfm, fun x _ => by
    have h1 := hPQ ⌊x / δ⌋
    have h2 := hP ⌊x / δ⌋
    have h3 := hQ ⌊x / δ⌋
    simp only [f, hp, hq, stepFun]
    constructor <;> linarith⟩
  have hbal : IsBalancedDensity f := ⟨hden, by
    have h1 : ∫ x in (0 : ℝ)..2, f x = ∫ x, color f true x := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      simp only [color]; rw [integral_indicator measurableSet_Icc]
    rw [h1]; simp only [hfA]
    rw [integral_add hpi hdi, hpI, hdI]; ring⟩
  refine ⟨hbal, ciSup_le fun t => ?_⟩
  change overlap f t ≤ _
  obtain ⟨hmi, hmI⟩ := integral_stepFun_mul_le hδ hP0 hP hP1 hQ hQ1 hM t
  have hdt : Integrable fun x => d (x + t) := hdi.comp_add_right t
  have hdtI : ∫ x, d (x + t) = 1 - δ * S := by rw [integral_add_right_eq_self d t, hdI]
  have hle : overlap f t ≤ ∫ x, (p x * q (x + t) + (d x + d (x + t))) := by
    refine integral_mono (hden.overlap_integrable t) (hmi.add (hdi.add hdt)) fun x => ?_
    have h1 := hden.color_le_one false (x + t)
    simp only [hfA, hfB] at h1 ⊢
    have h2 : p x ≤ 1 := hP1 _
    nlinarith [hd0 x, hd0 (x + t), mul_le_mul_of_nonneg_left h1 (hd0 x),
      mul_le_mul_of_nonneg_right h2 (hd0 (x + t))]
  have hdd : Integrable fun x => d x + d (x + t) := hdi.add hdt
  have hmi' : Integrable fun x => p x * q (x + t) := hmi
  change ∫ x, p x * q (x + t) ≤ _ at hmI
  rw [integral_add hmi' hdd, integral_add hdi hdt, hdI, hdtI] at hle
  linarith

/-! ## Algebra of moment tables -/

lemma affQuad_sum {n : ℕ} {ι : Type*} (s : Finset ι) (W : ι → Aff n) :
    affQuad (∑ i ∈ s, W i) = ∑ i ∈ s, affQuad (W i) := by
  apply Subtype.ext; simp [affQuad]

lemma affMul_sum_sum {n : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ) (W : ι → Aff n)
    (V : κ → Aff n) :
    affMul (∑ i ∈ s, W i) (∑ j ∈ t, V j) = ∑ i ∈ s, ∑ j ∈ t, affMul (W i) (V j) := by
  apply Subtype.ext; simp [affMul, Finset.sum_mul_sum]

lemma affQuad_zero {n : ℕ} : affQuad (0 : Aff n) = 0 := by apply Subtype.ext; simp [affQuad]

lemma affMul_zero {n : ℕ} (W : Aff n) : affMul W 0 = 0 := by apply Subtype.ext; simp [affMul]

lemma zero_affMul {n : ℕ} (W : Aff n) : affMul 0 W = 0 := by apply Subtype.ext; simp [affMul]

/-- Constants as affine polynomials. -/
def affConst (n : ℕ) (c : ℝ) : Aff n :=
  ⟨MvPolynomial.C c, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)⟩

lemma affMul_shifted {n : ℕ} (W V : Aff n) (c : ℝ) :
    affMul (W + V - affConst n c) (W + V - affConst n c) =
      affMul W W + (2 : ℝ) • affMul W V + affMul V V - (2 * c) • affQuad W - (2 * c) • affQuad V
        + (c ^ 2) • quadOne n := by
  apply Subtype.ext
  simp only [affMul, affQuad, quadOne, affConst, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
  have : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Cell n) ℝ) = 2 := map_ofNat _ 2
  rw [this]; ring

/-- Covariance bound from positivity on squares of affine polynomials. -/
lemma IsMomentTable.mul_means_le {n : ℕ} {L : Quad n →ₗ[ℝ] ℝ} (hL : IsMomentTable L)
    (W V : Aff n) :
    L (affQuad W) * L (affQuad V) ≤ L (affMul W V) + (tableVar L W + tableVar L V) / 2 := by
  have h := hL.sq_nonneg (W + V - affConst n (L (affQuad W) + L (affQuad V)))
  rw [affMul_shifted] at h
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hL.one] at h
  unfold tableVar
  nlinarith

lemma IsMomentTable.tableVar_nonneg {n : ℕ} {L : Quad n →ₗ[ℝ] ℝ} (hL : IsMomentTable L)
    (W : Aff n) : 0 ≤ tableVar L W := by
  have h := hL.mul_means_le W W
  unfold tableVar at *
  nlinarith

lemma window_of_not_mem {n m : ℕ} (c : Bool) {i : ℤ} (hi : i ∉ Finset.Icc (1 - m : ℤ) n) :
    window n m c i = 0 := by
  rw [Finset.mem_Icc] at hi
  refine Finset.sum_eq_zero fun h hh => cell_of_not_mem c ?_
  rw [Finset.mem_range] at hh
  rw [Finset.mem_Icc]
  omega

/-! ## Index bookkeeping -/

lemma sum_shift_window {n m h : ℕ} (hh : h < m) {φ : ℤ → ℝ}
    (h0 : ∀ i, i ∉ Finset.Icc (0 : ℤ) n → φ i = 0) :
    ∑ k ∈ Finset.range (n + m), φ ((k : ℤ) + 1 - m + h) = ∑ i ∈ Finset.Icc (0 : ℤ) n, φ i := by
  symm
  refine Finset.sum_of_injOn (fun i : ℤ => (i + m - 1 - h).toNat) ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb hab
    omega
  · intro a ha
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro k _ hk
    apply h0
    intro hmem
    apply hk
    rw [Finset.mem_Icc] at hmem
    refine ⟨(k : ℤ) + 1 - m + h, by simpa using hmem, ?_⟩
    simp only
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    congr 1
    omega

lemma sum_window_range (n m : ℕ) (φ : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 - m : ℤ) n, φ i = ∑ k ∈ Finset.range (n + m), φ ((k : ℤ) + 1 - m) := by
  refine Finset.sum_nbij' (fun i : ℤ => (i + m - 1).toNat) (fun k : ℕ => (k : ℤ) + 1 - m)
    ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

lemma sum_shift_le {N : ℕ} {ψ : ℤ → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (h0 : ∀ i : ℤ, ¬ (0 ≤ i ∧ i < N) → ψ i = 0) (j : ℤ) :
    ∑ k ∈ Finset.range N, ψ (k + j) ≤ ∑ k ∈ Finset.range N, ψ k := by
  have e1 : ∑ k ∈ Finset.range N, ψ (k + j) =
      ∑ i ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ) + j), ψ i := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  have e2 : ∑ k ∈ Finset.range N, ψ k = ∑ i ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)), ψ i := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  rw [e1, e2, ← Finset.sum_filter_add_sum_filter_not _
    (fun i => i ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)))]
  have h3 : ∑ i ∈ ((Finset.range N).image (fun k : ℕ => (k : ℤ) + j)).filter
      (fun i => ¬ i ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ))), ψ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => h0 i fun hc => (Finset.mem_filter.1 hi).2 ?_
    exact Finset.mem_image.2 ⟨i.toNat, Finset.mem_range.2 (by omega), by omega⟩
  rw [h3, add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
    fun i _ _ => hψ i

/-! ## Reconstruction of a density from a table -/

/-- The step height `L(W_{k+1-m}) / m` of one color on the `k`-th of `n + m` consecutive cells. -/
def windowHeight (n m : ℕ) (L : Quad n →ₗ[ℝ] ℝ) (c : Bool) (k : ℤ) : ℝ :=
  L (affQuad (window n m c (k + 1 - m))) / m

/-- The profile reconstructed from a table: the window heights on `n + m` cells of length
`2/(n+m)`, with the missing capacity split equally between the colors. -/
def reconstruction (n m : ℕ) (L : Quad n →ₗ[ℝ] ℝ) : ℝ → ℝ :=
  completedStep (2 / ((n + m : ℕ) : ℝ)) (windowHeight n m L true) (windowHeight n m L false)

/-- Formula (4): for every capped table, with any value of the aggregate variance, the
reconstructed profile is a balanced density with the displayed peak bound. -/
theorem reconstruction_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L : Quad n →ₗ[ℝ] ℝ} {U : ℝ}
    (hL : IsCappedTable L U) :
    IsBalancedDensity (reconstruction n m L) ∧ peak (reconstruction n m L) ≤
      ((n : ℝ) * U + 2 * m) / (n + m) + aggregateVar m L / ((n + m) * (m : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- means of single cells, extended by zero
  have hc0 : ∀ c, ∀ i, i ∉ Finset.Icc (0 : ℤ) n → L (affQuad (cell n c i)) = 0 := fun c i hi => by
    rw [cell_of_not_mem c hi, affQuad_zero, map_zero]
  have hcn : ∀ c i, 0 ≤ L (affQuad (cell n c i)) := fun c i => by
    by_cases hi : i ∈ Finset.Icc (0 : ℤ) n
    · exact hL.mean_nonneg c i hi
    · rw [hc0 c i hi]
  have hcs : ∀ i, L (affQuad (cell n true i)) + L (affQuad (cell n false i)) ≤ 1 := fun i => by
    by_cases hi : i ∈ Finset.Icc (0 : ℤ) n
    · rw [hL.mean_add i hi]; unfold capacity; split_ifs <;> norm_num
    · rw [hc0 _ i hi, hc0 _ i hi]; norm_num
  let w : Bool → ℤ → ℝ := fun c k => L (affQuad (window n m c (k + 1 - m)))
  have hw : ∀ c k, w c k = ∑ h ∈ Finset.range m, L (affQuad (cell n c (k + 1 - m + h))) :=
    fun c k => by simp only [w, window, affQuad_sum, map_sum]
  have hw0 : ∀ c, ∀ k : ℤ, ¬ (0 ≤ k ∧ k < ((n + m : ℕ) : ℤ)) → w c k = 0 := fun c k hk => by
    simp only [w]
    rw [window_of_not_mem c, affQuad_zero, map_zero]
    rw [Finset.mem_Icc]; push_cast at hk; omega
  have hwn : ∀ c k, 0 ≤ w c k := fun c k => by
    rw [hw]; exact Finset.sum_nonneg fun h _ => hcn _ _
  have hws : ∀ k, w true k + w false k ≤ m := fun k => by
    rw [hw, hw, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ h ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun h _ => hcs _
      _ = m := by simp
  have hwt : ∀ c, ∑ k ∈ Finset.range (n + m), w c k = m * (n / 2) := fun c => by
    simp only [hw]
    rw [Finset.sum_comm]
    calc _ = ∑ h ∈ Finset.range m, ((n : ℝ) / 2) := Finset.sum_congr rfl fun h hh => by
          rw [sum_shift_window (Finset.mem_range.1 hh) (hc0 c), hL.mean_total c]
      _ = m * (n / 2) := by simp
  -- the lag inequality for windows
  have hlag : ∀ j : ℤ, ∑ k ∈ Finset.range (n + m), L (affMul (window n m true ((k : ℤ) + 1 - m))
      (window n m false ((k : ℤ) + j + 1 - m))) ≤ (m : ℝ) ^ 2 * (n * U / 2) := fun j => by
    simp only [window, affMul_sum_sum, map_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ h ∈ Finset.range m, (m : ℝ) * (n * U / 2) := Finset.sum_le_sum fun h hh => ?_
      _ = _ := by simp; ring
    rw [Finset.sum_comm]
    calc _ ≤ ∑ h' ∈ Finset.range m, (n * U / 2 : ℝ) := Finset.sum_le_sum fun h' _ => ?_
      _ = _ := by simp
    have h1 := sum_shift_window (n := n) (Finset.mem_range.1 hh)
      (φ := fun i => L (affMul (cell n true i) (cell n false (i + (j + h' - h)))))
      (fun i hi => by rw [cell_of_not_mem true hi, zero_affMul, map_zero])
    have h2 := hL.lag (j + h' - h)
    rw [← h1, div_mul_eq_mul_div, div_le_iff₀ hn'] at h2
    calc _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [show (k : ℤ) + j + 1 - m + h' = (k : ℤ) + 1 - m + h + (j + h' - h) by ring]
      _ ≤ _ := by linarith
  have hvar : ∀ j : ℤ, ∑ k ∈ Finset.range (n + m),
      (tableVar L (window n m true ((k : ℤ) + 1 - m)) +
        tableVar L (window n m false ((k : ℤ) + j + 1 - m))) ≤ aggregateVar m L := fun j => by
    unfold aggregateVar
    rw [sum_window_range, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    refine sum_shift_le (ψ := fun k => tableVar L (window n m false (k + 1 - m)))
      (fun _ => hL.tableVar_nonneg _) (fun k hk => ?_) j
    rw [window_of_not_mem false]
    · simp [tableVar, affQuad_zero, affMul_zero]
    · rw [Finset.mem_Icc]; push_cast at hk; omega
  have hM : ∀ j : ℤ, ∑ k ∈ Finset.range (n + m), w true k / m * (w false (k + j) / m) ≤
      n * U / 2 + aggregateVar m L / (2 * (m : ℝ) ^ 2) := fun j => by
    have h1 : ∑ k ∈ Finset.range (n + m), w true k * w false (k + j) ≤
        (m : ℝ) ^ 2 * (n * U / 2) + aggregateVar m L / 2 := by
      calc _ ≤ ∑ k ∈ Finset.range (n + m), (L (affMul (window n m true ((k : ℤ) + 1 - m))
              (window n m false ((k : ℤ) + j + 1 - m))) +
              (tableVar L (window n m true ((k : ℤ) + 1 - m)) +
                tableVar L (window n m false ((k : ℤ) + j + 1 - m))) / 2) :=
            Finset.sum_le_sum fun k _ => hL.mul_means_le _ _
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]
            linarith [hlag j, hvar j]
    calc _ = (∑ k ∈ Finset.range (n + m), w true k * w false (k + j)) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by field_simp
      _ ≤ ((m : ℝ) ^ 2 * (n * U / 2) + aggregateVar m L / 2) / (m : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  have key := completedStep_spec (N := n + m) (by omega)
    (P := fun k => w true k / m) (Q := fun k => w false k / m) (S := n / 2)
    (fun k hk => by rw [hw0 _ k hk, zero_div])
    (fun k hk => by rw [hw0 _ k hk, zero_div])
    (fun k => div_nonneg (hwn _ _) hm'.le) (fun k => div_nonneg (hwn _ _) hm'.le)
    (fun k => by rw [← add_div]; exact (div_le_one hm').2 (hws k))
    (by rw [← Finset.sum_div, hwt]; field_simp) (by rw [← Finset.sum_div, hwt]; field_simp) hM
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  push_cast
  field_simp
  ring

/-- Formula (4) as a bound on the infimum `c_*`. -/
theorem cStar_le_of_cappedTable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L : Quad n →ₗ[ℝ] ℝ} {U : ℝ}
    (hL : IsCappedTable L U) :
    cStar ≤ ((n : ℝ) * U + 2 * m) / (n + m) + aggregateVar m L / ((n + m) * (m : ℝ) ^ 2) :=
  (cStar_le (reconstruction_spec hn hm hL).1).trans (reconstruction_spec hn hm hL).2

/-- The upper half of the sandwich (3) for a single feasible cap. -/
theorem cStar_le_of_feasible {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L : Quad n →ₗ[ℝ] ℝ} {U : ℝ}
    (hL : IsFeasible m L U) :
    cStar ≤ ((n : ℝ) * U + 2 * m) / (n + m) + 1 / (6 * (m : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (cStar_le_of_cappedTable hn hm hL.toIsCappedTable).trans ?_
  refine add_le_add le_rfl ?_
  calc _ ≤ (((n : ℝ) + m) / 6) / ((n + m) * (m : ℝ) ^ 2) := by gcongr; exact hL.variance
    _ = _ := by field_simp

/-! ## Moving-window integrals -/

/-- The mass of `h` in the window `[a,b]` displaced to the left by `u`. -/
def slide (h : ℝ → ℝ) (a b u : ℝ) : ℝ := ∫ x in (a - u)..(b - u), h x

/-- Measurable functions with values in `[0,1]`. -/
structure UnitFun (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  nonneg : ∀ x, 0 ≤ h x
  le_one : ∀ x, h x ≤ 1

lemma UnitFun.intervalIntegrable {h : ℝ → ℝ} (hh : UnitFun h) (a b : ℝ) :
    IntervalIntegrable h volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hh.meas.aestronglyMeasurable
    (.of_forall fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (hh.nonneg x), norm_one]
  exact hh.le_one x

lemma UnitFun.integral_nonneg {h : ℝ → ℝ} (hh : UnitFun h) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ x in a..b, h x :=
  intervalIntegral.integral_nonneg hab fun x _ => hh.nonneg x

lemma UnitFun.integral_le {h : ℝ → ℝ} (hh : UnitFun h) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, h x ≤ b - a := by
  calc _ ≤ ∫ x in a..b, (1 : ℝ) := intervalIntegral.integral_mono_on hab
        (hh.intervalIntegrable _ _) (by simp) fun x _ => hh.le_one x
    _ = b - a := by simp

lemma UnitFun.slide_sub {h : ℝ → ℝ} (hh : UnitFun h) (a b u v : ℝ) :
    slide h a b u - slide h a b v = (∫ x in (a - u)..(a - v), h x) - ∫ x in (b - u)..(b - v), h x := by
  unfold slide
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (a - u) (a - v)) (hh.intervalIntegrable (a - v) (b - v))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (a - u) (b - u)) (hh.intervalIntegrable (b - u) (b - v))
  linarith

/-- Window masses are 1-Lipschitz in the offset. -/
lemma UnitFun.slide_lip {h : ℝ → ℝ} (hh : UnitFun h) (a b u v : ℝ) :
    |slide h a b u - slide h a b v| ≤ |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this v u (le_of_not_ge huv)
  rw [hh.slide_sub, abs_of_nonneg (sub_nonneg.2 huv), abs_le]
  have h1 := hh.integral_nonneg (a := a - u) (b := a - v) (by linarith)
  have h2 := hh.integral_le (a := a - u) (b := a - v) (by linarith)
  have h3 := hh.integral_nonneg (a := b - u) (b := b - v) (by linarith)
  have h4 := hh.integral_le (a := b - u) (b := b - v) (by linarith)
  constructor <;> linarith

lemma continuous_of_lip {X : ℝ → ℝ} {K : ℝ} (hX : ∀ u v, |X u - X v| ≤ K * |u - v|) :
    Continuous X := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun u v => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  refine (hX u v).trans ?_
  gcongr
  exact Real.le_coe_toNNReal K

lemma UnitFun.slide_continuous {h : ℝ → ℝ} (hh : UnitFun h) (a b : ℝ) :
    Continuous (slide h a b) :=
  continuous_of_lip (K := 1) fun u v => by rw [one_mul]; exact hh.slide_lip a b u v

/-- A 1-Lipschitz function of a uniform offset has variance at most `1/12`. -/
theorem variance_le_of_lip {X : ℝ → ℝ} (hX : ∀ u v, |X u - X v| ≤ |u - v|) :
    (∫ u in (0 : ℝ)..1, X u ^ 2) - (∫ u in (0 : ℝ)..1, X u) ^ 2 ≤ 1 / 12 := by
  have hc : Continuous X := continuous_of_lip (K := 1) fun u v => by rw [one_mul]; exact hX u v
  have h1 : ∫ u in (0 : ℝ)..1, (X u - X (1 / 2)) ^ 2 =
      (∫ u in (0 : ℝ)..1, X u ^ 2) - 2 * X (1 / 2) * (∫ u in (0 : ℝ)..1, X u) + X (1 / 2) ^ 2 := by
    have : ∀ u, (X u - X (1 / 2)) ^ 2 = X u ^ 2 - 2 * X (1 / 2) * X u + X (1 / 2) ^ 2 :=
      fun u => by ring
    simp only [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ∫ u in (0 : ℝ)..1, (X u - X (1 / 2)) ^ 2 ≤ ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => ?_
    exact sq_le_sq.2 (hX u (1 / 2))
  have h3 : ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 = 1 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) (1 / 2 : ℝ), integral_pow]
    norm_num
  nlinarith [sq_nonneg ((∫ u in (0 : ℝ)..1, X u) - X (1 / 2))]

/-- Summing over the unit cells of a displaced grid unfolds an integral over the line. -/
lemma sum_phase_integral {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ)
    (h0 : ∀ s, s ∉ Set.Ioc (-1 : ℝ) n → ψ s = 0) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n, ∫ u in (0 : ℝ)..1, ψ (i - u) = ∫ s, ψ s := by
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := ψ)
      (a := fun k : ℕ => (k : ℝ) - 1) (n := n + 1) (fun k _ => hψ.intervalIntegrable _ _)
  have h2 : ∫ s, ψ s = ∫ s in (-1 : ℝ)..n, ψ s := by
    rw [intervalIntegral.integral_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]),
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  rw [h2]
  have h3 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [h3] at h1
  simp only [Nat.cast_zero, zero_sub] at h1
  rw [← h1]
  refine Finset.sum_nbij' (fun i : ℤ => i.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [intervalIntegral.integral_comp_sub_left (fun x => ψ x)]
    have h4 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg ha.1
    push_cast
    rw [h4]
    congr 1; ring

/-- Correlation of two unit-window averages, by Fubini. -/
lemma integral_slide_mul {p q : ℝ → ℝ} (hp : UnitFun p) (hq : UnitFun q) (hpi : Integrable p)
    (j : ℝ) :
    ∫ s, (∫ x in s..(s + 1), p x) * (∫ x in (s + j)..(s + j + 1), q x) =
      ∫ h in (0 : ℝ)..1, ∫ k in (0 : ℝ)..1, ∫ x, p x * q (x + (j + k - h)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hμ
  have : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  let F : ℝ × (ℝ × ℝ) → ℝ := fun z => p (z.1 + z.2.1) * q (z.1 + j + z.2.2)
  have hFm : Measurable F := by
    have := hp.meas
    have := hq.meas
    fun_prop
  have hF0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (hp.nonneg _) (hq.nonneg _)
  have hFs : ∀ y : ℝ × ℝ, Integrable fun s => F (s, y) := fun y => by
    refine (hpi.comp_add_right y.1).mono' (hFm.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (hF0 _)]
    exact mul_le_of_le_one_right (hp.nonneg _) (hq.le_one _)
  have hFi : Integrable F (volume.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨.of_forall hFs, Integrable.of_bound (C := ∫ x, p x) ?_ (.of_forall fun y => ?_)⟩
    · exact (hFm.aestronglyMeasurable (μ := volume.prod (μ.prod μ))).norm.prod_swap.integral_prod_right'
    · rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _),
        ← integral_add_right_eq_self p y.1]
      refine integral_mono (hFs y).norm (hpi.comp_add_right y.1) fun s => ?_
      simp only
      rw [Real.norm_of_nonneg (hF0 _)]
      exact mul_le_of_le_one_right (hp.nonneg _) (hq.le_one _)
  have e1 : ∀ s, (∫ x in s..(s + 1), p x) * (∫ x in (s + j)..(s + j + 1), q x) =
      ∫ y, F (s, y) ∂(μ.prod μ) := fun s => by
    have a1 : ∫ x in s..(s + 1), p x = ∫ h, p (s + h) ∂μ := by
      rw [hμ, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x => p x), add_zero]
    have a2 : ∫ x in (s + j)..(s + j + 1), q x = ∫ h, q (s + j + h) ∂μ := by
      rw [hμ, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x => q x), add_zero]
    rw [a1, a2, ← integral_prod_mul]
  simp only [e1]
  rw [integral_integral_swap (f := fun s y => F (s, y)) hFi, integral_prod]
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [F]
    rw [← integral_add_right_eq_self (fun x => p x * q (x + (j + k - h))) h]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    rw [show s + h + (j + k - h) = s + j + k by ring]
  · exact hFi.integral_prod_right

/-! ## The table of a single density -/

/-- A color in units of one mesh cell. -/
def meshColor (f : ℝ → ℝ) (n : ℕ) (c : Bool) (x : ℝ) : ℝ := color f c (2 / n * x)

/-- The mass of one color in the displaced cell `[i-u, i+1-u]`, in units of one mesh cell. -/
def cellMass (f : ℝ → ℝ) (n : ℕ) (c : Bool) (i : ℤ) (u : ℝ) : ℝ :=
  slide (meshColor f n c) i (i + 1) u

lemma IsDensity.unitFun {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (c : Bool) :
    UnitFun (meshColor f n c) where
  meas := (hf.color_measurable c).comp (measurable_const_mul _)
  nonneg _ := hf.color_nonneg _ _
  le_one _ := hf.color_le_one _ _

lemma mesh_mem {n : ℕ} (hn : 0 < n) {x : ℝ} :
    2 / (n : ℝ) * x ∈ Set.Icc (0 : ℝ) 2 ↔ x ∈ Set.Icc (0 : ℝ) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.mem_Icc, Set.mem_Icc, div_mul_eq_mul_div, div_le_iff₀ hn', le_div_iff₀ hn']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma meshColor_eq_zero {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c : Bool) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) n) : meshColor f n c x = 0 :=
  color_eq_zero c fun h => hx ((mesh_mem hn).1 h)

lemma IsDensity.mesh_integrable {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (c : Bool) :
    Integrable (meshColor f n c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact (hf.color_integrable c).comp_mul_left' (by positivity)

lemma integral_meshColor (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (c : Bool) :
    ∫ x, meshColor f n c x = n / 2 * ∫ x, color f c x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [meshColor]
  rw [Measure.integral_comp_mul_left (color f c), abs_of_pos (by positivity), smul_eq_mul]
  congr 1; field_simp

lemma integral_mesh_mul (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (d : ℝ) :
    ∫ x, meshColor f n true x * meshColor f n false (x + d) = n / 2 * overlap f (2 / n * d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [meshColor, mul_add]
  rw [Measure.integral_comp_mul_left
    (fun x => color f true x * color f false (x + 2 / n * d)), abs_of_pos (by positivity),
    smul_eq_mul, overlap]
  congr 1; field_simp

lemma IsBalancedDensity.color_mass {f : ℝ → ℝ} (hf : IsBalancedDensity f) (c : Bool) :
    ∫ x, color f c x = 1 := by
  have ht : ∫ x, color f true x = 1 := by
    simp only [color]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), hf.mass]
  cases c
  · have h := integral_add (hf.toIsDensity.color_integrable true)
      (hf.toIsDensity.color_integrable false)
    simp only [color_add] at h
    rw [integral_indicator measurableSet_Icc, ht] at h
    simp at h
    linarith
  · exact ht

lemma cellMass_eq (f : ℝ → ℝ) (n : ℕ) (c : Bool) (i : ℤ) (u : ℝ) :
    cellMass f n c i u = ∫ x in (i - u : ℝ)..(i - u + 1), meshColor f n c x := by
  unfold cellMass slide
  congr 1; ring

lemma window_int_zero {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c : Bool) {s : ℝ}
    (hs : s ∉ Set.Ioo (-1 : ℝ) n) : ∫ x in s..(s + 1), meshColor f n c x = 0 := by
  have : ∫ x in s..(s + 1), meshColor f n c x = ∫ x in s..(s + 1), (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
    refine meshColor_eq_zero hn c fun h => hs ⟨?_, ?_⟩
    · linarith [h.1, hx.2]
    · linarith [h.2, hx.1]
  rw [this]; simp

lemma cellMass_eq_zero {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c : Bool) {i : ℤ}
    (hi : ¬ (0 ≤ i ∧ i ≤ n)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : cellMass f n c i u = 0 := by
  rw [cellMass_eq]
  refine window_int_zero hn c fun h => hi ?_
  have h1 : (-1 : ℝ) < i := by linarith [h.1, hu.1]
  have h2 : (i : ℝ) < n + 1 := by linarith [h.2, hu.2]
  have h1' : (-1 : ℤ) < i := by exact_mod_cast h1
  have h2' : i < n + 1 := by exact_mod_cast h2
  exact ⟨by omega, by omega⟩

lemma cellMass_continuous {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (c : Bool) (i : ℤ) :
    Continuous (cellMass f n c i) := (hf.unitFun n c).slide_continuous _ _

/-- The displaced cell masses at offset `u`, as a point at which table polynomials are evaluated. -/
def phasePoint (f : ℝ → ℝ) (n : ℕ) (u : ℝ) : Cell n → ℝ := fun v => cellMass f n v.1 (v.2 : ℕ) u

lemma eval_phase_continuous {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ)
    (p : MvPolynomial (Cell n) ℝ) :
    Continuous fun u => MvPolynomial.eval (phasePoint f n u) p :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun v => cellMass_continuous hf n v.1 _)

/-- The moment table of a density: average the polynomial over a uniform grid offset. -/
def physTable {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) : Quad n →ₗ[ℝ] ℝ where
  toFun p := ∫ u in (0 : ℝ)..1, MvPolynomial.eval (phasePoint f n u) p.1
  map_add' p q := by
    simp only [Submodule.coe_add, map_add]
    exact intervalIntegral.integral_add ((eval_phase_continuous hf n _).intervalIntegrable _ _)
      ((eval_phase_continuous hf n _).intervalIntegrable _ _)
  map_smul' r p := by
    simp only [Submodule.coe_smul, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _

lemma eval_cell {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c : Bool) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    MvPolynomial.eval (phasePoint f n u) (cell n c i).1 = cellMass f n c i u := by
  unfold cell
  split_ifs with h
  · simp only [MvPolynomial.eval_X, phasePoint]
    rw [Int.toNat_of_nonneg h.1]
  · rw [cellMass_eq_zero hn c h hu]; simp

lemma eval_window {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (m : ℕ) (c : Bool) (i : ℤ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    MvPolynomial.eval (phasePoint f n u) (window n m c i).1 =
      slide (meshColor f n c) i (i + m) u := by
  have h1 : MvPolynomial.eval (phasePoint f n u) (window n m c i).1 =
      ∑ h ∈ Finset.range m, cellMass f n c (i + h) u := by
    rw [window, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun h _ => eval_cell hn c _ hu
  rw [h1]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := meshColor f n c) (a := fun k : ℕ => (i : ℝ) - u + k) (n := m)
    (fun k _ => (hf.unitFun n c).intervalIntegrable _ _)
  unfold slide
  rw [show ((i : ℝ) + m - u) = (i : ℝ) - u + m by ring]
  simp only [Nat.cast_zero, add_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cellMass_eq]
  push_cast
  congr 1 <;> ring

lemma phys_quad {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} {W : Aff n} {X : ℝ → ℝ}
    (hW : ∀ u ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (phasePoint f n u) W.1 = X u) :
    physTable hf n (affQuad W) = ∫ u in (0 : ℝ)..1, X u :=
  intervalIntegral.integral_congr fun u hu => hW u (by rwa [Set.uIcc_of_le zero_le_one] at hu)

lemma phys_mul {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} {W V : Aff n} {X Y : ℝ → ℝ}
    (hW : ∀ u ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (phasePoint f n u) W.1 = X u)
    (hV : ∀ u ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (phasePoint f n u) V.1 = Y u) :
    physTable hf n (affMul W V) = ∫ u in (0 : ℝ)..1, X u * Y u :=
  intervalIntegral.integral_congr fun u hu => by
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [affMul, map_mul, hW u hu, hV u hu]

lemma phys_isMomentTable {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) :
    IsMomentTable (physTable hf n) where
  one := by simp [physTable, quadOne]
  sq_nonneg q := by
    rw [phys_mul hf (fun _ _ => rfl) (fun _ _ => rfl)]
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ => mul_self_nonneg _

/-- Length of the part of a unit window that meets the board. -/
lemma meshColor_add (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    meshColor f n true x + meshColor f n false x =
      (Set.Icc (0 : ℝ) n).indicator (fun _ => 1) x := by
  unfold meshColor
  rw [color_add]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((mesh_mem hn).2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((mesh_mem hn).1 h)]

/-- Capacity of the displaced cell `i` at offset `u`. -/
def phaseCapacity (n : ℕ) (i : ℤ) (u : ℝ) : ℝ := if i = 0 then 1 - u else if i = n then u else 1

lemma board_length {n : ℕ} {a b a' b' : ℝ} (hab : a ≤ b) (ha : a' = max a 0) (hb : b' = min b n)
    (h : a' ≤ b') :
    ∫ x in a..b, (Set.Icc (0 : ℝ) n).indicator (fun _ => (1 : ℝ)) x = b' - a' := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc]
  change ∫ _ in Set.Icc (max a 0) (min b n), (1 : ℝ) = _
  rw [← ha, ← hb]
  simp [h]

lemma cellMass_add {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) {i : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cellMass f n true i u + cellMass f n false i u = phaseCapacity n i u := by
  rw [Finset.mem_Icc] at hi
  obtain ⟨hu0, hu1⟩ := hu
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cellMass_eq, cellMass_eq, ← intervalIntegral.integral_add
    ((hf.unitFun n _).intervalIntegrable _ _) ((hf.unitFun n _).intervalIntegrable _ _)]
  simp only [meshColor_add f hn]
  unfold phaseCapacity
  split_ifs with h1 h2
  · subst h1
    rw [board_length (a' := 0) (b' := 1 - u) (by linarith)
      (by rw [max_eq_right]; push_cast; linarith)
      (by rw [min_eq_left] <;> push_cast <;> linarith) (by linarith)]
    ring
  · subst h2
    push_cast
    rw [board_length (a' := n - u) (b' := n) (by linarith) (by rw [max_eq_left]; linarith)
      (by rw [min_eq_right]; linarith) (by linarith)]
    ring
  · have h3 : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
    have h4 : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ (n : ℤ) by omega)
    rw [board_length (a' := i - u) (b' := i - u + 1) (by linarith) (by rw [max_eq_left]; linarith)
      (by rw [min_eq_left]; linarith) (by linarith)]
    ring

lemma integral_phaseCapacity (n : ℕ) (i : ℤ) :
    ∫ u in (0 : ℝ)..1, phaseCapacity n i u = capacity n i := by
  have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by rw [integral_id]; norm_num
  unfold phaseCapacity capacity
  by_cases h1 : i = 0
  · simp only [h1, ite_true, true_or]
    rw [intervalIntegral.integral_sub (by simp) (by simp), hid]; norm_num
  · by_cases h2 : i = n
    · simp only [h2, ite_true, or_true]
      split_ifs with h3
      · omega
      · exact hid
    · simp [h1, h2]

/-- Total cross-product of the two colors at lag `j`. -/
lemma sum_lag_eq {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n,
        ∫ u in (0 : ℝ)..1, cellMass f n true i u * cellMass f n false (i + j) u =
      n / 2 * ∫ h in (0 : ℝ)..1, ∫ k in (0 : ℝ)..1, overlap f (2 / n * (j + k - h)) := by
  have hw : ∀ c, Continuous fun s : ℝ => ∫ x in s..(s + 1), meshColor f n c x := fun c => by
    have h := ((hf.unitFun n c).slide_continuous 0 1).comp continuous_neg
    refine h.congr fun s => ?_
    simp only [Function.comp, slide]
    congr 1 <;> ring
  have h1 := sum_phase_integral (n := n)
    (ψ := fun s => (∫ x in s..(s + 1), meshColor f n true x) *
      ∫ x in (s + j)..(s + j + 1), meshColor f n false x)
    ((hw true).mul ((hw false).comp (continuous_add_const (j : ℝ))))
    (fun s hs => by
      rw [window_int_zero hn true fun h => hs ⟨h.1, h.2.le⟩, zero_mul])
  rw [integral_slide_mul (hf.unitFun n true) (hf.unitFun n false) (hf.mesh_integrable hn true)]
    at h1
  simp only [integral_mesh_mul f hn, intervalIntegral.integral_const_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [cellMass_eq]
  push_cast
  rw [show (i : ℝ) + j - u = i - u + j by ring]

lemma phys_isCappedTable {f : ℝ → ℝ} (hf : IsBalancedDensity f) {n : ℕ} (hn : 0 < n) :
    IsCappedTable (physTable hf.toIsDensity n) (peak f) where
  toIsMomentTable := phys_isMomentTable _ n
  mean_nonneg c i _ := by
    rw [phys_quad _ fun u hu => eval_cell hn c i hu]
    refine intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_
    rw [cellMass_eq]
    exact (hf.unitFun n c).integral_nonneg (by linarith)
  mean_add i hi := by
    rw [phys_quad _ fun u hu => eval_cell hn true i hu,
      phys_quad _ fun u hu => eval_cell hn false i hu,
      ← intervalIntegral.integral_add
        ((cellMass_continuous hf.toIsDensity n _ _).intervalIntegrable _ _)
        ((cellMass_continuous hf.toIsDensity n _ _).intervalIntegrable _ _),
      ← integral_phaseCapacity]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact cellMass_add hf.toIsDensity hn hi hu
  mean_total c := by
    rw [Finset.sum_congr rfl fun i _ => phys_quad _ fun u hu => eval_cell hn c i hu,
      ← intervalIntegral.integral_finsetSum fun i _ =>
        (cellMass_continuous hf.toIsDensity n _ _).intervalIntegrable _ _]
    have hs : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        ∑ i ∈ Finset.Icc (0 : ℤ) n, cellMass f n c i u = n / 2 := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := meshColor f n c) (a := fun k : ℕ => (k : ℝ) - u) (n := n + 1)
        (fun k _ => (hf.unitFun n c).intervalIntegrable _ _)
      have h2 : ∑ i ∈ Finset.Icc (0 : ℤ) n, cellMass f n c i u =
          ∑ k ∈ Finset.range (n + 1), ∫ x in ((k : ℝ) - u)..(((k + 1 : ℕ) : ℝ) - u),
            meshColor f n c x := by
        refine Finset.sum_nbij' (fun i : ℤ => i.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
        all_goals intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
        · omega
        · omega
        · omega
        · omega
        · rw [cellMass_eq]
          have h4 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg ha.1
          push_cast
          rw [h4]
          congr 1; ring
      have h3 : ∫ x, meshColor f n c x = n / 2 := by
        rw [integral_meshColor f hn, hf.color_mass, mul_one]
      rw [h2, h1, ← h3]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      refine meshColor_eq_zero hn c fun h => hx ⟨?_, ?_⟩
      · linarith [h.1, hu.1]
      · linarith [h.2, hu.2]
    rw [intervalIntegral.integral_congr hs]; simp
  cap_nonneg := hf.peak_nonneg
  lag j := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_congr rfl fun i _ => phys_mul _ (fun u hu => eval_cell hn true i hu)
      (fun u hu => eval_cell hn false (i + j) hu), sum_lag_eq hf.toIsDensity hn, ← mul_assoc,
      show 2 / (n : ℝ) * (n / 2) = 1 by field_simp, one_mul]
    have step : ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ peak f) →
        ∫ x in (0 : ℝ)..1, g x ≤ peak f := fun g h0 h1 => by
      rw [intervalIntegral.integral_of_le zero_le_one]
      calc _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, peak f :=
            integral_mono_of_nonneg (.of_forall h0) (by simp) (.of_forall h1)
        _ = peak f := by simp
    exact step _ (fun h => intervalIntegral.integral_nonneg zero_le_one fun k _ =>
      hf.overlap_nonneg _) fun h => step _ (fun k => hf.overlap_nonneg _)
        fun k => hf.overlap_le_peak _

lemma phys_window_var {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (m : ℕ) (c : Bool)
    (i : ℤ) : tableVar (physTable hf n) (window n m c i) ≤ 1 / 12 := by
  unfold tableVar
  rw [phys_quad hf fun u hu => eval_window hf hn m c i hu,
    phys_mul hf (fun u hu => eval_window hf hn m c i hu) fun u hu => eval_window hf hn m c i hu]
  simp only [← pow_two]
  exact variance_le_of_lip ((hf.unitFun n c).slide_lip _ _)

/-- Every balanced density gives a feasible table whose cap is its peak overlap. -/
theorem phys_isFeasible {f : ℝ → ℝ} (hf : IsBalancedDensity f) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsFeasible m (physTable hf.toIsDensity n) (peak f) where
  toIsCappedTable := phys_isCappedTable hf hn
  variance := by
    unfold aggregateVar
    calc _ ≤ ∑ i ∈ Finset.Icc (1 - m : ℤ) n, (1 / 6 : ℝ) := Finset.sum_le_sum fun i _ => by
          linarith [phys_window_var hf.toIsDensity hn m true i,
            phys_window_var hf.toIsDensity hn m false i]
      _ = _ := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have : ((n : ℤ) + 1 - (1 - m)).toNat = n + m := by omega
          rw [this]; push_cast; ring

/-! ## The sandwich -/

lemma caps_bddBelow (n m : ℕ) :
    BddBelow {U | ∃ L : Quad n →ₗ[ℝ] ℝ, IsFeasible m L U} :=
  ⟨0, by rintro U ⟨L, hL⟩; exact hL.cap_nonneg⟩

lemma caps_nonempty {n : ℕ} (hn : 0 < n) (m : ℕ) :
    {U | ∃ L : Quad n →ₗ[ℝ] ℝ, IsFeasible m L U}.Nonempty :=
  ⟨_, _, phys_isFeasible isBalancedDensity_half hn m⟩

/-- Lower half of (3): the moment relaxation bounds the constant from below. -/
theorem momentBound_le_cStar {n : ℕ} (hn : 0 < n) (m : ℕ) : momentBound n m ≤ cStar := by
  refine le_csInf ⟨_, _, isBalancedDensity_half, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact csInf_le (caps_bddBelow n m) ⟨_, phys_isFeasible hf hn m⟩

lemma momentBound_nonneg {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 ≤ momentBound n m :=
  le_csInf (caps_nonempty hn m) (by rintro U ⟨L, hL⟩; exact hL.cap_nonneg)

/-- Upper half of (3). -/
theorem cStar_le_momentBound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    cStar ≤ ((n : ℝ) * momentBound n m + 2 * m) / (n + m) + 1 / (6 * (m : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ((cStar - 1 / (6 * (m : ℝ) ^ 2)) * (n + m) - 2 * m) / n ≤ momentBound n m := by
    refine le_csInf (caps_nonempty hn m) ?_
    rintro U ⟨L, hL⟩
    have h1 := cStar_le_of_feasible hn hm hL
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hn']
    linarith
  rw [div_le_iff₀ hn'] at h
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith

/-- **The two-sided sandwich (3).** For `n ≥ 2` and `1 ≤ m ≤ n`,
`L_{n,m} ≤ c_* ≤ (n L_{n,m} + 2m)/(n+m) + 1/(6m²)`. -/
theorem moment_sandwich {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (_hmn : m ≤ n) :
    momentBound n m ≤ cStar ∧
      cStar ≤ ((n : ℝ) * momentBound n m + 2 * m) / (n + m) + 1 / (6 * (m : ℝ) ^ 2) :=
  ⟨momentBound_le_cStar (by omega) m, cStar_le_momentBound (by omega) hm⟩

/-- Explicit form of the convergence rate at `m = ⌈n^{1/3}⌉`. -/
theorem moment_rate_explicit {n : ℕ} (hn : 0 < n) :
    0 ≤ cStar - momentBound n ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧
      cStar - momentBound n ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤ 5 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by norm_num)
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hr2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = 1 / r ^ 2 := by
    rw [Real.rpow_neg hn'.le, hr, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div]
    norm_num
  set m := ⌈r⌉₊ with hmdef
  have hm : 0 < m := Nat.ceil_pos.2 (by linarith)
  have hm1 : r ≤ m := Nat.le_ceil r
  have hm2 : (m : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨sub_nonneg.2 (momentBound_le_cStar hn m), ?_⟩
  have h1 := cStar_le_momentBound hn hm
  have h0 := momentBound_nonneg hn m
  have h2 : ((n : ℝ) * momentBound n m + 2 * m) / (n + m) ≤ momentBound n m + 4 / r ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (4 : ℝ) / r ^ 2 * n = 4 * r := by rw [← hr3]; field_simp
    have h5 : 0 ≤ 4 / r ^ 2 * (m : ℝ) := by positivity
    nlinarith [mul_nonneg h0 hm'.le]
  have h3 : 1 / (6 * (m : ℝ) ^ 2) ≤ 1 / r ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [hr2]
  have h4 : 5 * (1 / r ^ 2) = 4 / r ^ 2 + 1 / r ^ 2 := by ring
  linarith

/-- `c_* - L_{n,⌈n^{1/3}⌉} = O(n^{-2/3})`. -/
theorem moment_rate :
    (fun n : ℕ => cStar - momentBound n ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (-(2 / 3) : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  obtain ⟨h1, h2⟩ := moment_rate_explicit hn
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (by positivity)]
  exact h2

/-! ## The sharp variance inequality for 2-Lipschitz functions -/

/-- Crossing between two levels costs time: a cubic antiderivative along a 2-Lipschitz path. -/
lemma crossing_bound {X : ℝ → ℝ} (hX : ∀ u v, |X u - X v| ≤ 2 * |u - v|) (a b c : ℝ)
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a + 2 * b * X u + 3 * c * X u ^ 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (a * X t + b * X t ^ 2 + c * X t ^ 3) - (a * X s + b * X s ^ 2 + c * X s ^ 3) ≤
      2 * ∫ u in (0 : ℝ)..1, (a + 2 * b * X u + 3 * c * X u ^ 2) := by
  have hc : Continuous X := continuous_of_lip hX
  have hL : LipschitzWith 2 X := LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, Real.dist_eq]; exact hX u v
  have hAC : AbsolutelyContinuousOnInterval X s t :=
    (hL.lipschitzOnWith (s := Set.uIcc s t)).absolutelyContinuousOnInterval
  let Y : ℝ → ℝ := fun u => a * X u + b * (X u * X u) + c * (X u * (X u * X u))
  have hY : AbsolutelyContinuousOnInterval Y s t :=
    ((hAC.const_mul a).add ((hAC.mul hAC).const_mul b)).add ((hAC.mul (hAC.mul hAC)).const_mul c)
  have hFTC := hY.integral_deriv_eq_sub
  have hsub : Set.uIoc s t ⊆ Set.Ioc 0 1 := by
    intro x hx
    rw [Set.uIoc, Set.mem_Ioc] at hx
    exact ⟨(le_min hs.1 ht.1).trans_lt hx.1, hx.2.trans (max_le hs.2 ht.2)⟩
  let φ : ℝ → ℝ := fun u => a + 2 * b * X u + 3 * c * X u ^ 2
  have hφc : Continuous φ := by fun_prop
  have hbd : ∀ᵐ u, u ∈ Set.uIoc s t → ‖deriv Y u‖ ≤ 2 * φ u := by
    filter_upwards [hAC.ae_differentiableAt] with u hu hmem
    have hd := hu (Set.uIoc_subset_uIcc hmem)
    have h1 := hd.hasDerivAt
    have h2 : HasDerivAt Y (φ u * deriv X u) u := by
      have := ((h1.const_mul a).add ((h1.mul h1).const_mul b)).add
        ((h1.mul (h1.mul h1)).const_mul c)
      convert this using 1
      simp only [φ, Pi.mul_apply]; ring
    have hu' := hsub hmem
    have h3 : 0 ≤ φ u := h0 u ⟨hu'.1.le, hu'.2⟩
    have h4 : ‖deriv X u‖ ≤ 2 := by simpa using norm_deriv_le_of_lipschitz hL (x₀ := u)
    rw [h2.deriv, norm_mul, Real.norm_of_nonneg h3]
    nlinarith
  have hint : ‖∫ u in s..t, deriv Y u‖ ≤ ∫ u in Set.uIoc s t, 2 * φ u := by
    rw [intervalIntegral.norm_intervalIntegral_eq]
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact ((continuous_const.mul hφc).integrableOn_uIoc)
    · rw [ae_restrict_iff' measurableSet_uIoc]; exact hbd
  have hmono : ∫ u in Set.uIoc s t, 2 * φ u ≤ ∫ u in Set.Ioc (0 : ℝ) 1, 2 * φ u := by
    refine setIntegral_mono_set ?_ ?_ hsub.eventuallyLE
    · exact (continuous_const.mul hφc).integrableOn_Ioc
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact .of_forall fun u hu => mul_nonneg zero_le_two (h0 u ⟨hu.1.le, hu.2⟩)
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul] at hmono
  have hfin := (le_abs_self _).trans (hint.trans hmono)
  rw [hFTC] at hfin
  refine le_trans (le_of_eq ?_) hfin
  simp only [Y]; ring

lemma quantile_poly {c e v : ℝ} (hc : |c| ≤ 1 - e) (hv : |v| ≤ e - e ^ 2) :
    c ^ 2 + 2 * c * v - 2 * v ^ 2 + 3 * e ^ 2 - 2 * e ^ 3 ≤ 1 := by
  have h1 : c * v ≤ (1 - e) * (e - e ^ 2) := by
    calc c * v ≤ |c * v| := le_abs_self _
      _ = |c| * |v| := abs_mul _ _
      _ ≤ _ := mul_le_mul hc hv (abs_nonneg _) ((abs_nonneg _).trans hc)
  have h2 : c ^ 2 ≤ (1 - e) ^ 2 := by rw [← sq_abs]; gcongr
  nlinarith [sq_nonneg v]

/-- The variance inequality used in (1): a 2-Lipschitz function with values in `[-1,1]` has
variance at most half its mean square deficit. -/
theorem variance_le_half_deficit {X : ℝ → ℝ} (hX : ∀ u v, |X u - X v| ≤ 2 * |u - v|)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, |X u| ≤ 1) :
    (∫ u in (0 : ℝ)..1, X u ^ 2) - (∫ u in (0 : ℝ)..1, X u) ^ 2 ≤
      (1 - ∫ u in (0 : ℝ)..1, X u ^ 2) / 2 := by
  have hc : Continuous X := continuous_of_lip hX
  obtain ⟨s, hs, hsm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
    (hc.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨t, ht, htm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    (hc.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hmin : ∀ u ∈ Set.Icc (0 : ℝ) 1, X s ≤ X u := fun u hu => hsm hu
  have hmax : ∀ u ∈ Set.Icc (0 : ℝ) 1, X u ≤ X t := fun u hu => htm hu
  have hI : ∀ a b c : ℝ, ∫ u in (0 : ℝ)..1, (a + 2 * b * X u + 3 * c * X u ^ 2) =
      a + 2 * b * (∫ u in (0 : ℝ)..1, X u) + 3 * c * ∫ u in (0 : ℝ)..1, X u ^ 2 := by
    intro a b c
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · simp
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have b1 := crossing_bound hX (X t) (-1 / 2) 0
    (fun u hu => by linarith [hmax u hu]) hs ht
  have b2 := crossing_bound hX (-X s) (1 / 2) 0
    (fun u hu => by linarith [hmin u hu]) hs ht
  have b3 := crossing_bound hX (-(X s * X t)) ((X s + X t) / 2) (-1 / 3)
    (fun u hu => by nlinarith [mul_nonneg (sub_nonneg.2 (hmin u hu)) (sub_nonneg.2 (hmax u hu))])
    hs ht
  rw [hI] at b1 b2 b3
  have hst := hmin t ht
  have hs1 := abs_le.1 (h1 s hs)
  have ht1 := abs_le.1 (h1 t ht)
  generalize (∫ u in (0 : ℝ)..1, X u) = μ at *
  generalize (∫ u in (0 : ℝ)..1, X u ^ 2) = M at *
  generalize X s = α at *
  generalize X t = β at *
  have key := quantile_poly (c := (α + β) / 2) (e := (β - α) / 2) (v := μ - (α + β) / 2)
    (abs_le.2 ⟨by linarith [hs1.1], by linarith [ht1.2]⟩)
    (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  nlinarith

/-! ## The central overlap and the fixed means -/

/-- The area-one tent `T_Δ(t) = (1 - |t|/Δ)_+ / Δ`. -/
def tent (Δ t : ℝ) : ℝ := max 0 (1 - |t| / Δ) / Δ

/-- The averaged knot overlap `(T_Δ * C)(jΔ)` with `Δ = 2/n`. -/
def tentOverlap (f : ℝ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∫ t, tent (2 / n) t * overlap f (2 / n * j - t)

/-- The averaged central overlap `s = (T_Δ * C)(0)`. -/
def centralOverlap (f : ℝ → ℝ) (n : ℕ) : ℝ := tentOverlap f n 0

/-- `Z_i(u) = ∫_{I_i} a`, with `I_i = [i-u, i+1-u] ∩ [0,n]` and `a(x) = 2 f(Δx) - 1`. -/
def signedCell (f : ℝ → ℝ) (n : ℕ) (i : ℤ) (u : ℝ) : ℝ :=
  ∫ x in Set.Icc (i - u) (i + 1 - u) ∩ Set.Icc 0 (n : ℝ), (2 * f (2 / n * x) - 1)

/-- The fixed mean `x_i = 𝔼 Z_i`. -/
def fixedMean (f : ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ := ∫ u in (0 : ℝ)..1, signedCell f n i u

/-- The signed density `a`, extended by zero, in mesh units. -/
def meshSign (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := meshColor f n true x - meshColor f n false x

lemma meshSign_eq (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) :
    meshSign f n = (Set.Icc 0 (n : ℝ)).indicator fun x => 2 * f (2 / n * x) - 1 := by
  funext x
  unfold meshSign meshColor
  by_cases hx : x ∈ Set.Icc (0 : ℝ) n
  · have h := (mesh_mem hn).2 hx
    simp only [color, Set.indicator_of_mem h, Set.indicator_of_mem hx]; ring
  · have h : 2 / (n : ℝ) * x ∉ Set.Icc (0 : ℝ) 2 := fun h => hx ((mesh_mem hn).1 h)
    simp only [color, Set.indicator_of_notMem h, Set.indicator_of_notMem hx]; ring

lemma meshSign_eq_zero {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) n) :
    meshSign f n x = 0 := by rw [meshSign_eq f hn, Set.indicator_of_notMem hx]

lemma IsDensity.meshSign_abs {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (x : ℝ) :
    |meshSign f n x| ≤ 1 := by
  have h1 := (hf.unitFun n true).nonneg x
  have h2 := (hf.unitFun n true).le_one x
  have h3 := (hf.unitFun n false).nonneg x
  have h4 := (hf.unitFun n false).le_one x
  unfold meshSign
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma IsDensity.meshSign_int {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (meshSign f n) volume a b :=
  ((hf.unitFun n true).intervalIntegrable a b).sub ((hf.unitFun n false).intervalIntegrable a b)

lemma IsDensity.abs_integral_meshSign {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (a b : ℝ) :
    |∫ x in a..b, meshSign f n x| ≤ |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := meshSign f n) fun x _ => hf.meshSign_abs n x
  simpa using this

lemma IsDensity.slide_sign_sub {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (a b u v : ℝ) :
    slide (meshSign f n) a b u - slide (meshSign f n) a b v =
      (∫ x in (a - u)..(a - v), meshSign f n x) - ∫ x in (b - u)..(b - v), meshSign f n x := by
  unfold slide
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.meshSign_int n (a - u) (a - v)) (hf.meshSign_int n (a - v) (b - v))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.meshSign_int n (a - u) (b - u)) (hf.meshSign_int n (b - u) (b - v))
  linarith

lemma IsDensity.slide_sign_lip {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (a b u v : ℝ) :
    |slide (meshSign f n) a b u - slide (meshSign f n) a b v| ≤ 2 * |u - v| := by
  rw [hf.slide_sign_sub]
  have h1 := hf.abs_integral_meshSign n (a - u) (a - v)
  have h2 := hf.abs_integral_meshSign n (b - u) (b - v)
  rw [show a - v - (a - u) = u - v by ring] at h1
  rw [show b - v - (b - u) = u - v by ring] at h2
  exact (abs_sub _ _).trans (by linarith)

lemma integral_meshSign_left {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : a ≤ 0)
    (hb : b ≤ 0) : ∫ x in a..b, meshSign f n x = 0 := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hb ha (le_of_not_ge hab), neg_zero]
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0 : ℝ)) hab fun x hx =>
    meshSign_eq_zero hn fun h => by linarith [h.1, hx.2]]
  simp

lemma integral_meshSign_right {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : (n : ℝ) ≤ a)
    (hb : (n : ℝ) ≤ b) : ∫ x in a..b, meshSign f n x = 0 := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hb ha (le_of_not_ge hab), neg_zero]
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0 : ℝ)) hab fun x hx =>
    meshSign_eq_zero hn fun h => by linarith [h.2, hx.1]]
  simp

lemma signedCell_eq (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (i : ℤ) (u : ℝ) :
    signedCell f n i u = slide (meshSign f n) i (i + 1) u := by
  unfold signedCell slide
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    meshSign_eq f hn, setIntegral_indicator measurableSet_Icc]

lemma signedCell_continuous {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (i : ℤ) :
    Continuous (signedCell f n i) := by
  have : signedCell f n i = slide (meshSign f n) i (i + 1) := funext (signedCell_eq f hn i)
  rw [this]
  exact continuous_of_lip fun u v => hf.slide_sign_lip n _ _ u v

lemma signedCell_eq_sub {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (i : ℤ) (u : ℝ) :
    signedCell f n i u = cellMass f n true i u - cellMass f n false i u := by
  rw [signedCell_eq f hn]
  exact intervalIntegral.integral_sub ((hf.unitFun n _).intervalIntegrable _ _)
    ((hf.unitFun n _).intervalIntegrable _ _)

lemma IsDensity.measurable_overlap {f : ℝ → ℝ} (hf : IsDensity f) : Measurable (overlap f) := by
  have h : Measurable fun p : ℝ × ℝ => color f true p.2 * color f false (p.2 + p.1) := by
    have := hf.color_measurable true
    have := hf.color_measurable false
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The difference of two independent uniform offsets has the tent density. -/
lemma integral_difference {ψ : ℝ → ℝ} (hψ : Measurable ψ) {K : ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (hK : ∀ x, ψ x ≤ K) :
    ∫ h in (0 : ℝ)..1, ∫ k in (0 : ℝ)..1, ψ (k - h) = ∫ t, max 0 (1 - |t|) * ψ t := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hμ
  have : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  let S : Set (ℝ × ℝ) := {p | -p.1 < p.2 ∧ p.2 ≤ 1 - p.1}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | -p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 1 - p.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  let F : ℝ × ℝ → ℝ := S.indicator fun p => ψ p.2
  have hFm : Measurable F := (hψ.comp measurable_snd).indicator hS
  have hF1 : ∀ h t, F (h, t) = (Set.Ioc (-h) (1 - h)).indicator ψ t := fun h t => by
    by_cases ht : t ∈ Set.Ioc (-h) (1 - h)
    · rw [Set.indicator_of_mem ht]; exact Set.indicator_of_mem (s := S) ht _
    · rw [Set.indicator_of_notMem ht]; exact Set.indicator_of_notMem (s := S) ht _
  have hψi : ∀ a b, IntegrableOn ψ (Set.Ioc a b) := fun a b => by
    refine Integrable.mono' (g := fun _ => K) (by simp) hψ.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]; exact hK x
  have hin : ∀ h, ∫ t, F (h, t) = ∫ k in (0 : ℝ)..1, ψ (k - h) := fun h => by
    simp only [hF1]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun x => ψ x), zero_sub]
  have hF0 : ∀ p, 0 ≤ F p := fun p => Set.indicator_nonneg (fun _ _ => h0 _) _
  have hK0 : 0 ≤ K := (h0 0).trans (hK 0)
  have hFi : Integrable F (μ.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨.of_forall fun h => ?_, Integrable.of_bound (C := K) ?_ (.of_forall fun h => ?_)⟩
    · simp only [hF1]; exact (hψi _ _).integrable_indicator measurableSet_Ioc
    · exact (hFm.aestronglyMeasurable (μ := μ.prod volume)).norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      simp only [Real.norm_of_nonneg (hF0 _)]
      rw [hin h]
      calc _ ≤ ∫ k in (0 : ℝ)..1, K := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun k _ => hK _
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
            refine Integrable.mono' (g := fun _ => K) (by simp)
              (hψ.comp (measurable_id.sub_const h)).aestronglyMeasurable (.of_forall fun x => ?_)
            rw [Real.norm_of_nonneg (h0 _)]; exact hK _
        _ = K := by simp
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [← hin]
  rw [integral_integral_swap (f := fun h t => F (h, t)) hFi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hF2 : ∀ h, F (h, t) = (Set.Ioc (-t) (1 - t)).indicator (fun _ => ψ t) h := fun h => by
    by_cases ht : -h < t ∧ t ≤ 1 - h
    · rw [Set.indicator_of_mem (show h ∈ Set.Ioc (-t) (1 - t) from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      exact Set.indicator_of_mem (s := S) ht _
    · rw [Set.indicator_of_notMem (show h ∉ Set.Ioc (-t) (1 - t) from fun hh =>
        ht ⟨by linarith [hh.1], by linarith [hh.2]⟩)]
      exact Set.indicator_of_notMem (s := S) ht _
  simp only [hF2]
  rw [hμ, setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc]
  change ∫ _ in Set.Ioc (max 0 (-t)) (min 1 (1 - t)), ψ t = _
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal', max_comm]
  congr 2
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg ht]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos ht]

/-- The averaged knot overlap as an average over two independent offsets. -/
lemma tentOverlap_eq {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    tentOverlap f n j =
      ∫ h in (0 : ℝ)..1, ∫ k in (0 : ℝ)..1, overlap f (2 / n * (j + k - h)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_difference (ψ := fun x => overlap f (2 / n * (j + x)))
    (hf.measurable_overlap.comp ((measurable_const_add _).const_mul _)) (K := peak f)
    (fun _ => hf.overlap_nonneg _) (fun _ => hf.overlap_le_peak _)
  have e1 : ∀ h k : ℝ, (j : ℝ) + k - h = j + (k - h) := fun h k => by ring
  simp only [e1]
  rw [h]
  unfold tentOverlap
  have h2 := Measure.integral_comp_mul_left
    (fun t => tent (2 / n) t * overlap f (2 / n * j - t)) (-(2 / n) : ℝ)
  rw [inv_neg, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 / (n : ℝ))⁻¹),
    smul_eq_mul] at h2
  have h3 : ∀ x : ℝ, tent (2 / n) (-(2 / n) * x) * overlap f (2 / n * j - -(2 / n) * x) =
      (n / 2) * (max 0 (1 - |x|) * overlap f (2 / n * (j + x))) := fun x => by
    have : |(-(2 / (n : ℝ)) * x)| / (2 / n) = |x| := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (n : ℝ))]
      field_simp
    rw [tent, this, show 2 / (n : ℝ) * j - -(2 / (n : ℝ)) * x = 2 / n * (j + x) by ring]
    field_simp
  simp only [h3] at h2
  rw [integral_const_mul, inv_div] at h2
  exact (mul_left_cancel₀ (by positivity : (n / 2 : ℝ) ≠ 0) h2).symm

/-- The displaced cells sample the overlap through the tent:
`Δ ∑_i 𝔼 A_i B_{i+j} = (T_Δ * C)(jΔ)`. -/
theorem lag_eq_tentOverlap {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    2 / (n : ℝ) * ∑ i ∈ Finset.Icc (0 : ℤ) n,
        ∫ u in (0 : ℝ)..1, cellMass f n true i u * cellMass f n false (i + j) u =
      tentOverlap f n j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_lag_eq hf hn, tentOverlap_eq hf hn, ← mul_assoc,
    show 2 / (n : ℝ) * (n / 2) = 1 by field_simp, one_mul]

/-- Mean square deficit `D_i = 𝔼(c_i² - Z_i²) = 4 𝔼 A_i B_i`. -/
def deficit (f : ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  4 * ∫ u in (0 : ℝ)..1, cellMass f n true i u * cellMass f n false i u

lemma deficit_nonneg {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) (i : ℤ) : 0 ≤ deficit f n i := by
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_)
  rw [cellMass_eq, cellMass_eq]
  exact mul_nonneg ((hf.unitFun n _).integral_nonneg (by linarith))
    ((hf.unitFun n _).integral_nonneg (by linarith))

/-- Counting pairs in the same displaced cell: `∑ D_i = 2ns`. -/
lemma sum_deficit {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n, deficit f n i = 2 * n * centralOverlap f n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := lag_eq_tentOverlap hf hn 0
  simp only [add_zero] at h
  unfold deficit
  rw [← Finset.mul_sum, centralOverlap, ← h]
  field_simp
  ring

/-- Mean square capacity of a displaced cell. -/
def capacitySq (n : ℕ) (i : ℤ) : ℝ := if i = 0 ∨ i = n then 1 / 3 else 1

lemma integral_phaseCapacity_sq (n : ℕ) (i : ℤ) :
    ∫ u in (0 : ℝ)..1, phaseCapacity n i u ^ 2 = capacitySq n i := by
  have hid : ∫ u in (0 : ℝ)..1, u ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  unfold phaseCapacity capacitySq
  by_cases h1 : i = 0
  · simp only [h1, ite_true, true_or]
    rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) (1 : ℝ)]
    norm_num
  · by_cases h2 : i = n
    · simp only [h2, ite_true, or_true]
      split_ifs with h3
      · omega
      · exact hid
    · simp [h1, h2]

lemma second_moment_signedCell {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) {i : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) n) :
    ∫ u in (0 : ℝ)..1, signedCell f n i u ^ 2 = capacitySq n i - deficit f n i := by
  have hA := cellMass_continuous hf n true i
  have hB := cellMass_continuous hf n false i
  have h1 : ∫ u in (0 : ℝ)..1, signedCell f n i u ^ 2 = ∫ u in (0 : ℝ)..1,
      ((cellMass f n true i u + cellMass f n false i u) ^ 2 -
        4 * (cellMass f n true i u * cellMass f n false i u)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [signedCell_eq_sub hf hn]; ring
  rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    ← integral_phaseCapacity_sq]
  unfold deficit
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [cellMass_add hf hn hi hu]

/-- The contribution of cell `i` to `n - 1/2`. -/
def baseTerm (n : ℕ) (i : ℤ) : ℝ := if i = 0 ∨ i = n then 1 / 4 else 1

lemma sum_baseTerm {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n, baseTerm n i = n - 1 / 2 := by
  have h1 : ∀ i ∈ Finset.Icc (0 : ℤ) n, baseTerm n i =
      1 - (if i = 0 then (3 / 4 : ℝ) else 0) - (if i = (n : ℤ) then (3 / 4 : ℝ) else 0) := by
    intro i _
    unfold baseTerm
    by_cases h1 : i = 0
    · have : ¬ (0 : ℤ) = n := by omega
      simp [h1, this]; norm_num
    · by_cases h2 : i = n
      · subst h2; simp [hn.ne']; norm_num
      · simp [h1, h2]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
  ring

lemma fixedMean_sq_ge {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) {i : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) n) :
    baseTerm n i - 3 / 2 * deficit f n i ≤ fixedMean f n i ^ 2 := by
  have hM := second_moment_signedCell hf hn hi
  have hD := deficit_nonneg hf n i
  have hZ : signedCell f n i = slide (meshSign f n) i (i + 1) := funext (signedCell_eq f hn i)
  rw [Finset.mem_Icc] at hi
  unfold fixedMean
  by_cases hend : i = 0 ∨ i = n
  · -- a truncated end cell is 1-Lipschitz on the relevant offsets
    let X : ℝ → ℝ := fun u => signedCell f n i (max 0 (min u 1))
    have hXc : ∀ u ∈ Set.uIcc (0 : ℝ) 1, X u = signedCell f n i u := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [X]; rw [min_eq_left hu.2, max_eq_right hu.1]
    have hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |signedCell f n i u - signedCell f n i v| ≤ |u - v| := by
      intro u hu v hv
      rw [hZ, hf.slide_sign_sub]
      rcases hend with h | h
      · rw [h, integral_meshSign_left hn (by push_cast; linarith [hu.1])
          (by push_cast; linarith [hv.1]), zero_sub, abs_neg]
        refine (hf.abs_integral_meshSign n _ _).trans (le_of_eq ?_)
        congr 1; ring
      · rw [h, integral_meshSign_right (a := ((n : ℤ) : ℝ) + 1 - u) hn
          (by push_cast; linarith [hu.2]) (by push_cast; linarith [hv.2]), sub_zero]
        refine (hf.abs_integral_meshSign n _ _).trans (le_of_eq ?_)
        congr 1; ring
    have hclip : ∀ u : ℝ, max 0 (min u 1) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hv := variance_le_of_lip (X := X) fun u v => by
      refine (hlip _ (hclip u) _ (hclip v)).trans ?_
      rw [max_comm 0, max_comm 0]
      exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max u 1 v 1)
    rw [intervalIntegral.integral_congr hXc,
      intervalIntegral.integral_congr (g := fun u => signedCell f n i u ^ 2)
        (fun u hu => by simp only [hXc u hu]), hM] at hv
    simp only [baseTerm, capacitySq, hend, ite_true] at hv ⊢
    linarith
  · have hv := variance_le_half_deficit (X := signedCell f n i)
      (fun u v => by rw [hZ]; exact hf.slide_sign_lip n _ _ u v)
      (fun u _ => by
        rw [hZ]
        refine (hf.abs_integral_meshSign n _ _).trans (le_of_eq ?_)
        rw [show (i : ℝ) + 1 - u - (i - u) = 1 by ring, abs_one])
    rw [hM] at hv
    simp only [baseTerm, capacitySq, hend, ite_false] at hv ⊢
    linarith

/-- **Inequality (1).** The averaged central overlap bounds the squared norm of the fixed mean
vector from below.  Balance of the density is not needed. -/
theorem central_overlap_bound {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) - 1 / 2 - 3 * n * centralOverlap f n ≤
      ∑ i ∈ Finset.Icc (0 : ℤ) n, fixedMean f n i ^ 2 := by
  have h := Finset.sum_le_sum fun i (hi : i ∈ Finset.Icc (0 : ℤ) n) => fixedMean_sq_ge hf hn hi
  rw [Finset.sum_sub_distrib, sum_baseTerm hn, ← Finset.mul_sum, sum_deficit hf hn] at h
  linarith

/-! ### Equality for binary profiles on the native cells -/

/-- `f` is constant, with value `0` or `1`, on every open native cell. -/
def IsNativeBinary (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k < n, (∀ x ∈ Set.Ioo (2 / n * (k : ℝ)) (2 / n * ((k : ℝ) + 1)), f x = 0) ∨
    ∀ x ∈ Set.Ioo (2 / n * (k : ℝ)) (2 / n * ((k : ℝ) + 1)), f x = 1

lemma native_sign {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hb : IsNativeBinary f n) (k : ℤ) :
    ∃ z : ℝ, (∀ x ∈ Set.Ioo (k : ℝ) (k + 1), meshSign f n x = z) ∧
      (0 ≤ k ∧ k < n → z ^ 2 = 1) ∧ (¬ (0 ≤ k ∧ k < n) → z = 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hk : 0 ≤ k ∧ k < n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
    have hm : m < n := by exact_mod_cast hk.2
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hin : ∀ x ∈ Set.Ioo ((m : ℤ) : ℝ) ((m : ℤ) + 1), x ∈ Set.Icc (0 : ℝ) n ∧
        2 / (n : ℝ) * x ∈ Set.Ioo (2 / n * (m : ℝ)) (2 / n * ((m : ℝ) + 1)) := fun x hx => by
      rw [Int.cast_natCast] at hx
      refine ⟨⟨(Nat.cast_nonneg m).trans hx.1.le, hx.2.le.trans hm'⟩, ?_, ?_⟩
      · exact mul_lt_mul_of_pos_left hx.1 (by positivity)
      · exact mul_lt_mul_of_pos_left hx.2 (by positivity)
    rcases hb m hm with h | h
    · refine ⟨-1, fun x hx => ?_, fun _ => by norm_num, fun h' => absurd hk h'⟩
      rw [meshSign_eq f hn, Set.indicator_of_mem (hin x hx).1, h _ (hin x hx).2]; norm_num
    · refine ⟨1, fun x hx => ?_, fun _ => by norm_num, fun h' => absurd hk h'⟩
      rw [meshSign_eq f hn, Set.indicator_of_mem (hin x hx).1, h _ (hin x hx).2]; norm_num
  · refine ⟨0, fun x hx => meshSign_eq_zero hn fun h => hk ?_, fun h => absurd h hk, fun _ => rfl⟩
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h.1, hx.2]
    have h2 : (k : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith [h.2, hx.1]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < n := by exact_mod_cast h2
    exact ⟨by omega, h2'⟩

/-- Equality holds in (1) for every binary profile constant on the native cells. -/
theorem central_overlap_eq_of_native {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    (hb : IsNativeBinary f n) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n, fixedMean f n i ^ 2 =
      (n : ℝ) - 1 / 2 - 3 * n * centralOverlap f n := by
  have hterm : ∀ i ∈ Finset.Icc (0 : ℤ) n,
      fixedMean f n i ^ 2 = baseTerm n i - 3 / 2 * deficit f n i := by
    intro i hi
    have hM := second_moment_signedCell hf hn hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨y, hy, hy1, hy0⟩ := native_sign hn hb (i - 1)
    obtain ⟨z, hz, hz1, hz0⟩ := native_sign hn hb i
    have hform : ∀ u ∈ Set.uIcc (0 : ℝ) 1, signedCell f n i u = u * y + (1 - u) * z := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have e1 : ∫ x in ((i : ℝ) - u)..i, meshSign f n x = ∫ x in ((i : ℝ) - u)..i, y :=
        intervalIntegral.integral_congr_Ioo_of_le (by linarith [hu.1]) fun x hx =>
          hy x ⟨by push_cast; linarith [hx.1, hu.2], by push_cast; linarith [hx.2]⟩
      have e2 : ∫ x in (i : ℝ)..(i + 1 - u), meshSign f n x = ∫ x in (i : ℝ)..(i + 1 - u), z :=
        intervalIntegral.integral_congr_Ioo_of_le (by linarith [hu.2]) fun x hx =>
          hz x ⟨hx.1, by linarith [hx.2, hu.1]⟩
      rw [signedCell_eq f hn, slide, ← intervalIntegral.integral_add_adjacent_intervals
        (hf.meshSign_int n _ (i : ℝ)) (hf.meshSign_int n (i : ℝ) _), e1, e2,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      ring
    have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by rw [integral_id]; norm_num
    have hid2 : ∫ u in (0 : ℝ)..1, u ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
    have hmean : fixedMean f n i = (y + z) / 2 := by
      unfold fixedMean
      rw [intervalIntegral.integral_congr (g := fun u => (y - z) * u + z)
        (fun u hu => by simp only [hform u hu]; ring),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (by simp), intervalIntegral.integral_const_mul, hid]
      simp; ring
    have hsq : ∫ u in (0 : ℝ)..1, signedCell f n i u ^ 2 = (y ^ 2 + y * z + z ^ 2) / 3 := by
      rw [intervalIntegral.integral_congr
        (g := fun u => (y - z) ^ 2 * u ^ 2 + 2 * (y - z) * z * u + z ^ 2)
        (fun u hu => by simp only [hform u hu]; ring),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (by simp),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hid, hid2]
      simp; ring
    rw [hsq] at hM
    rw [hmean]
    by_cases hend : i = 0 ∨ i = n
    · have hD := deficit_nonneg hf n i
      simp only [baseTerm, capacitySq, hend, ite_true] at hM ⊢
      rcases hend with h | h
      · have := hy0 (by omega)
        have := hz1 (by omega)
        subst y
        nlinarith
      · have := hz0 (by omega)
        have := hy1 (by omega)
        subst z
        nlinarith
    · have h1 := hy1 (by omega)
      have h2 := hz1 (by omega)
      simp only [baseTerm, capacitySq, hend, ite_false] at hM ⊢
      nlinarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_baseTerm hn, ← Finset.mul_sum,
    sum_deficit hf hn]
  ring

/-! ## The two-prefix variance test -/

/-- The prefix mass `P_k(u) = ∑_{i<k} Z_i(u)`. -/
def prefixMass (f : ℝ → ℝ) (n k : ℕ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range k, signedCell f n i u

lemma prefixMass_eq {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) : prefixMass f n k u = ∫ x in (0 : ℝ)..(k - u), meshSign f n x := by
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := meshSign f n) (a := fun j : ℕ => (j : ℝ) - u) (n := k)
    (fun j _ => hf.meshSign_int n _ _)
  have h3 : prefixMass f n k u = ∫ x in ((0 : ℕ) - u : ℝ)..(k - u), meshSign f n x := by
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [signedCell_eq f hn, slide]
    push_cast
    rfl
  rw [h3, ← intervalIntegral.integral_add_adjacent_intervals (hf.meshSign_int n _ (0 : ℝ))
    (hf.meshSign_int n (0 : ℝ) _), integral_meshSign_left hn (by push_cast; linarith) le_rfl,
    zero_add]

/-- **Inequality (5).** For any two knots there is a direction of `ℓ¹` norm one in which the second
moment of the prefix masses of a single density is at most `1/12`. -/
theorem two_prefix_test {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    ∃ v₁ v₂ : ℝ, |v₁| + |v₂| = 1 ∧
      ∫ u in (0 : ℝ)..1, (v₁ * prefixMass f n k u + v₂ * prefixMass f n l u) ^ 2 ≤ 1 / 12 := by
  let R : ℕ → ℝ → ℝ := fun k u => ∫ x in (0 : ℝ)..(k - u), meshSign f n x
  have hR : ∀ k u v, |R k u - R k v| ≤ |u - v| := fun k u v => by
    have h : R k u - R k v = ∫ x in ((k : ℝ) - v)..(k - u), meshSign f n x := by
      simp only [R]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.meshSign_int n 0 ((k : ℝ) - v))
        (hf.meshSign_int n ((k : ℝ) - v) (k - u))]
      ring
    rw [h]
    refine (hf.abs_integral_meshSign n _ _).trans (le_of_eq ?_)
    rw [show (k : ℝ) - u - (k - v) = v - u by ring, abs_sub_comm]
  have hRc : ∀ k, Continuous (R k) := fun k =>
    continuous_of_lip (K := 1) fun u v => by rw [one_mul]; exact hR k u v
  obtain ⟨v₁, v₂, hv, hmean⟩ : ∃ v₁ v₂ : ℝ, |v₁| + |v₂| = 1 ∧
      v₁ * (∫ u in (0 : ℝ)..1, R k u) + v₂ * (∫ u in (0 : ℝ)..1, R l u) = 0 := by
    generalize (∫ u in (0 : ℝ)..1, R k u) = p
    generalize (∫ u in (0 : ℝ)..1, R l u) = q
    by_cases h : |p| + |q| = 0
    · have hp : p = 0 := abs_eq_zero.1 (by linarith [abs_nonneg p, abs_nonneg q])
      have hq : q = 0 := abs_eq_zero.1 (by linarith [abs_nonneg p, abs_nonneg q])
      exact ⟨1, 0, by simp, by simp [hp]⟩
    · have hpos : 0 < |p| + |q| := lt_of_le_of_ne (by positivity) (Ne.symm h)
      refine ⟨q / (|p| + |q|), -p / (|p| + |q|), ?_, by ring⟩
      rw [abs_div, abs_div, abs_neg, abs_of_pos hpos, ← add_div, add_comm |q|, div_self h]
  refine ⟨v₁, v₂, hv, ?_⟩
  have hc := variance_le_of_lip (X := fun u => v₁ * R k u + v₂ * R l u) fun u v => by
    calc _ = |v₁ * (R k u - R k v) + v₂ * (R l u - R l v)| := by congr 1; ring
      _ ≤ |v₁| * |u - v| + |v₂| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hR _ _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hR _ _ _) (abs_nonneg _))
      _ = |u - v| := by rw [← add_mul, hv, one_mul]
  have hR1 := hRc k
  have hR2 := hRc l
  rw [intervalIntegral.integral_add (f := fun u => v₁ * R k u) (g := fun u => v₂ * R l u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hmean] at hc
  refine le_trans (le_of_eq ?_) (by simpa using hc)
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [R, prefixMass_eq hf hn _ hu.1]

/-! ## The finite union of semidefinite relaxations -/

/-- The secant of `x²` on `[ℓ, ℓ+1]`. -/
def secant (l : ℕ) (x : ℝ) : ℝ := (2 * l + 1) * x - l * (l + 1)

/-- `L(W²)` minus the secant of the squared mean. -/
def secantVar {n : ℕ} (L : Quad n →ₗ[ℝ] ℝ) (W : Aff n) (l : ℕ) : ℝ :=
  L (affMul W W) - secant l (L (affQuad W))

/-- One branch of the union: each window mean lies in its chosen unit interval of `[0,m]`, and the
squared means in (2) are replaced by secants. -/
structure IsSecantFeasible {n : ℕ} (m : ℕ) (L : Quad n →ₗ[ℝ] ℝ) (l : Bool → ℤ → ℕ) (U : ℝ) : Prop
    extends IsCappedTable L U where
  interval_le : ∀ c, ∀ i ∈ Finset.Icc (1 - m : ℤ) n, l c i + 1 ≤ m
  mean_mem : ∀ c, ∀ i ∈ Finset.Icc (1 - m : ℤ) n,
    L (affQuad (window n m c i)) ∈ Set.Icc (l c i : ℝ) (l c i + 1)
  variance : ∑ i ∈ Finset.Icc (1 - m : ℤ) n,
    (secantVar L (window n m true i) (l true i) + secantVar L (window n m false i) (l false i)) ≤
      ((n : ℝ) + m) / 6

/-- The infimum of the caps feasible for some branch. -/
def secantBound (n m : ℕ) : ℝ :=
  sInf {U | ∃ (L : Quad n →ₗ[ℝ] ℝ) (l : Bool → ℤ → ℕ), IsSecantFeasible m L l U}

lemma card_windows (n m : ℕ) (r : ℝ) :
    ∑ _i ∈ Finset.Icc (1 - m : ℤ) n, r = (n + m) * r := by
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have : ((n : ℤ) + 1 - (1 - m)).toNat = n + m := by omega
  rw [this]; push_cast; ring

lemma window_mean_mem {n m : ℕ} {L : Quad n →ₗ[ℝ] ℝ} {U : ℝ} (hL : IsCappedTable L U)
    (c : Bool) (i : ℤ) : L (affQuad (window n m c i)) ∈ Set.Icc (0 : ℝ) m := by
  have h1 : ∀ i, 0 ≤ L (affQuad (cell n c i)) ∧ L (affQuad (cell n c i)) ≤ 1 := fun i => by
    by_cases hi : i ∈ Finset.Icc (0 : ℤ) n
    · refine ⟨hL.mean_nonneg c i hi, ?_⟩
      have h2 := hL.mean_add i hi
      have h3 := hL.mean_nonneg true i hi
      have h4 := hL.mean_nonneg false i hi
      have h5 : capacity n i ≤ 1 := by unfold capacity; split_ifs <;> norm_num
      cases c <;> linarith
    · rw [cell_of_not_mem c hi, affQuad_zero, map_zero]; norm_num
  rw [window, affQuad_sum, map_sum]
  refine ⟨Finset.sum_nonneg fun h _ => (h1 _).1, ?_⟩
  calc _ ≤ ∑ h ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun h _ => (h1 _).2
    _ = m := by simp

lemma exists_unit_interval {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    ∃ l : ℕ, l + 1 ≤ m ∧ x ∈ Set.Icc (l : ℝ) (l + 1) := by
  by_cases h : x = m
  · refine ⟨m - 1, by omega, ?_⟩
    have : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
    rw [this, h]; constructor <;> linarith
  · have hlt : x < m := lt_of_le_of_ne hx.2 h
    refine ⟨⌊x⌋₊, (Nat.floor_lt hx.1).2 hlt, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

/-- Every balanced density passes at least one branch. -/
theorem phys_isSecantFeasible {f : ℝ → ℝ} (hf : IsBalancedDensity f) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) :
    ∃ l, IsSecantFeasible m (physTable hf.toIsDensity n) l (peak f) := by
  have hF := phys_isFeasible hf hn m
  choose l h1 h2 using fun c i => exists_unit_interval hm (window_mean_mem hF.toIsCappedTable c i)
  have hle : ∀ c i, secantVar (physTable hf.toIsDensity n) (window n m c i) (l c i) ≤
      tableVar (physTable hf.toIsDensity n) (window n m c i) := fun c i => by
    have := h2 c i
    unfold secantVar tableVar secant
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sub_nonneg.2 this.2)]
  exact ⟨l, { hF.toIsCappedTable with
    interval_le := fun c i _ => h1 c i
    mean_mem := fun c i _ => h2 c i
    variance := (Finset.sum_le_sum fun i _ => add_le_add (hle _ _) (hle _ _)).trans hF.variance }⟩

/-- In a passing branch the exact aggregate variance is at most `(n+m)(1/6 + 1/2)`. -/
lemma IsSecantFeasible.aggregateVar_le {n m : ℕ} {L : Quad n →ₗ[ℝ] ℝ} {l : Bool → ℤ → ℕ} {U : ℝ}
    (hL : IsSecantFeasible m L l U) : aggregateVar m L ≤ ((n : ℝ) + m) * (1 / 6 + 1 / 2) := by
  have hle : ∀ c, ∀ i ∈ Finset.Icc (1 - m : ℤ) n, tableVar L (window n m c i) ≤
      secantVar L (window n m c i) (l c i) + 1 / 4 := fun c i _ => by
    unfold secantVar tableVar secant
    nlinarith [sq_nonneg (2 * (L (affQuad (window n m c i)) - l c i) - 1)]
  calc aggregateVar m L ≤ ∑ i ∈ Finset.Icc (1 - m : ℤ) n,
        ((secantVar L (window n m true i) (l true i) +
          secantVar L (window n m false i) (l false i)) + 1 / 2) :=
        Finset.sum_le_sum fun i hi => by linarith [hle true i hi, hle false i hi]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, card_windows]
        linarith [hL.variance]

/-- The sandwich for the finite union of convex branches, with final term `2/(3m²)`. -/
theorem secant_sandwich {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (_hmn : m ≤ n) :
    secantBound n m ≤ cStar ∧
      cStar ≤ ((n : ℝ) * secantBound n m + 2 * m) / (n + m) + 2 / (3 * (m : ℝ) ^ 2) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hbdd : BddBelow {U | ∃ (L : Quad n →ₗ[ℝ] ℝ) (l : Bool → ℤ → ℕ),
      IsSecantFeasible m L l U} := ⟨0, by rintro U ⟨L, l, hL⟩; exact hL.cap_nonneg⟩
  constructor
  · refine le_csInf ⟨_, _, isBalancedDensity_half, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact csInf_le hbdd ⟨_, phys_isSecantFeasible hf hn0 hm⟩
  · have h : ((cStar - 2 / (3 * (m : ℝ) ^ 2)) * (n + m) - 2 * m) / n ≤ secantBound n m := by
      refine le_csInf ⟨_, _, phys_isSecantFeasible isBalancedDensity_half hn0 hm⟩ ?_
      rintro U ⟨L, l, hL⟩
      have h1 := cStar_le_of_cappedTable hn0 hm hL.toIsCappedTable
      have h2 : aggregateVar m L / ((n + m) * (m : ℝ) ^ 2) ≤ 2 / (3 * (m : ℝ) ^ 2) := by
        calc _ ≤ ((n : ℝ) + m) * (1 / 6 + 1 / 2) / ((n + m) * (m : ℝ) ^ 2) := by
              gcongr; exact hL.aggregateVar_le
          _ = _ := by field_simp; norm_num
      have h3 := h1.trans (add_le_add le_rfl h2)
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at h3
      rw [div_le_iff₀ hn']
      linarith
    rw [div_le_iff₀ hn'] at h
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith


end

end ErdosMinimumOverlapMoments

