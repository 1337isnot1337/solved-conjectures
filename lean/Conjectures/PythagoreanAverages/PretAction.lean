import Conjectures.PythagoreanAverages.Factor

/-!
# Pythagorean averages: pretentious actions

The statement of Theorem 4.1 of Frantzikinakis and Mountakis (arXiv:2508.09778v3) on recurrence
for pretentious actions, and the action on the pretentious factor of a general action, which is
pretentious.  The published theorem is only stated here; later results take it as an explicit
hypothesis.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

open scoped Classical in
/-- The upper density of a set of pairs of positive integers along the squares `[1, N]²`. -/
def upperDensity (S : Set (ℕ × ℕ)) : ℝ :=
  limsup (fun N : ℕ => (((box N).filter (· ∈ S)).card : ℝ) / (N : ℝ) ^ 2) atTop

/-- A multiplicative action is **pretentious** if the spectral measure of every square-integrable
function is carried by the pretentious phases. -/
def MultAction.IsPretentious {X : Type*} [MeasurableSpace X] {μ : Measure X} (A : MultAction μ) :
    Prop := ∀ f : Lp ℂ 2 μ, specMeasure A.rep f pretSetᶜ = 0

/-- **Frantzikinakis–Mountakis, Theorem 4.1** (arXiv:2508.09778v3), as a proposition.  For a
pretentious multiplicative action, a nonnegative `F ∈ L^∞`, positive integers `a, b` and
`P₁ = 2 a m n`, `P₂ = m² - a b n²`, `P₃ = m² + a b n²`, for every `ε > 0` the integral of
`T_{P₁} F · T_{P₂} F · T_{P₃} F` is at least `(∫ F)³ - ε` for a set of pairs `(m, n)` with
`m > √(a b) n` of positive upper density. -/
def FMTheorem.{u} : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (B : MultAction ν),
    B.IsPretentious → ∀ F : Y → ℝ, MemLp F ∞ ν → 0 ≤ᵐ[ν] F →
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
      0 < upperDensity {x : ℕ × ℕ | Real.sqrt (a * b) * x.2 < x.1 ∧
        (∫ y, F y ∂ν) ^ 3 - ε ≤ ∫ y, F (B.T (2 * a * x.1 * x.2).toPNat' y) *
          F (B.T (x.1 ^ 2 - a * b * x.2 ^ 2).toPNat' y) *
          F (B.T (x.1 ^ 2 + a * b * x.2 ^ 2).toPNat' y) ∂ν}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

namespace MultAction

/-- The space `X` with the pretentious factor as its σ-algebra. -/
def FactorSpace (_A : MultAction μ) : Type _ := X

instance (A : MultAction μ) : MeasurableSpace A.FactorSpace := A.pretFactor

/-- The identity map onto the factor. -/
def toFactor (A : MultAction μ) : X → A.FactorSpace := id

theorem measurable_toFactor (A : MultAction μ) : Measurable A.toFactor :=
  measurable_id'' A.pretFactor_le

/-- The measure on the factor. -/
def factorMeasure (A : MultAction μ) : Measure A.FactorSpace := μ.map A.toFactor

instance (A : MultAction μ) : IsProbabilityMeasure A.factorMeasure :=
  ⟨by rw [factorMeasure, Measure.map_apply A.measurable_toFactor .univ, Set.preimage_univ,
    measure_univ]⟩

theorem measurable_rat_factor (A : MultAction μ) (hFKM : FKMTheorem) (r : PosRat) :
    Measurable[A.pretFactor, A.pretFactor] (A.rat r) := by
  intro E hE
  obtain ⟨hE', h1⟩ := A.nearConst_of_measurableSet hE
  refine (A.measurableSet_pretFactor_iff hFKM).mpr
    ⟨(A.preserves_rat r).measurable hE', spec_of_nearConst hFKM ?_⟩
  have h2 := h1.op r
  rw [A.rep_l2] at h2
  exact h2

/-- The transformations of the factor. -/
def factorMap (A : MultAction μ) (n : ℕ+) : Equiv.Perm A.FactorSpace := A.T n

theorem measurable_factorMap (A : MultAction μ) (hFKM : FKMTheorem) (n : ℕ+) :
    Measurable (A.factorMap n) := by
  have := A.measurable_rat_factor hFKM (pr n)
  rw [A.rat_pr] at this
  exact this

theorem measurable_factorMap_symm (A : MultAction μ) (hFKM : FKMTheorem) (n : ℕ+) :
    Measurable (A.factorMap n).symm := by
  have := A.measurable_rat_factor hFKM (pr n)⁻¹
  rw [_root_.map_inv, A.rat_pr] at this
  exact this

/-- The action on the pretentious factor. -/
def factorAction (A : MultAction μ) (hFKM : FKMTheorem) : MultAction A.factorMeasure where
  T := A.factorMap
  map_one := A.map_one
  map_mul := A.map_mul
  preserves n := by
    refine ⟨A.measurable_factorMap hFKM n, ?_⟩
    rw [factorMeasure, Measure.map_map (A.measurable_factorMap hFKM n) A.measurable_toFactor]
    have h2 : A.factorMap n ∘ A.toFactor = A.toFactor ∘ A.T n := rfl
    rw [h2, ← Measure.map_map A.measurable_toFactor (A.preserves n).measurable,
      (A.preserves n).map_eq]
  measurable_symm := A.measurable_factorMap_symm hFKM

/-- A bounded function on the factor as a function on the space. -/
def lift (A : MultAction μ) (F : Func A.FactorSpace) : Func X :=
  comp F A.toFactor A.measurable_toFactor

theorem norm_lift (A : MultAction μ) (F : Func A.FactorSpace) :
    ‖l2 A.factorMeasure F‖ = ‖l2 μ (A.lift F)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_l2_sq, norm_l2_sq, factorMeasure,
    integral_map A.measurable_toFactor.aemeasurable
      ((measurable F).norm.pow_const 2).aestronglyMeasurable]
  rfl

/-- The action on the pretentious factor is pretentious. -/
theorem isPretentious_factorAction (A : MultAction μ) (hFKM : FKMTheorem) :
    (A.factorAction hFKM).IsPretentious := by
  intro f
  refine spec_of_nearConst hFKM ?_
  refine Lp.induction (by norm_num) (fun f => NearConst (A.factorAction hFKM).rep f) ?_ ?_ ?_ f
  · intro c E hE _
    obtain ⟨hE', h1⟩ := A.nearConst_of_measurableSet hE
    have h2 : NearConst (A.factorAction hFKM).rep (l2 A.factorMeasure (chi E hE)) := by
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := h1 ε hε
      refine ⟨K₀, fun K hK => (hK₀ K hK).mono fun j hj => le_trans (le_of_eq ?_) hj⟩
      unfold osc
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      rw [op_sub_l2, op_sub_l2, norm_lift]; rfl
    have h3 := h2.smul c
    convert h3 using 1
    refine Lp.ext ?_
    rw [Lp.simpleFunc.coe_indicatorConst]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE)
      (hμs := measure_ne_top A.factorMeasure E) (c := c),
      Lp.coeFn_smul c (l2 A.factorMeasure (chi E hE)), l2_ae A.factorMeasure (chi E hE)]
      with x h4 h5 h6
    rw [h4, h5, Pi.smul_apply, h6]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, chi_mem hE hx]; simp
    · rw [Set.indicator_of_notMem hx, chi_notMem hE hx]; simp
  · intro f g hf hg _ h1 h2
    exact h1.add h2
  · refine isClosed_of_closure_subset fun f hf => NearConst.of_approx fun ε hε => ?_
    obtain ⟨g, hg, h1⟩ := Metric.mem_closure_iff.mp hf ε hε
    exact ⟨g, hg, by rw [← dist_eq_norm]; exact h1.le⟩

end MultAction

end PythagoreanAverages

end
