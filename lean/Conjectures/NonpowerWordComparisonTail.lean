import Conjectures.NonpowerWordStationaryComparison

/-! Control of the count cutoff by the missing mass outside a finite
head. The tail budget vanishes in expectation for every law on unit
partitions. No moment condition on the number of parts is needed. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def tailError (k : ℕ) (x : RankSpace) :=
  2 * (1 - headSum k x + 1 / ((k : ℝ) + 1))

theorem continuous_tailError (k : ℕ) : Continuous (tailError k) :=
  continuous_const.mul ((continuous_const.sub (continuous_headSum k)).add continuous_const)

def tailTest (k : ℕ) : RankTest := (cube_extension (continuous_tailError k)).choose

theorem tailTest_apply (k : ℕ) {x : RankSpace} (hx : massPartition x) :
    tailTest k x = tailError k x :=
  (cube_extension (continuous_tailError k)).choose_spec x (subPartition_cube hx.sub)

theorem tailTest_limit {μ : Measure RankSpace} [IsProbabilityMeasure μ]
    (hm : ∀ᵐ x ∂μ, massPartition x) :
    Tendsto (fun k => ∫ x, tailTest k x ∂μ) atTop (𝓝 0) := by
  rw [← show (∫ _ : RankSpace, (0 : ℝ) ∂μ) = 0 from integral_zero _ _]
  apply tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
  · exact fun k => (tailTest k).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards [hm] with x hx
    have h0 : 0 ≤ headSum k x := sum_nonneg fun i _ => hx.1 i
    have h1 : headSum k x ≤ 1 := hx.sub.2.2 k
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have h3 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    rw [tailTest_apply k hx,Real.norm_eq_abs,tailError,abs_le]
    constructor <;> linarith
  filter_upwards [hm] with x hx
  have ht : Tendsto (fun k => headSum k x) atTop (𝓝 1) := hx.2.2.tendsto_sum_nat
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_self,add_zero] at hs
  have hh := hs.const_mul 2
  rw [mul_zero] at hh
  exact hh.congr fun k => (tailTest_apply k hx).symm

def comparisonLoss (δ c : ℝ) (x y : RankSpace) : ℝ :=
  if ∀ i, |x i - y i| ≤ δ then 0 else c

/-- Each admissible value may encode a different partial matching of
the same two lists. We need neither an optimal matching nor a selection
measurable in the two inputs. -/
def SplitComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
    ∃ (V : RankSpace → RankSpace → ℝ → Prop) (C : ℝ),
      (∀ x y v, V x y v → massPartition x ∧ massPartition y ∧ 0 ≤ v) ∧
      (∀ f g : RankTest, (∀ x y v, V x y v → f x - g y ≤ v) →
        ∀ x y, massPartition x → massPartition y → f x - g y ≤ C) ∧
      ∀ f g : RankTest, (∀ x y v, V x y v → f x - g y ≤ v) →
        ∀ x y v, V x y v → lazyTest f x - lazyTest g y ≤
          v + tailError k x + tailError k y - comparisonLoss δ c x y

theorem comparison_scale (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < c → ∃ a : ℝ, 0 < a ∧
      ∀ x y, massPartition x → massPartition y →
        a * (F x - F y - ε) ≤ comparisonLoss δ c x y := by
  obtain ⟨δ,hd,hs⟩ := rank_modulus F.continuous he
  refine ⟨δ,hd,fun c hc => ?_⟩
  let a := c / (2 * ‖F‖ + 1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,fun x y hx hy => ?_⟩
  rw [comparisonLoss]
  split
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr
      ((le_abs_self _).trans (hs x (subPartition_cube hx.sub) y (subPartition_cube hy.sub) h)))
  have hb (z : RankSpace) : |F z| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  have hxy : F x - F y - ε ≤ 2 * ‖F‖ + 1 := by
    linarith [(abs_le.mp (hb x)).2,(abs_le.mp (hb y)).1]
  exact (mul_le_mul_of_nonneg_left hxy ha.le).trans_eq (div_mul_cancel₀ c (by positivity))


end
end FerayNonpower
