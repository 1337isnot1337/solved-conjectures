import Conjectures.RuzsaUniformDensityCube
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Randomizing one polynomial coefficient gives joint equidistribution of
the shifted vertical coordinates. The centers need no regularity. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

variable {Ω : Type*} [Fintype Ω] {n s : ℕ}

scoped instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp⟩

theorem haar_monomial (w : Ω → ℤ) (hw : w ≠ 0) :
    (∫ x, mFourier w x) = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  change (∫ x, mFourier w x ∂Measure.pi (fun _ : Ω => (volume : Measure UnitAddCircle))) = 0
  simp_rw [hvol]
  simpa only [eq_false_intro (Ne.symm hw), ite_false, ContinuousMap.inner_toLp,
    ← mFourier_neg, ← mFourier_add, neg_zero, add_zero] using!
      (orthonormal_iff_ite.mp orthonormal_mFourier) 0 w

omit [Fintype Ω] in
private theorem char_sum (z : Ω → Cyclic n) (S : Finset Ω) :
    ZMod.stdAddChar (∑ i ∈ S, z i) = ∏ i ∈ S, ZMod.stdAddChar (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem monomial_eval (w : Ω → ℤ) (z : Ω → Cyclic n)
    (c : Ω → UnitAddCircle) (b : Cyclic n) :
    mFourier w (fun u => ZMod.toAddCircle (b * z u) - c u) =
      ZMod.stdAddChar (b * ∑ u, (w u : Cyclic n) * z u) * mFourier w (-c) := by
  rw [mul_sum, char_sum]
  simp only [mFourier, ContinuousMap.coe_mk, ← prod_mul_distrib, Pi.neg_apply]
  apply prod_congr rfl
  intro i _
  have e : b * (w i * z i) = w i • (b * z i) := by rw [zsmul_eq_mul]; ring
  rw [e, fourier_apply, fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, ← map_zsmul]
  rfl

theorem average_monomial (w : Ω → ℤ) (z : Ω → Cyclic n) (c : Ω → UnitAddCircle) :
    ‖𝔼 b : Cyclic n, mFourier w (fun u => ZMod.toAddCircle (b * z u) - c u)‖ ≤
    hit (∑ u, (w u : Cyclic n) * z u) := by
  simp only [monomial_eval, ← expect_mul]
  rw [Fintype.expect_eq_sum_div_card, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  unfold hit
  split
  · rw [div_self (by exact_mod_cast Fintype.card_pos.ne'), one_mul]
    exact (mFourier w).norm_coe_le_norm (-c) |>.trans_eq mFourier_norm
  · simp

abbrev Trials (s n : ℕ) := CubePair s (Cyclic n) × Cyclic n

def verticals (center : Cyclic n → UnitAddCircle) (p : Trials s n) : UnitAddTorus (PairVertex s) :=
  fun u => ZMod.toAddCircle (p.2 * pairVertex p.1 u ^ s) - center (pairVertex p.1 u)

theorem cubeWeyl (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    (w : PairVertex s → ℤ) :
    Tendsto (fun n => 𝔼 p : Trials s n, mFourier w (verticals (center n) p)) atTop
      (𝓝 (∫ x, mFourier w x)) := by
  by_cases hw : w = 0
  · subst w
    simp [mFourier_zero]
  rw [haar_monomial w hw, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (rareCube hs w hw)
  rw [← univ_product_univ, expect_product]
  refine le_trans (RCLike.norm_expect_le (K := ℂ)) (expect_le_expect fun x _ => ?_)
  exact average_monomial w (fun u => pairVertex x u ^ s) (fun u => center n (pairVertex x u))

end Conjectures.Ruzsa
