import Conjectures.PachSelectionConstant.Defs
import Conjectures.PachSelectionConstant.Prekopa
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The upper bound for Pach's selection constant

`IsPachConstant.le` gives the bound of Karasev, Kynčl, Paták, Patáková and Tancer with explicit
lower order terms.  The proof here is different from theirs.  All colour classes are the same
grid in the unit cube.  If `p` lies in all simplices with one vertex in each `Y i`, then the cones
`{y | ⟪y, v - p⟫ ≤ 0 for all v ∈ Y i}` cover the space, so one of them has Gaussian measure at
least `1 / (d + 1)`.  The Prékopa–Leindler inequality then bounds the volume of the polar cone of
that cone in a bounded region, and this region contains the grid cells of `Y i - p`.
-/

namespace PachSelectionConstant

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The Gaussian weight `exp (-|x|² / l)`. -/
noncomputable def gauss (l : ℝ) (x : Fin d → ℝ) : ℝ := Real.exp (-(l⁻¹ * ∑ k, x k ^ 2))

theorem measurable_gauss (l : ℝ) : Measurable (gauss l : (Fin d → ℝ) → ℝ) := by
  unfold gauss; fun_prop

theorem lintegral_gauss {l : ℝ} (hl : 0 < l) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (gauss l x) = ENNReal.ofReal (√(Real.pi * l) ^ d) := by
  have e : ∀ x : Fin d → ℝ, gauss l x = ∏ k, Real.exp (-l⁻¹ * x k ^ 2) := by
    intro x
    rw [← Real.exp_sum, gauss, ← Finset.mul_sum, neg_mul]
  have hi : Integrable (gauss l : (Fin d → ℝ) → ℝ) := by
    have := Integrable.fintype_prod (𝕜 := ℝ) (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ (t : ℝ) => Real.exp (-l⁻¹ * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (inv_pos.2 hl)
    exact this.congr (Filter.Eventually.of_forall fun x => (e x).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-l⁻¹ * t ^ 2)),
    integral_gaussian, Fintype.card_fin, div_inv_eq_mul]

/-- The volume bound from the Prékopa–Leindler inequality: `A` is a bounded set that is nearly
polar to `K`. -/
theorem volume_le_of_polar {l δ : ℝ} (hl : 0 < l) (hl1 : l < 1) (hδ : δ ≤ l)
    {A K : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (hA4 : ∀ x ∈ A, ∀ k, |x k| ≤ 2)
    (hAK : ∀ x ∈ A, ∀ y ∈ K, ∑ k, x k * y k ≤ δ * ∑ k, |y k|)
    (hKG : ENNReal.ofReal (√(Real.pi * l) ^ d) ≤
      (d + 1 : ℕ) * ∫⁻ y in K, ENNReal.ofReal (gauss l y)) :
    volume A ≤ ENNReal.ofReal (Real.exp (5 * d) * (d + 1 : ℝ) ^ (1 / l) * √(Real.pi * l) ^ d) := by
  set G : ℝ := √(Real.pi * l) ^ d with hG
  have hG0 : 0 < G := by have := Real.pi_pos; positivity
  set M : ℝ := Real.exp (5 * d * l) with hM
  set S := ∫⁻ y in K, ENNReal.ofReal (gauss l y) with hS
  have hpl := prekopa_leindler (f := A.indicator 1)
    (g := K.indicator fun y => ENNReal.ofReal (gauss l y))
    (h := fun z => ENNReal.ofReal M * ENNReal.ofReal (gauss l z))
    (measurable_one.indicator hA) ((measurable_gauss l).ennreal_ofReal.indicator hK)
    ((measurable_gauss l).ennreal_ofReal.const_mul _) hl (sub_pos.2 hl1) (by ring) (by
      intro x y
      by_cases hx : x ∈ A
      swap
      · simp [hx, ENNReal.zero_rpow_of_pos hl]
      by_cases hy : y ∈ K
      swap
      · simp [hy, ENNReal.zero_rpow_of_pos (sub_pos.2 hl1)]
      rw [indicator_of_mem hx, indicator_of_mem hy, Pi.one_apply, ENNReal.one_rpow, one_mul,
        ENNReal.ofReal_rpow_of_pos (show 0 < gauss l y from Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gauss, gauss, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : ∑ k, (l • x + (1 - l) • y) k ^ 2 ≤ 5 * d * l ^ 2 + (1 - l) * ∑ k, y k ^ 2 := by
        have e : ∑ k, (l • x + (1 - l) • y) k ^ 2 = l ^ 2 * ∑ k, x k ^ 2 +
            2 * l * (1 - l) * ∑ k, x k * y k + (1 - l) ^ 2 * ∑ k, y k ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        have h2 : ∑ k, x k ^ 2 ≤ d * 4 := by
          refine (Finset.sum_le_card_nsmul _ _ 4 fun k _ => ?_).trans (by simp)
          have := hA4 x hx k
          rw [← sq_abs]; nlinarith [abs_nonneg (x k)]
        have h3 : ∑ k, |y k| ≤ d * (1 / 2) + (1 / 2) * ∑ k, y k ^ 2 := by
          rw [Finset.mul_sum]
          have : (d : ℝ) * (1 / 2) = ∑ _k : Fin d, (1 / 2 : ℝ) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq_abs (y k)]; nlinarith [sq_nonneg (|y k| - 1)]
        have h4 := hAK x hx y hy
        have hy0 : 0 ≤ ∑ k, y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        have hy1 : 0 ≤ ∑ k, |y k| := Finset.sum_nonneg fun k _ => abs_nonneg _
        have h5 : ∑ k, x k * y k ≤ l * (d * (1 / 2) + (1 / 2) * ∑ k, y k ^ 2) :=
          h4.trans (mul_le_mul hδ h3 hy1 hl.le)
        have h6 := mul_le_mul_of_nonneg_left h5 (by nlinarith : 0 ≤ 2 * l * (1 - l))
        have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
        have hd : (0 : ℝ) ≤ d := by positivity
        rw [e]
        nlinarith [mul_nonneg hd (pow_pos hl 3).le,
          mul_nonneg (mul_nonneg hl.le (sub_pos.2 hl1).le) (mul_nonneg hl.le hy0),
          mul_nonneg (mul_nonneg hl.le (sub_pos.2 hl1).le) hy0]
      have h8 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hl).le
      have e2 : l⁻¹ * (5 * d * l ^ 2 + (1 - l) * ∑ k, y k ^ 2) =
          5 * d * l + (l⁻¹ * ∑ k, y k ^ 2) * (1 - l) := by field_simp
      rw [e2] at h8
      linarith)
  rw [lintegral_indicator_one hA, lintegral_indicator hK,
    lintegral_const_mul _ (measurable_gauss l).ennreal_ofReal, lintegral_gauss hl, ← hS, ← hG]
    at hpl
  have hN : (0 : ℝ) < d + 1 := by positivity
  have hS1 : ENNReal.ofReal (G / (d + 1)) ≤ S := by
    rw [ENNReal.ofReal_div_of_pos hN]
    refine ENNReal.div_le_of_le_mul' ?_
    refine hKG.trans (le_of_eq ?_)
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  have h1 : volume A ^ l * ENNReal.ofReal ((G / (d + 1)) ^ (1 - l)) ≤ ENNReal.ofReal (M * G) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine le_trans ?_ hpl
    gcongr
  have hq : 0 < (G / (d + 1)) ^ (1 - l) := by positivity
  have h2 : volume A ^ l ≤ ENNReal.ofReal (M * G / (G / (d + 1)) ^ (1 - l)) := by
    rw [ENNReal.ofReal_div_of_pos hq]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hq)) (Or.inl ENNReal.ofReal_ne_top)).2
      h1
  have h3 : M * G / (G / (d + 1)) ^ (1 - l) ≤
      (Real.exp (5 * d) * (d + 1 : ℝ) ^ (1 / l) * G) ^ l := by
    rw [Real.mul_rpow (by positivity) hG0.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul, ← hM, ← Real.rpow_mul hN.le, one_div_mul_cancel hl.ne', Real.rpow_one,
      div_le_iff₀ hq, Real.div_rpow hG0.le hN.le]
    have e1 : G ^ l * G ^ (1 - l) = G := by
      rw [← Real.rpow_add hG0]; simp
    have e2 : (d + 1 : ℝ) ^ (1 - l) ≤ d + 1 := by
      calc (d + 1 : ℝ) ^ (1 - l) ≤ (d + 1 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
              (by linarith)
        _ = _ := Real.rpow_one _
    have hq2 : 0 < (d + 1 : ℝ) ^ (1 - l) := by positivity
    calc M * G = M * G * 1 := by ring
      _ ≤ M * G * ((d + 1) / (d + 1 : ℝ) ^ (1 - l)) := by
          gcongr
          rwa [one_le_div hq2]
      _ = M * (d + 1) * (G ^ l * G ^ (1 - l)) / (d + 1 : ℝ) ^ (1 - l) := by rw [e1]; ring
      _ = _ := by ring
  have h4 := h2.trans (ENNReal.ofReal_le_ofReal h3)
  rw [← ENNReal.ofReal_rpow_of_pos (by positivity)] at h4
  exact (ENNReal.rpow_le_rpow_iff hl).1 h4

/-- The grid point with coordinates `j k / m`. -/
noncomputable def gridPt (m : ℕ) (j : Fin d → Fin m) : Fin d → ℝ := fun k => (j k : ℝ) / m

theorem gridPt_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (gridPt m : (Fin d → Fin m) → Fin d → ℝ) := by
  intro j j' h
  funext k
  have h1 := congrFun h k
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [gridPt] at h1
  rw [div_left_inj' hm'] at h1
  exact Fin.ext (by exact_mod_cast h1)

theorem gridPt_mem {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) (k : Fin d) :
    0 ≤ gridPt m j k ∧ gridPt m j k ≤ 1 := by
  refine ⟨by unfold gridPt; positivity, ?_⟩
  unfold gridPt
  rw [div_le_one (by positivity)]
  exact_mod_cast (j k).2.le

/-- The half-open cube with side `1 / m` and lowest corner `v - p`. -/
def cell (m : ℕ) (p v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k => Ico (v k - p k) (v k - p k + 1 / m)

theorem volume_cells {m : ℕ} (hm : 0 < m) (p : Fin d → ℝ) (Y : Finset (Fin d → ℝ))
    (hY : Y ⊆ Finset.univ.image (gridPt m)) :
    volume (⋃ v ∈ Y, cell m p v) = ENNReal.ofReal (Y.card / (m : ℝ) ^ d) := by
  have hm' : (0 : ℝ) < m := by positivity
  rw [measure_biUnion_finset]
  · have : ∀ v ∈ Y, volume (cell m p v) = ENNReal.ofReal (1 / m) ^ d := by
      intro v _
      rw [cell, volume_pi_pi]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div, inv_pow, div_eq_mul_inv]
  · intro v hv w hw hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hY hv)
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (hY hw)
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    refine hne (congrArg _ (funext fun k => ?_))
    have h1 := hx k (mem_univ k)
    have h2 := hx' k (mem_univ k)
    simp only [gridPt, mem_Ico] at h1 h2
    have h3 : (j k : ℝ) / m < j' k / m + 1 / m := by linarith
    have h4 : (j' k : ℝ) / m < j k / m + 1 / m := by linarith
    rw [← add_div, div_lt_div_iff_of_pos_right hm'] at h3 h4
    have h5 : (j k : ℕ) < j' k + 1 := by exact_mod_cast h3
    have h6 : (j' k : ℕ) < j k + 1 := by exact_mod_cast h4
    exact Fin.ext (by omega)
  · intro v _
    exact MeasurableSet.univ_pi fun k => measurableSet_Ico

/-- If `p` lies in all simplices with one vertex in each `Y i`, then the cones
`{y | ⟪y, v - p⟫ ≤ 0 for all v ∈ Y i}` cover the space. -/
theorem cones_cover {p : Fin d → ℝ} {Y : Fin (d + 1) → Finset (Fin d → ℝ)}
    (hp : ∀ y : Fin (d + 1) → Fin d → ℝ, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y))
    (y : Fin d → ℝ) : ∃ i, ∀ v ∈ Y i, ∑ k, (v k - p k) * y k ≤ 0 := by
  by_contra hc
  push Not at hc
  choose v hv hpos using hc
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ k, y k • LinearMap.proj k
  have hφ : ∀ x, φ x = ∑ k, x k * y k := fun x => by
    simp [φ, mul_comm]
  have h1 : Set.range v ⊆ {x | φ p < φ x} := by
    rintro _ ⟨i, rfl⟩
    have := hpos i
    simp only [sub_mul, Finset.sum_sub_distrib] at this
    simp only [Set.mem_ofPred_eq, hφ]
    linarith
  have h2 : φ p < φ p := convexHull_min h1 (convex_halfSpace_gt φ.isLinear _) (hp v hv)
  exact lt_irrefl _ h2

/-- The upper bound for every admissible constant, with a free parameter `l`. -/
theorem IsPachConstant.le_of_param {c : ℝ} (hc : IsPachConstant d c) {l : ℝ} (hl : 0 < l)
    (hl1 : l < 1) : c ≤ Real.exp (5 * d) * (d + 1 : ℝ) ^ (1 / l) * √(Real.pi * l) ^ d := by
  classical
  have hpi := Real.pi_pos
  rcases le_or_gt c 0 with hc0 | hc0
  · exact hc0.trans (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / l)
  have hm0' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hml : 1 / (m : ℝ) ≤ l := by
    rw [div_le_iff₀ hm0']
    rw [div_lt_iff₀ hl] at hm
    linarith
  have hcard : (Finset.univ.image (gridPt m : (Fin d → Fin m) → Fin d → ℝ)).card = m ^ d := by
    rw [Finset.card_image_of_injective _ (gridPt_injective hm0)]; simp
  obtain ⟨p, Y, hYX, hYc, hp⟩ := hc (m ^ d) (fun _ => Finset.univ.image (gridPt m)) fun _ => hcard
  have hY01 : ∀ i, ∀ v ∈ Y i, ∀ k, 0 ≤ v k ∧ v k ≤ 1 := by
    intro i v hv k
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hYX i hv)
    exact gridPt_mem hm0 j k
  have hYne : ∀ i, (Y i).Nonempty := fun i => by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (Y i).card := lt_of_lt_of_le (by positivity) (hYc i)
    exact_mod_cast this
  choose v0 hv0 using hYne
  have hp01 : ∀ k, 0 ≤ p k ∧ p k ≤ 1 := by
    intro k
    have h1 : Set.range v0 ⊆ (fun x : Fin d → ℝ => x k) ⁻¹' Icc 0 1 := by
      rintro _ ⟨i, rfl⟩
      exact hY01 i _ (hv0 i) k
    exact convexHull_min h1 ((convex_Icc (0 : ℝ) 1).is_linear_preimage
      (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ).isLinear) (hp v0 hv0)
  let K : Fin (d + 1) → Set (Fin d → ℝ) := fun i =>
    ⋂ v ∈ Y i, {y | ∑ k, (v k - p k) * y k ≤ 0}
  have hK : ∀ i, MeasurableSet (K i) := fun i => Finset.measurableSet_biInter _ fun v _ =>
    measurableSet_le (by fun_prop) measurable_const
  have hcover : (⋃ i, K i) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := cones_cover hp y
    exact mem_iUnion.2 ⟨i, mem_iInter₂.2 hi⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ∫⁻ y in K i, ENNReal.ofReal (gauss l y)) Finset.univ_nonempty
  have hKG : ENNReal.ofReal (√(Real.pi * l) ^ d) ≤
      (d + 1 : ℕ) * ∫⁻ y in K i, ENNReal.ofReal (gauss l y) := by
    rw [← lintegral_gauss hl, ← setLIntegral_univ, ← hcover]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ _ hi).trans ?_
    simp [nsmul_eq_mul]
  have h1 := volume_le_of_polar hl hl1 hml
    (A := ⋃ v ∈ Y i, cell m p v) (K := K i)
    (Finset.measurableSet_biUnion _ fun v _ => MeasurableSet.univ_pi fun k => measurableSet_Ico)
    (hK i) (fun x hx k => by
      obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
      have h1 := hx k (mem_univ k)
      have h2 := hY01 i v hv k
      have h3 := hp01 k
      rw [mem_Ico] at h1
      rw [abs_le]
      constructor <;> linarith) (fun x hx y hy => by
      obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
      have h1 : ∑ k, (v k - p k) * y k ≤ 0 := mem_iInter₂.1 hy v hv
      have h2 : ∑ k, x k * y k ≤ ∑ k, ((v k - p k) * y k + 1 / m * |y k|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h3 := hx k (mem_univ k)
        rw [mem_Ico] at h3
        have h4 : (x k - (v k - p k)) * y k ≤ 1 / m * |y k| :=
          (le_abs_self _).trans (by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith)
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
      linarith) hKG
  rw [volume_cells hm0 p (Y i) (hYX i), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hYc i

theorem log_div_lt_one (hd : 1 ≤ d) : Real.log (d + 1) / d < 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_one hd']
  have := Real.log_lt_sub_one_of_pos (x := (d : ℝ) + 1) (by positivity) (by linarith)
  linarith

/-- The explicit upper bound `c ≤ e^(6 d) (π ln (d + 1) / d)^(d / 2)`. -/
theorem IsPachConstant.le {c : ℝ} (hc : IsPachConstant d c) (hd : 1 ≤ d) :
    c ≤ Real.exp (6 * d) * √(Real.pi * (Real.log (d + 1) / d)) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
  refine (hc.le_of_param (by positivity) (log_div_lt_one hd)).trans (le_of_eq ?_)
  congr 1
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  field_simp
  ring

end PachSelectionConstant
