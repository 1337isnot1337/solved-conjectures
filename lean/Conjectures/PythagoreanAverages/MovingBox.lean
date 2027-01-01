import Conjectures.PythagoreanAverages.Mixing
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Group.Circle

/-!
# Pythagorean averages: continuous spectrum along moving boxes

For commuting unitary operators and a vector whose spectral measure on the torus has no atoms, the
mean squares of the inner products along integer boxes with side lengths tending to infinity
converge to zero, uniformly in the test vector.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

theorem geom_int (z : Circle) (a : ℤ) (n : ℕ) :
    ((z : ℂ) - 1) * ∑ m ∈ Icc a (a + n - 1), ((z ^ m : Circle) : ℂ) =
      ((z ^ (a + n) : Circle) : ℂ) - ((z ^ a : Circle) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc a (a + (n + 1 : ℕ) - 1) = insert (a + n) (Icc a (a + n - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp), mul_add, ih]
    have h2 : ((z ^ (a + (n + 1 : ℕ)) : Circle) : ℂ) = z * ((z ^ (a + n) : Circle) : ℂ) := by
      rw [← Circle.coe_mul, ← zpow_one_add]; congr 2; push_cast; ring
    rw [h2]; ring

/-- Averages of a nontrivial character of `ℤ` over long intervals are small. -/
theorem norm_geom_le {z : Circle} (hz : z ≠ 1) {a b : ℤ} (hab : a ≤ b) :
    ‖((Icc a b).card : ℂ)⁻¹ * ∑ m ∈ Icc a b, ((z ^ m : Circle) : ℂ)‖ ≤
      2 / ‖(z : ℂ) - 1‖ / ((b - a : ℤ) + 1 : ℝ) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a + 1 by omega)
  have hb : b = a + n - 1 := by omega
  have hz' : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    hz (Circle.ext (h.trans Circle.coe_one.symm)))
  have h1 : ‖(z : ℂ) - 1‖ * ‖∑ m ∈ Icc a b, ((z ^ m : Circle) : ℂ)‖ ≤ 2 := by
    rw [← norm_mul, hb, geom_int]
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Circle.norm_coe]; norm_num
  have hcard : ((Icc a b).card : ℝ) = ((b - a : ℤ) + 1 : ℝ) := by
    rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  have hpos : (0 : ℝ) < ((b - a : ℤ) + 1 : ℝ) := by
    have : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hab
    linarith
  rw [norm_mul, norm_inv, Complex.norm_natCast, hcard, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [le_div_iff₀ hz', mul_comm]; exact h1

theorem norm_avg_circle_le (z : Circle) (a b : ℤ) :
    ‖((Icc a b).card : ℂ)⁻¹ * ∑ m ∈ Icc a b, ((z ^ m : Circle) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine inv_mul_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [Circle.norm_coe]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character of `ℤ^ι` given by a point of the torus. -/
def torusChar (ξ : ι → Circle) (u : ι → ℤ) : Circle := ∏ i, ξ i ^ u i

theorem avg_torusChar (ξ : ι → Circle) (lo hi : ι → ℤ) :
    ((Icc lo hi).card : ℂ)⁻¹ * ∑ u ∈ Icc lo hi, (torusChar ξ u : ℂ) =
      ∏ i, (((Icc (lo i) (hi i)).card : ℂ)⁻¹ * ∑ m ∈ Icc (lo i) (hi i), ((ξ i ^ m : Circle) : ℂ)) := by
  rw [prod_mul_distrib, prod_univ_sum, Pi.Icc_eq, Fintype.card_piFinset]
  push_cast
  rw [prod_inv_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  exact coe_circle_prod _ _

omit [DecidableEq ι] in
theorem torusChar_sub (ξ ζ : ι → Circle) (u v : ι → ℤ) :
    (torusChar ξ (u - v) : ℂ) * conj (torusChar ζ (u - v) : ℂ) =
      (torusChar (ξ / ζ) u : ℂ) * conj (torusChar (ξ / ζ) v : ℂ) := by
  have h : ∀ ξ : ι → Circle, torusChar ξ (u - v) = torusChar ξ u / torusChar ξ v := fun ξ => by
    simp only [torusChar, Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, prod_div_distrib]
  have h' : ∀ u, torusChar (ξ / ζ) u = torusChar ξ u / torusChar ζ u := fun u => by
    simp only [torusChar, Pi.div_apply, div_zpow, prod_div_distrib]
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_mul,
    h, h, h', h']
  congr 1
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [mul_mul_mul_comm, mul_mul_mul_comm, mul_comm (torusChar ζ u)⁻¹]

omit [DecidableEq ι] in
theorem measurable_torusChar (u : ι → ℤ) : Measurable fun ξ : ι → Circle => (torusChar ξ u : ℂ) := by
  have h1 : Continuous fun ξ : ι → Circle => torusChar ξ u :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (u i)
  exact (continuous_subtype_val.comp h1).measurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Mixing along moving boxes.**  Let `U` be a unitary representation of `ℤ^ι` and let `F` be a
vector whose spectral measure `σ` on the torus has no atoms.  For integer boxes all of whose side
lengths tend to infinity, the averages of `|⟨U^u F, w⟩|²` over the boxes tend to zero, uniformly
in `‖w‖ ≤ 1`. -/
theorem moving_box_decay (U : Multiplicative (ι → ℤ) →* (H ≃ₗᵢ[ℂ] H)) (F : H)
    {σ : Measure (ι → Circle)} [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hσ : ∀ u : ι → ℤ, ⟪F, U (.ofAdd u) F⟫_ℂ = ∫ ξ, ((∏ i, ξ i ^ u i : Circle) : ℂ) ∂σ)
    {lo hi : ℕ → ι → ℤ} (hbox : ∀ i, Tendsto (fun N => hi N i - lo N i) atTop atTop) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ N in atTop, ∀ w : H, ‖w‖ ≤ 1 →
      ((Icc (lo N) (hi N)).card : ℝ)⁻¹ *
        ∑ u ∈ Icc (lo N) (hi N), ‖⟪U (.ofAdd u) F, w⟫_ℂ‖ ^ 2 ≤ ε := by
  let avg : ℕ → (ι → Circle) → ℂ := fun N ξ =>
    ((Icc (lo N) (hi N)).card : ℂ)⁻¹ * ∑ u ∈ Icc (lo N) (hi N), (torusChar ξ u : ℂ)
  have havg1 : ∀ N ξ, ‖avg N ξ‖ ≤ 1 := fun N ξ => by
    simp only [avg, avg_torusChar, norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_avg_circle_le _ _ _
  have hm : ∀ N, Measurable fun z : (ι → Circle) × (ι → Circle) => ‖avg N (z.1 / z.2)‖ ^ 2 :=
    fun N => by
      have h1 : Measurable (avg N) :=
        (Finset.measurable_sum _ fun u _ => measurable_torusChar u).const_mul _
      exact ((h1.comp (measurable_fst.div measurable_snd)).norm).pow_const 2
  have hdiag : ∀ᵐ z ∂(σ.prod σ), z.1 ≠ z.2 := by
    have h1 : MeasurableSet {z : (ι → Circle) × (ι → Circle) | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : (ι → Circle) × (ι → Circle) => z.1 ≠ z.2)
      h1.compl).mpr (.of_forall fun ξ => ?_)
    rw [ae_iff]
    refine measure_mono_null (fun ζ hζ => ?_) (measure_singleton (μ := σ) ξ)
    exact (not_not.mp hζ).symm
  have hlim : Tendsto (fun N => ∫ z, ‖avg N (z.1 / z.2)‖ ^ 2 ∂(σ.prod σ)) atTop (𝓝 0) := by
    rw [← integral_zero ((ι → Circle) × (ι → Circle)) ℝ (μ := σ.prod σ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (hm N).aestronglyMeasurable) (integrable_const 1) (fun N => .of_forall fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (havg1 N _)
    · filter_upwards [hdiag] with z hz
      obtain ⟨i, hi'⟩ : ∃ i, z.1 i ≠ z.2 i := by
        by_contra! h; exact hz (funext h)
      have hz1 : (z.1 / z.2) i ≠ 1 := fun h => hi' (div_eq_one.mp h)
      have h2 : Tendsto (fun N => 2 / ‖((z.1 / z.2) i : ℂ) - 1‖ /
          ((hi N i - lo N i : ℤ) + 1 : ℝ)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ 1
          (tendsto_intCast_atTop_atTop.comp (hbox i))) _
      have h3 : Tendsto (fun N => avg N (z.1 / z.2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h2
        filter_upwards [(hbox i).eventually_ge_atTop 0] with N hN
        simp only [avg, avg_torusChar, norm_prod]
        refine le_trans ?_ (norm_geom_le hz1 (sub_nonneg.mp hN))
        rw [← mul_prod_erase univ _ (mem_univ i)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_avg_circle_le _ _ _)
      simpa using h3.norm.pow 2
  filter_upwards [hlim.eventually_le_const (show 0 < ε ^ 2 by positivity)] with N hN w hw
  set Q := Icc (lo N) (hi N)
  have hinner : ∀ u v, ⟪U (.ofAdd u) F, U (.ofAdd v) F⟫_ℂ = ∫ ξ, (torusChar ξ (v - u) : ℂ) ∂σ := by
    intro u v
    have h1 : U (.ofAdd v) F = U (.ofAdd u) (U (.ofAdd (v - u)) F) := by
      change _ = (U (.ofAdd u) * U (.ofAdd (v - u))) F
      rw [← map_mul, ← ofAdd_add, add_sub_cancel]
    rw [h1, LinearIsometryEquiv.inner_map_map, hσ]; rfl
  have hint : ∀ u, Integrable (fun ξ : ι → Circle => (torusChar ξ u : ℂ)) σ := fun u =>
    Integrable.of_bound (measurable_torusChar u).aestronglyMeasurable 1
      (.of_forall fun ξ => (Circle.norm_coe _).le)
  have hsq : ∀ u v, ((‖⟪U (.ofAdd u) F, U (.ofAdd v) F⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, (torusChar (z.1 / z.2) v : ℂ) * conj (torusChar (z.1 / z.2) u : ℂ) ∂(σ.prod σ) := by
    intro u v
    rw [hinner, Complex.ofReal_pow, ← Complex.mul_conj', ← integral_conj, ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun z => torusChar_sub _ _ _ _)
  have hkey : ∑ u ∈ Q, ∑ v ∈ Q, (Q.card : ℝ)⁻¹ * (Q.card : ℝ)⁻¹ *
      ‖⟪U (.ofAdd u) F, U (.ofAdd v) F⟫_ℂ‖ ^ 2 = ∫ z, ‖avg N (z.1 / z.2)‖ ^ 2 ∂(σ.prod σ) := by
    have h1 : ((∑ u ∈ Q, ∑ v ∈ Q, (Q.card : ℝ)⁻¹ * (Q.card : ℝ)⁻¹ *
        ‖⟪U (.ofAdd u) F, U (.ofAdd v) F⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ z, ‖avg N (z.1 / z.2)‖ ^ 2 ∂(σ.prod σ) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      have hi2 : ∀ u v, Integrable (fun z : (ι → Circle) × (ι → Circle) =>
          ((Q.card : ℂ)⁻¹ * (Q.card : ℂ)⁻¹) *
            ((torusChar (z.1 / z.2) v : ℂ) * conj (torusChar (z.1 / z.2) u : ℂ))) (σ.prod σ) := by
        intro u v
        refine Integrable.const_mul (Integrable.of_bound (C := 1) ?_ (.of_forall fun z => ?_)) _
        · have hd : Measurable fun z : (ι → Circle) × (ι → Circle) => z.1 / z.2 :=
            measurable_fst.div measurable_snd
          exact (((measurable_torusChar v).comp hd).mul
            (Complex.continuous_conj.measurable.comp
              ((measurable_torusChar u).comp hd))).aestronglyMeasurable
        · rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul]
      have h2 : ∀ z : (ι → Circle) × (ι → Circle), ((‖avg N (z.1 / z.2)‖ ^ 2 : ℝ) : ℂ) =
          ∑ u ∈ Q, ∑ v ∈ Q, ((Q.card : ℂ)⁻¹ * (Q.card : ℂ)⁻¹) *
            ((torusChar (z.1 / z.2) v : ℂ) * conj (torusChar (z.1 / z.2) u : ℂ)) := by
        intro z
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [avg]
        rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, mul_mul_mul_comm, sum_mul_sum,
          mul_sum, sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
      simp only [h2]
      rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hi2 u v,
        Complex.ofReal_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [integral_finsetSum _ fun v _ => hi2 u v, Complex.ofReal_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [integral_const_mul, ← hsq]; push_cast; ring
    exact_mod_cast h1
  have h1 := sum_inner_sq_le Q (fun _ => (Q.card : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun u => U (.ofAdd u) F) w
  rw [hkey, ← mul_sum] at h1
  refine h1.trans ?_
  have h2 : Real.sqrt (∫ z, ‖avg N (z.1 / z.2)‖ ^ 2 ∂(σ.prod σ)) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε.le, hN⟩
  calc _ ≤ 1 * ε := mul_le_mul (pow_le_one₀ (norm_nonneg _) hw) h2 (Real.sqrt_nonneg _) zero_le_one
    _ = ε := one_mul _

end PythagoreanAverages

end
