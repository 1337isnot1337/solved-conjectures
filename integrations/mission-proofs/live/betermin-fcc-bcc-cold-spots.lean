import Definitions.Def_Prove2MeCheckerboardColdSpots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Tactic


/-!
# Universal cold spots of the checkerboard lattices and their duals

For `n ≥ 3`, `a > 0` and `L = D_n` or `L = D_n*`, the global minimizers `z` of the Gaussian sum
`∑ exp (-a |x - z|²)` over `x ∈ L` are exactly the deep holes of `L`, the points at maximal distance
from `L` (`universal_cold_spots`). In dimension three these lattices are FCC and BCC. The case of
`D_n` with `n ≥ 4` was proved earlier by Yu Li and Qihang Wang, *Universal cold spots of
checkerboard lattices*, Zenodo, doi:10.5281/zenodo.23567522.

Outline.

* Poisson summation (from Mathlib) and a finite form of the Jacobi triple product, passed to the
  limit, write the one-dimensional Gaussian sum `theta B t` as `F (cos 2πt)` for a function `F` that
  is a positive multiple of a product of factors `1 + b_j x` with `0 < b_j < 1`. The structure
  `Profile` lists the properties of `F` used later.
* For `D_n*` the Gaussian sum is `∏ F (x i) + ∏ F (-x i)` with `x i = cos (2π z i)`. Moving two
  entries of `(-1, 1)` apart with fixed sum decreases both products, so at most one entry of a
  minimizer differs from `±1`.
* For `D_n` the Gaussian sum is `(∏ theta + ∏ thetaAlt) / 2`, and
  `theta t ^ 4 - thetaAlt t ^ 4` is smallest exactly on `(1/2)ℤ`.
* The minimizers and the deep holes are both identified with the explicit sets `CheckerboardHole`
  and `DualCheckerboardHole`.
-/

open Filter Topology
open scoped BigOperators

namespace BeterminColdSpots

/-! ## The one-dimensional Gaussian sum and its Fourier series -/

/-- The one-dimensional Gaussian sum `∑ exp (-B (m - t)²)` over the integers. -/
noncomputable def theta (B t : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-B * (m - t) ^ 2)

theorem summable_theta {B : ℝ} (hB : 0 < B) (t : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (-B * (m - t) ^ 2)) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel (-t) (div_pos hB Real.pi_pos)).summable
  refine h.congr fun m ↦ ?_
  congr 1
  field_simp
  ring

theorem theta_add_int (B t : ℝ) (k : ℤ) : theta B (t + k) = theta B t := by
  unfold theta
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  congr 2
  simp

theorem theta_neg (B t : ℝ) : theta B (-t) = theta B t := by
  unfold theta
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  congr 1
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- Poisson summation for `theta`, as a cosine series. -/
theorem exists_theta_eq_cos_series {B : ℝ} (hB : 0 < B) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ Summable (fun m : ℤ ↦ q ^ (m ^ 2)) ∧
      ∀ t, theta B t = C * ∑' m : ℤ, q ^ (m ^ 2) * Real.cos (m * (2 * Real.pi * t)) := by
  have hs : 0 < B / Real.pi := div_pos hB Real.pi_pos
  have hs' : 0 < 1 / (B / Real.pi) := one_div_pos.mpr hs
  have key : ∀ t : ℝ, HasSum (fun m : ℤ ↦ (Real.exp (-Real.pi * (1 / (B / Real.pi)))) ^ (m ^ 2) *
      Real.cos (m * (2 * Real.pi * t))) (HurwitzZeta.cosKernel (t : UnitAddCircle)
        (1 / (B / Real.pi))) := by
    intro t
    have h := Complex.hasSum_re (HurwitzZeta.hasSum_int_cosKernel t hs')
    rw [Complex.ofReal_re] at h
    refine h.congr_fun fun m ↦ ?_
    rw [Complex.re_mul_ofReal, mul_comm]
    congr 1
    · rw [show (2 * Real.pi * Complex.I * t * m : ℂ) = ((m * (2 * Real.pi * t) : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    · rw [← Real.rpow_intCast, ← Real.exp_mul]
      congr 1
      push_cast
      ring
  refine ⟨1 / (B / Real.pi) ^ (1 / 2 : ℝ), Real.exp (-Real.pi * (1 / (B / Real.pi))),
    by positivity, Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hs'
    linarith
  · simpa using (key 0).summable
  · intro t
    rw [(key t).tsum_eq, ← HurwitzZeta.evenKernel_functional_equation, ← theta_neg]
    unfold theta
    rw [← (HurwitzZeta.hasSum_int_evenKernel t hs).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 1
    field_simp
    ring

/-! ## A finite Jacobi triple product and its limit -/

/-- Partial products of a summable sequence of factors converge to a positive number. -/
theorem exists_tendsto_prod_one_add {f : ℕ → ℝ} (hf : Summable f) (hpos : ∀ i, 0 < 1 + f i) :
    Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 + f i)) atTop
      (𝓝 (Real.exp (∑' i, Real.log (1 + f i)))) :=
  (Real.hasProd_of_hasSum_log hpos
    (Real.summable_log_one_add_of_summable hf).hasSum).tendsto_prod_nat

/-- The finite product `(1 - Q) (1 - Q²) ⋯ (1 - Q^r)`. -/
def qprod (Q : ℝ) (r : ℕ) : ℝ := ∏ i ∈ Finset.range r, (1 + -Q ^ (i + 1))

/-- The reciprocal of `qprod`, extended by zero to negative integers. -/
noncomputable def qinv (Q : ℝ) (k : ℤ) : ℝ := if k < 0 then 0 else (qprod Q k.toNat)⁻¹

/-- The coefficients of the finite Jacobi product. -/
noncomputable def coeff (Q : ℝ) (N : ℕ) (m : ℤ) : ℝ :=
  qprod Q (2 * N) * qinv Q (N + m) * qinv Q (N - m)

section Jacobi

variable {Q : ℝ}

theorem factor_pos (h0 : 0 < Q) (h1 : Q < 1) (i : ℕ) : 0 < 1 + -Q ^ (i + 1) := by
  have := pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero i)
  simp only [Nat.succ_eq_add_one] at this
  linarith

theorem qprod_pos (h0 : 0 < Q) (h1 : Q < 1) (r : ℕ) : 0 < qprod Q r :=
  Finset.prod_pos fun i _ ↦ factor_pos h0 h1 i

theorem qprod_le_one (h0 : 0 < Q) (h1 : Q < 1) (r : ℕ) : qprod Q r ≤ 1 :=
  Finset.prod_le_one (fun i _ ↦ (factor_pos h0 h1 i).le) fun i _ ↦ by
    have := pow_pos h0 (i + 1)
    linarith

theorem qprod_antitone (h0 : 0 < Q) (h1 : Q < 1) : Antitone (qprod Q) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  unfold qprod
  rw [Finset.prod_range_succ]
  refine mul_le_of_le_one_right (qprod_pos h0 h1 r).le ?_
  have := pow_pos h0 (r + 1)
  linarith

theorem exists_qprod_limit (h0 : 0 < Q) (h1 : Q < 1) :
    ∃ L > 0, Tendsto (qprod Q) atTop (𝓝 L) ∧ ∀ r, L ≤ qprod Q r := by
  have hs : Summable (fun i : ℕ ↦ -Q ^ (i + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0.le h1)).neg
  have ht := exists_tendsto_prod_one_add hs (factor_pos h0 h1)
  exact ⟨_, Real.exp_pos _, ht, fun r ↦ (qprod_antitone h0 h1).le_of_tendsto ht r⟩

theorem qinv_sub_one (h0 : 0 < Q) (h1 : Q < 1) (k : ℤ) :
    qinv Q (k - 1) = (1 - Q ^ k) * qinv Q k := by
  unfold qinv
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [if_pos hk, if_pos (by omega), mul_zero]
  · simp
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [if_neg (by omega), if_neg (by omega)]
    have e1 : ((r : ℤ) + 1 - 1).toNat = r := by omega
    have e2 : ((r : ℤ) + 1).toNat = r + 1 := by omega
    have e3 : Q ^ ((r : ℤ) + 1) = Q ^ (r + 1) := by exact_mod_cast zpow_natCast Q (r + 1)
    have hp := (qprod_pos h0 h1 r).ne'
    have hf := (factor_pos h0 h1 r).ne'
    rw [e1, e2, e3, show qprod Q (r + 1) = qprod Q r * (1 + -Q ^ (r + 1)) from
      Finset.prod_range_succ _ _]
    field_simp
    ring

theorem qinv_nonneg (h0 : 0 < Q) (h1 : Q < 1) (k : ℤ) : 0 ≤ qinv Q k := by
  unfold qinv
  split_ifs
  · exact le_rfl
  · exact (inv_pos.mpr (qprod_pos h0 h1 _)).le

/-- The recurrence for the coefficients of the finite Jacobi product. -/
theorem coeff_succ (h0 : 0 < Q) (h1 : Q < 1) (N : ℕ) (m : ℤ) :
    coeff Q (N + 1) m = (1 + Q ^ (2 * N + 1)) * coeff Q N m +
      Q ^ ((N : ℤ) + 1 - m) * coeff Q N (m - 1) + Q ^ ((N : ℤ) + 1 + m) * coeff Q N (m + 1) := by
  have hQ := h0.ne'
  have a1 := qinv_sub_one h0 h1 ((N : ℤ) + 1 + m)
  have a2 := qinv_sub_one h0 h1 ((N : ℤ) + m)
  have b1 := qinv_sub_one h0 h1 ((N : ℤ) + 1 - m)
  have b2 := qinv_sub_one h0 h1 ((N : ℤ) - m)
  rw [show (N : ℤ) + 1 + m - 1 = N + m by ring] at a1
  rw [show (N : ℤ) + 1 - m - 1 = N - m by ring] at b1
  unfold coeff
  rw [show (N : ℤ) + (m - 1) = N + m - 1 by ring, show (N : ℤ) - (m - 1) = N + 1 - m by ring,
    show (N : ℤ) + (m + 1) = N + 1 + m by ring, show (N : ℤ) - (m + 1) = N - m - 1 by ring,
    a2, b2, a1, b1, Nat.cast_succ, show qprod Q (2 * (N + 1)) =
      qprod Q (2 * N) * (1 + -Q ^ (2 * N + 1)) * (1 + -Q ^ (2 * N + 1 + 1)) by
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
        unfold qprod
        rw [Finset.prod_range_succ, Finset.prod_range_succ]]
  generalize qinv Q ((N : ℤ) + 1 + m) = X
  generalize qinv Q ((N : ℤ) + 1 - m) = Y
  generalize qprod Q (2 * N) = p
  have hA : Q ^ m ≠ 0 := zpow_ne_zero _ hQ
  simp only [zpow_add₀ hQ, zpow_sub₀ hQ, zpow_natCast, zpow_one, pow_succ, pow_mul']
  generalize Q ^ m = A at hA ⊢
  generalize Q ^ N = M
  field_simp
  ring

/-- The finite Jacobi product, written as a cosine sum. -/
theorem finite_jacobi {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hs : Summable (fun m : ℤ ↦ q ^ (m ^ 2)))
    {M : ℝ} (hM : ∀ N m, |coeff (q ^ 2) N m| ≤ M) (θ : ℝ) (N : ℕ) :
    ∑' m : ℤ, coeff (q ^ 2) N m * q ^ (m ^ 2) * Real.cos (m * θ) =
      ∏ j ∈ Finset.range N, (1 + 2 * q ^ (2 * j + 1) * Real.cos θ + q ^ (4 * j + 2)) := by
  have hq := h0.ne'
  have hQ0 : 0 < q ^ 2 := by positivity
  have hQ1 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have hsum : ∀ N (c : ℤ → ℝ), (∀ m, |c m| ≤ 1) →
      Summable (fun m : ℤ ↦ coeff (q ^ 2) N m * q ^ (m ^ 2) * c m) := by
    intro N c hc
    refine (hs.mul_left M).of_norm_bounded fun m ↦ ?_
    have hz : 0 < q ^ (m ^ 2) := zpow_pos h0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hz]
    calc _ ≤ M * q ^ (m ^ 2) * 1 := by
          have := hM N m
          have := hc m
          have := (abs_nonneg _).trans (hM N m)
          gcongr
      _ = _ := mul_one _
  induction N with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [coeff, qprod, qinv]
    · intro m hm
      have : coeff (q ^ 2) 0 m = 0 := by
        unfold coeff qinv
        rcases lt_or_gt_of_ne hm with h | h
        · simp [h]
        · simp [h]
      simp [this]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    set g : ℤ → ℝ := fun m ↦ coeff (q ^ 2) N m * q ^ (m ^ 2) with hg
    have s0 := hsum N (fun m ↦ Real.cos (m * θ)) fun m ↦ Real.abs_cos_le_one _
    have s1 := hsum N (fun m ↦ Real.cos ((m + 1 : ℤ) * θ)) fun m ↦ Real.abs_cos_le_one _
    have s2 := hsum N (fun m ↦ Real.cos ((m - 1 : ℤ) * θ)) fun m ↦ Real.abs_cos_le_one _
    have e1 : ∑' m : ℤ, g (m - 1) * Real.cos (m * θ) =
        ∑' m : ℤ, g m * Real.cos ((m + 1 : ℤ) * θ) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      simp
    have e2 : ∑' m : ℤ, g (m + 1) * Real.cos (m * θ) =
        ∑' m : ℤ, g m * Real.cos ((m - 1 : ℤ) * θ) := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
      simp
    have s1' : Summable (fun m : ℤ ↦ g (m - 1) * Real.cos (m * θ)) := by
      rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
      simpa [Function.comp_def] using s1
    have s2' : Summable (fun m : ℤ ↦ g (m + 1) * Real.cos (m * θ)) := by
      rw [← (Equiv.subRight (1 : ℤ)).summable_iff]
      simpa [Function.comp_def] using s2
    have hpt : ∀ m : ℤ, coeff (q ^ 2) (N + 1) m * q ^ (m ^ 2) * Real.cos (m * θ) =
        (1 + q ^ (4 * N + 2)) * (g m * Real.cos (m * θ)) +
          q ^ (2 * N + 1) * (g (m - 1) * Real.cos (m * θ) + g (m + 1) * Real.cos (m * θ)) := by
      intro m
      have z1 : (q ^ 2) ^ ((N : ℤ) + 1 - m) * q ^ (m ^ 2) =
          q ^ (2 * N + 1) * q ^ ((m - 1) ^ 2) := by
        rw [← zpow_natCast q (2 * N + 1), ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        congr 1
        push_cast
        ring
      have z2 : (q ^ 2) ^ ((N : ℤ) + 1 + m) * q ^ (m ^ 2) =
          q ^ (2 * N + 1) * q ^ ((m + 1) ^ 2) := by
        rw [← zpow_natCast q (2 * N + 1), ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        congr 1
        push_cast
        ring
      have z3 : (q ^ 2) ^ (2 * N + 1) = q ^ (4 * N + 2) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [coeff_succ hQ0 hQ1, z3]
      simp only [hg]
      linear_combination coeff (q ^ 2) N (m - 1) * Real.cos (m * θ) * z1 +
        coeff (q ^ 2) N (m + 1) * Real.cos (m * θ) * z2
    rw [tsum_congr hpt, (s0.mul_left _).tsum_add ((s1'.add s2').mul_left _), tsum_mul_left,
      tsum_mul_left, s1'.tsum_add s2', e1, e2, ← s1.tsum_add s2]
    have hc : ∀ m : ℤ, g m * Real.cos ((m + 1 : ℤ) * θ) + g m * Real.cos ((m - 1 : ℤ) * θ) =
        2 * Real.cos θ * (g m * Real.cos (m * θ)) := by
      intro m
      push_cast
      rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
      ring
    rw [tsum_congr hc, tsum_mul_left]
    ring

/-- The limit of the finite Jacobi products: the cosine series is a positive multiple of a
limit of products of linear factors in `cos θ`. -/
theorem jacobi_limit {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (hs : Summable (fun m : ℤ ↦ q ^ (m ^ 2))) :
    ∃ L > 0, ∀ θ : ℝ, Tendsto (fun N ↦ ∏ j ∈ Finset.range N,
      (1 + 2 * q ^ (2 * j + 1) * Real.cos θ + q ^ (4 * j + 2))) atTop
        (𝓝 (L * ∑' m : ℤ, q ^ (m ^ 2) * Real.cos (m * θ))) := by
  have hQ0 : 0 < q ^ 2 := by positivity
  have hQ1 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  obtain ⟨L, hL, hlim, hle⟩ := exists_qprod_limit hQ0 hQ1
  have hinv : ∀ k, qinv (q ^ 2) k ≤ L⁻¹ := by
    intro k
    unfold qinv
    split_ifs
    · positivity
    · exact inv_anti₀ hL (hle _)
  have hM : ∀ N m, |coeff (q ^ 2) N m| ≤ 1 * L⁻¹ * L⁻¹ := by
    intro N m
    unfold coeff
    have a := qinv_nonneg hQ0 hQ1 (N + m)
    have b := qinv_nonneg hQ0 hQ1 (N - m)
    have c := (qprod_pos hQ0 hQ1 (2 * N)).le
    rw [abs_of_nonneg (by positivity)]
    gcongr
    · exact qprod_le_one hQ0 hQ1 _
    · exact hinv _
    · exact hinv _
  have hqinv : ∀ m : ℤ, Tendsto (fun N : ℕ ↦ qinv (q ^ 2) (N + m)) atTop (𝓝 L⁻¹) := by
    intro m
    have ht : Tendsto (fun N : ℕ ↦ ((N : ℤ) + m).toNat) atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [eventually_ge_atTop (b + m.natAbs)] with N hN
      omega
    refine ((hlim.comp ht).inv₀ hL.ne').congr' ?_
    filter_upwards [eventually_ge_atTop m.natAbs] with N hN
    rw [qinv, if_neg (by omega)]
    rfl
  have hcoeff : ∀ m : ℤ, Tendsto (fun N : ℕ ↦ coeff (q ^ 2) N m) atTop (𝓝 L⁻¹) := by
    intro m
    have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num)
    have h := ((hlim.comp h2).mul (hqinv m)).mul (hqinv (-m))
    rw [mul_inv_cancel₀ hL.ne', one_mul] at h
    simpa [coeff, sub_eq_add_neg, Function.comp_def] using h
  refine ⟨L⁻¹, inv_pos.mpr hL, fun θ ↦ ?_⟩
  simp_rw [← finite_jacobi h0 h1 hs hM θ, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left (1 * L⁻¹ * L⁻¹)) (fun m ↦ ?_)
    (Eventually.of_forall fun N m ↦ ?_)
  · simpa only [mul_assoc] using (hcoeff m).mul_const (q ^ (m ^ 2) * Real.cos (m * θ))
  · have hz : 0 < q ^ (m ^ 2) := zpow_pos h0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hz]
    calc _ ≤ 1 * L⁻¹ * L⁻¹ * q ^ (m ^ 2) * 1 := by
          have := hM N m
          have := Real.abs_cos_le_one (m * θ)
          gcongr
      _ = _ := mul_one _

end Jacobi

/-! ## The Gaussian sum as a function of the cosine -/

/-- The properties of the one-dimensional Gaussian sum, as a function `F` of `x = cos 2πt`, that
the minimization uses. -/
structure Profile (F : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < F x
  mono : StrictMonoOn F (Set.Icc (-1) 1)
  spread : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1,
    ∀ y' ∈ Set.Icc (-1 : ℝ) 1, x' + y' = x + y → x' * y' < x * y → F x' * F y' < F x * F y

/-- A convergent product of factors `1 + b_j x` with `0 < b_j < 1` has these properties. -/
theorem profile_of_product {b : ℕ → ℝ} (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j < 1)
    (hb : Summable b) {K : ℝ} (hK : 0 < K) :
    Profile (fun x ↦ K * Real.exp (∑' j, Real.log (1 + b j * x))) := by
  have hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ j, 0 < 1 + b j * x := by
    rintro x ⟨h1, h2⟩ j
    nlinarith [hb0 j, hb1 j]
  have hs : ∀ x : ℝ, Summable (fun j ↦ Real.log (1 + b j * x)) := fun x ↦
    Real.summable_log_one_add_of_summable (hb.mul_right x)
  refine ⟨fun x _ ↦ by positivity, ?_, ?_⟩
  · intro x hx y hy hxy
    have hlt : ∀ j, Real.log (1 + b j * x) < Real.log (1 + b j * y) := fun j ↦
      Real.log_lt_log (hf x hx j) (by nlinarith [hb0 j])
    have := (hs x).tsum_lt_tsum (fun j ↦ (hlt j).le) (hlt 0) (hs y)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr this) hK
  · intro x hx y hy x' hx' y' hy' hsum hprod
    have hlt : ∀ j, Real.log (1 + b j * x') + Real.log (1 + b j * y') <
        Real.log (1 + b j * x) + Real.log (1 + b j * y) := by
      intro j
      rw [← Real.log_mul (hf x' hx' j).ne' (hf y' hy' j).ne',
        ← Real.log_mul (hf x hx j).ne' (hf y hy j).ne']
      refine Real.log_lt_log (mul_pos (hf x' hx' j) (hf y' hy' j)) ?_
      have h1 := mul_lt_mul_of_pos_left hprod (pow_pos (hb0 j) 2)
      have h2 : b j * (x' + y') = b j * (x + y) := by rw [hsum]
      nlinarith
    have := ((hs x').add (hs y')).tsum_lt_tsum (fun j ↦ (hlt j).le) (hlt 0) ((hs x).add (hs y))
    rw [(hs x').tsum_add (hs y'), (hs x).tsum_add (hs y)] at this
    have h3 := Real.exp_lt_exp.mpr this
    rw [Real.exp_add, Real.exp_add] at h3
    have h4 := mul_lt_mul_of_pos_left h3 (mul_pos hK hK)
    linarith

/-- The one-dimensional Gaussian sum is a function of `cos 2πt` with the properties listed
in `Profile`. -/
theorem exists_profile {B : ℝ} (hB : 0 < B) :
    ∃ F : ℝ → ℝ, Profile F ∧ ∀ t, theta B t = F (Real.cos (2 * Real.pi * t)) := by
  obtain ⟨C, q, hC, h0, h1, hs, hθ⟩ := exists_theta_eq_cos_series hB
  obtain ⟨L, hL, hlim⟩ := jacobi_limit h0 h1 hs
  have hgeo : ∀ k : ℕ, 0 < k → Summable (fun j : ℕ ↦ q ^ (k * j)) := by
    intro k hk
    simp_rw [pow_mul]
    exact summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ h0.le h1 hk.ne')
  have hd : Summable (fun j : ℕ ↦ q ^ (4 * j + 2)) := by
    simp_rw [pow_add]
    exact (hgeo 4 (by norm_num)).mul_right _
  have hn : Summable (fun j : ℕ ↦ 2 * q ^ (2 * j + 1)) := by
    simp_rw [pow_add]
    exact ((hgeo 2 (by norm_num)).mul_right _).mul_left _
  set b : ℕ → ℝ := fun j ↦ 2 * q ^ (2 * j + 1) / (1 + q ^ (4 * j + 2)) with hbdef
  have hb0 : ∀ j, 0 < b j := fun j ↦ by simp only [hbdef]; positivity
  have hb1 : ∀ j, b j < 1 := by
    intro j
    simp only [hbdef]
    rw [div_lt_one (by positivity)]
    have : q ^ (2 * j + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have e : q ^ (4 * j + 2) = (q ^ (2 * j + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [e]
    nlinarith [sq_pos_of_pos (sub_pos.mpr this)]
  have hb : Summable b := by
    refine hn.of_nonneg_of_le (fun j ↦ (hb0 j).le) fun j ↦ ?_
    refine div_le_self (by positivity) ?_
    have : 0 < q ^ (4 * j + 2) := by positivity
    linarith
  set D := Real.exp (∑' j : ℕ, Real.log (1 + q ^ (4 * j + 2)))
  have hD : 0 < D := Real.exp_pos _
  refine ⟨_, profile_of_product hb0 hb1 hb (K := C * L⁻¹ * D) (by positivity), fun t ↦ ?_⟩
  set x := Real.cos (2 * Real.pi * t) with hx
  have hpos : ∀ j, 0 < 1 + b j * x := fun j ↦ by
    have := Real.neg_one_le_cos (2 * Real.pi * t)
    nlinarith [hb0 j, hb1 j]
  have t1 := exists_tendsto_prod_one_add hd (fun j ↦ by positivity)
  have t2 := exists_tendsto_prod_one_add (hb.mul_right x) hpos
  have t3 := t1.mul t2
  simp_rw [← Finset.prod_mul_distrib] at t3
  have huniq := tendsto_nhds_unique (hlim (2 * Real.pi * t)) (t3.congr fun N ↦ ?_)
  · rw [hθ t]
    change C * _ = C * L⁻¹ * D * _
    rw [show ∀ S, C * L⁻¹ * D * S = C * L⁻¹ * (D * S) by intro S; ring, ← huniq,
      show ∀ S, C * L⁻¹ * (L * S) = C * (L⁻¹ * L) * S by intro S; ring, inv_mul_cancel₀ hL.ne',
      mul_one]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [hbdef]
    have : (1 + q ^ (4 * j + 2)) ≠ 0 := by positivity
    field_simp
    ring

/-! ## Identities between Gaussian sums -/

/-- The alternating one-dimensional Gaussian sum. -/
noncomputable def thetaAlt (B t : ℝ) : ℝ := ∑' m : ℤ, (-1) ^ m * Real.exp (-B * (m - t) ^ 2)

private theorem hasSum_int_even_add_odd {f : ℤ → ℝ} {a b : ℝ}
    (he : HasSum (fun m : ℤ ↦ f (2 * m)) a) (ho : HasSum (fun m : ℤ ↦ f (2 * m + 1)) b) :
    HasSum f (a + b) := by
  have i₁ : Function.Injective (fun m : ℤ ↦ 2 * m) := fun x y h ↦ by dsimp only at h; omega
  have i₂ : Function.Injective (fun m : ℤ ↦ 2 * m + 1) := fun x y h ↦ by dsimp only at h; omega
  refine HasSum.add_isCompl (f := f) ?_ (i₁.hasSum_range_iff.mpr he) (i₂.hasSum_range_iff.mpr ho)
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    dsimp only at h
    omega
  · rw [codisjoint_iff_le_sup]
    intro m _
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩

private theorem hasSum_theta_even {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasSum (fun m : ℤ ↦ Real.exp (-B * ((2 * m : ℤ) - t) ^ 2)) (theta (4 * B) (t / 2)) := by
  refine (summable_theta (by positivity : 0 < 4 * B) (t / 2)).hasSum.congr_fun fun m ↦ ?_
  congr 1
  push_cast
  ring

private theorem hasSum_theta_odd {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasSum (fun m : ℤ ↦ Real.exp (-B * ((2 * m + 1 : ℤ) - t) ^ 2))
      (theta (4 * B) (t / 2 - 1 / 2)) := by
  refine (summable_theta (by positivity : 0 < 4 * B) (t / 2 - 1 / 2)).hasSum.congr_fun
    fun m ↦ ?_
  congr 1
  push_cast
  ring

/-- Splitting the integers into even and odd ones. -/
theorem theta_split {B : ℝ} (hB : 0 < B) (t : ℝ) :
    theta B t = theta (4 * B) (t / 2) + theta (4 * B) (t / 2 - 1 / 2) :=
  (hasSum_int_even_add_odd (f := fun m : ℤ ↦ Real.exp (-B * (m - t) ^ 2))
    (hasSum_theta_even hB t) (hasSum_theta_odd hB t)).tsum_eq

private theorem hasSum_thetaAlt {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasSum (fun m : ℤ ↦ (-1 : ℝ) ^ m * Real.exp (-B * (m - t) ^ 2))
      (theta (4 * B) (t / 2) - theta (4 * B) (t / 2 - 1 / 2)) := by
  rw [sub_eq_add_neg]
  refine hasSum_int_even_add_odd ?_ ?_
  · refine (hasSum_theta_even hB t).congr_fun fun m ↦ ?_
    rw [Even.neg_one_zpow (even_two_mul m), one_mul]
  · refine (hasSum_theta_odd hB t).neg.congr_fun fun m ↦ ?_
    rw [Odd.neg_one_zpow (odd_two_mul_add_one m), neg_one_mul]

theorem thetaAlt_split {B : ℝ} (hB : 0 < B) (t : ℝ) :
    thetaAlt B t = theta (4 * B) (t / 2) - theta (4 * B) (t / 2 - 1 / 2) :=
  (hasSum_thetaAlt hB t).tsum_eq

private theorem hasSum_theta_mul {B : ℝ} (hB : 0 < B) (x y : ℝ) :
    HasSum (fun p : ℤ × ℤ ↦ Real.exp (-B * (p.1 - x) ^ 2) * Real.exp (-B * (p.2 - y) ^ 2))
      (theta B x * theta B y) := by
  have hx := summable_theta hB x
  have hy := summable_theta hB y
  have hxy := hx.mul_of_nonneg hy (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  exact hx.hasSum.mul hy.hasSum hxy

/-- Rotating the pair of summation indices by 45 degrees. -/
theorem theta_rotation {B : ℝ} (hB : 0 < B) (x y : ℝ) :
    theta B x * theta B y + theta B (x - 1 / 2) * theta B (y - 1 / 2) =
      theta (B / 2) (x + y) * theta (B / 2) (x - y) := by
  set g : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-(B / 2) * (p.1 - (x + y)) ^ 2) *
    Real.exp (-(B / 2) * (p.2 - (x - y)) ^ 2) with hg
  set i₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + p.2, p.1 - p.2) with hi₁
  set i₂ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + p.2 + 1, p.1 - p.2) with hi₂
  have inj₁ : Function.Injective i₁ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [hi₁, Prod.mk.injEq] at h ⊢
    omega
  have inj₂ : Function.Injective i₂ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [hi₂, Prod.mk.injEq] at h ⊢
    omega
  have hc : IsCompl (Set.range i₁) (Set.range i₂) := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨c, d⟩, h⟩
      simp only [hi₁, hi₂, Prod.mk.injEq] at h
      omega
    · rw [codisjoint_iff_le_sup]
      rintro ⟨p, q⟩ -
      rcases Int.even_or_odd (p + q) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨(k, p - k), by simp only [hi₁, Prod.mk.injEq]; omega⟩
      · exact Or.inr ⟨(k, p - k - 1), by simp only [hi₂, Prod.mk.injEq]; omega⟩
  have h₁ : HasSum (g ∘ i₁) (theta B x * theta B y) := by
    refine (hasSum_theta_mul hB x y).congr_fun fun p ↦ ?_
    simp only [hg, hi₁, Function.comp_apply, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h₂ : HasSum (g ∘ i₂) (theta B (x - 1 / 2) * theta B (y - 1 / 2)) := by
    refine (hasSum_theta_mul hB (x - 1 / 2) (y - 1 / 2)).congr_fun fun p ↦ ?_
    simp only [hg, hi₂, Function.comp_apply, ← Real.exp_add]
    congr 1
    push_cast
    ring
  exact (HasSum.add_isCompl (f := g) hc (inj₁.hasSum_range_iff.mpr h₁)
    (inj₂.hasSum_range_iff.mpr h₂)).unique
    (hasSum_theta_mul (half_pos hB) (x + y) (x - y))

/-- The quartic identity for the ordinary and the alternating Gaussian sum. -/
theorem quartic_identity {B : ℝ} (hB : 0 < B) (t : ℝ) :
    theta B t ^ 4 - thetaAlt B t ^ 4 = 4 * (theta (2 * B) 0 * theta (2 * B) (1 / 2)) *
      (theta (2 * B) t * theta (2 * B) (t - 1 / 2)) := by
  have h4 : 0 < 4 * B := by positivity
  have r1 := theta_rotation h4 (t / 2) (t / 2)
  have r2 := theta_rotation h4 (t / 2) (t / 2 - 1 / 2)
  have hp : theta (4 * B) (t / 2 - 1 / 2 - 1 / 2) = theta (4 * B) (t / 2) := by
    rw [← theta_add_int (4 * B) (t / 2 - 1 / 2 - 1 / 2) 1]
    congr 1
    push_cast
    ring
  rw [show 4 * B / 2 = 2 * B by ring] at r1 r2
  rw [show t / 2 + t / 2 = t by ring, sub_self] at r1
  rw [hp, show t / 2 + (t / 2 - 1 / 2) = t - 1 / 2 by ring,
    show t / 2 - (t / 2 - 1 / 2) = 1 / 2 by ring] at r2
  rw [theta_split hB, thetaAlt_split hB]
  generalize theta (4 * B) (t / 2) = E at *
  generalize theta (4 * B) (t / 2 - 1 / 2) = O at *
  calc _ = 4 * (E * E + O * O) * (E * O + O * E) := by ring
    _ = _ := by rw [r1, r2]; ring

/-! ## The arguments at which the Gaussian sums are extremal -/

theorem cos_mem (s : ℝ) : Real.cos s ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩

theorem cos_eq_one_iff (t : ℝ) : Real.cos (2 * Real.pi * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [Real.cos_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  constructor <;> intro h
  · have := Real.pi_pos
    nlinarith
  · rw [h]
    ring

theorem cos_eq_neg_one_iff (t : ℝ) :
    Real.cos (2 * Real.pi * t) = -1 ↔ ∃ k : ℤ, t = k + 1 / 2 := by
  rw [Real.cos_eq_neg_one_iff]
  refine exists_congr fun k ↦ ?_
  constructor <;> intro h
  · have := Real.pi_pos
    nlinarith
  · rw [h]
    ring

theorem cos_eq_zero_iff (t : ℝ) :
    Real.cos (2 * Real.pi * t) = 0 ↔ ∃ k : ℤ, t = 1 / 4 + k / 2 := by
  rw [Real.cos_eq_zero_iff]
  refine exists_congr fun k ↦ ?_
  constructor <;> intro h
  · have := Real.pi_pos
    nlinarith
  · rw [h]
    ring

theorem cos_shift (t : ℝ) :
    Real.cos (2 * Real.pi * (t - 1 / 2)) = -Real.cos (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (t - 1 / 2) = 2 * Real.pi * t - Real.pi by ring, Real.cos_sub_pi]

theorem theta_pos {B : ℝ} (hB : 0 < B) (t : ℝ) : 0 < theta B t := by
  obtain ⟨F, hF, hθ⟩ := exists_profile hB
  rw [hθ]
  exact hF.pos _ (cos_mem _)

namespace Profile

variable {F : ℝ → ℝ}

theorem neg_one_le (hF : Profile F) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : F (-1) ≤ F x :=
  hF.mono.monotoneOn (by norm_num) hx hx.1

theorem le_one (hF : Profile F) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : F x ≤ F 1 :=
  hF.mono.monotoneOn hx (by norm_num) hx.2

/-- `F x F (-x)` is smallest at the endpoints. -/
theorem mul_neg_ge (hF : Profile F) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    F 1 * F (-1) ≤ F x * F (-x) ∧ (F x * F (-x) = F 1 * F (-1) → x = 1 ∨ x = -1) := by
  have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  by_cases h1 : x = 1
  · subst h1
    exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
  by_cases h2 : x = -1
  · subst h2
    rw [neg_neg]
    exact ⟨(mul_comm _ _).le, fun _ ↦ Or.inr rfl⟩
  have a : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 h1)
  have b : 0 < 1 + x := by
    have := lt_of_le_of_ne hx.1 (Ne.symm h2)
    linarith
  have := hF.spread x hx (-x) hx' 1 (by norm_num) (-1) (by norm_num) (by ring)
    (by nlinarith [mul_pos a b])
  exact ⟨this.le, fun h ↦ absurd h this.ne'⟩

end Profile

/-! ## One-variable inequalities for the checkerboard lattice -/

theorem theta_half_le {B : ℝ} (hB : 0 < B) (t : ℝ) :
    theta B (1 / 2) ≤ theta B t ∧ (theta B t = theta B (1 / 2) → ∃ k : ℤ, t = k + 1 / 2) := by
  obtain ⟨F, hF, hθ⟩ := exists_profile hB
  have hh : Real.cos (2 * Real.pi * (1 / 2)) = -1 := (cos_eq_neg_one_iff _).mpr ⟨0, by simp⟩
  rw [hθ, hθ, hh, ← cos_eq_neg_one_iff]
  exact ⟨hF.neg_one_le (cos_mem _), fun h ↦ hF.mono.injOn (cos_mem _) (by norm_num) h⟩

theorem quartic_ge {B : ℝ} (hB : 0 < B) (t : ℝ) :
    theta B (1 / 2) ^ 4 + thetaAlt B t ^ 4 ≤ theta B t ^ 4 ∧
      (theta B t ^ 4 = theta B (1 / 2) ^ 4 + thetaAlt B t ^ 4 → ∃ k : ℤ, t = k / 2) := by
  have h2 : 0 < 2 * B := by positivity
  obtain ⟨F, hF, hθ⟩ := exists_profile h2
  have hh : Real.cos (2 * Real.pi * (1 / 2)) = -1 := (cos_eq_neg_one_iff _).mpr ⟨0, by simp⟩
  have halt : thetaAlt B (1 / 2) = 0 := by
    rw [thetaAlt_split hB, sub_eq_zero, ← theta_neg]
    congr 1
    ring
  have q0 := quartic_identity hB (1 / 2)
  have q := quartic_identity hB t
  have hc : 0 < 4 * (theta (2 * B) 0 * theta (2 * B) (1 / 2)) :=
    mul_pos (by norm_num) (mul_pos (theta_pos h2 _) (theta_pos h2 _))
  rw [halt, hθ (1 / 2 - 1 / 2), hθ (1 / 2), cos_shift, hh, neg_neg] at q0
  rw [hθ t, hθ (t - 1 / 2), cos_shift] at q
  rw [hθ (1 / 2), hh] at q hc
  obtain ⟨g1, g2⟩ := hF.mul_neg_ge (cos_mem (2 * Real.pi * t))
  have g1' := mul_le_mul_of_nonneg_left g1 hc.le
  refine ⟨by linarith, fun h ↦ ?_⟩
  have h3 := mul_left_cancel₀ hc.ne' (show 4 * (theta (2 * B) 0 * F (-1)) *
    (F (Real.cos (2 * Real.pi * t)) * F (-Real.cos (2 * Real.pi * t))) =
      4 * (theta (2 * B) 0 * F (-1)) * (F 1 * F (-1)) by linarith)
  rcases g2 h3 with h4 | h4
  · obtain ⟨k, hk⟩ := (cos_eq_one_iff t).mp h4
    exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := (cos_eq_neg_one_iff t).mp h4
    exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩

theorem abs_thetaAlt_lt {B : ℝ} (hB : 0 < B) (t : ℝ) : |thetaAlt B t| < theta B t := by
  have h4 : 0 < 4 * B := by positivity
  rw [theta_split hB, thetaAlt_split hB, abs_lt]
  have := theta_pos h4 (t / 2)
  have := theta_pos h4 (t / 2 - 1 / 2)
  constructor <;> linarith

theorem abs_thetaAlt_le {B : ℝ} (hB : 0 < B) (t : ℝ) :
    |thetaAlt B t| ≤ thetaAlt B 0 ∧ (|thetaAlt B t| = thetaAlt B 0 → ∃ k : ℤ, t = k) := by
  have h4 : 0 < 4 * B := by positivity
  obtain ⟨F, hF, hθ⟩ := exists_profile h4
  have h : ∀ s, thetaAlt B s = F (Real.cos (Real.pi * s)) - F (-Real.cos (Real.pi * s)) := by
    intro s
    rw [thetaAlt_split hB, hθ, hθ, cos_shift, show 2 * Real.pi * (s / 2) = Real.pi * s by ring]
  rw [h t, h 0, mul_zero, Real.cos_zero]
  set x := Real.cos (Real.pi * t) with hx
  have hxm : x ∈ Set.Icc (-1 : ℝ) 1 := cos_mem _
  have hxm' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
  have a1 := hF.le_one hxm
  have a2 := hF.le_one hxm'
  have b1 := hF.neg_one_le hxm
  have b2 := hF.neg_one_le hxm'
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun he ↦ ?_⟩
  have hF1 : F x = F 1 ∨ F (-x) = F 1 := by
    rcases abs_choice (F x - F (-x)) with h' | h' <;> rw [h'] at he
    · left; linarith
    · right; linarith
  have hsin : Real.sin (Real.pi * t) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [← hx] at hsq
    have : x ^ 2 = 1 := by
      rcases hF1 with h' | h'
      · rw [hF.mono.injOn hxm (by norm_num) h']; norm_num
      · rw [← neg_sq, hF.mono.injOn hxm' (by norm_num) h']; norm_num
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  refine ⟨k, ?_⟩
  have := Real.pi_pos
  nlinarith

theorem thetaAlt_add_one {B : ℝ} (hB : 0 < B) (t : ℝ) : thetaAlt B (t + 1) = -thetaAlt B t := by
  rw [thetaAlt_split hB, thetaAlt_split hB, show (t + 1) / 2 - 1 / 2 = t / 2 by ring,
    show (t + 1) / 2 = t / 2 - 1 / 2 + (1 : ℤ) by push_cast; ring, theta_add_int]
  ring

theorem thetaAlt_int {B : ℝ} (hB : 0 < B) (k : ℤ) :
    thetaAlt B k = (-1) ^ k * thetaAlt B 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [thetaAlt_add_one hB, ih, zpow_add₀ (by norm_num)]
    ring
  | pred i ih =>
    have h := thetaAlt_add_one hB ((-(i : ℤ) - 1 : ℤ) : ℝ)
    rw [show (((-(i : ℤ) - 1 : ℤ) : ℝ) + 1) = ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h
    rw [← neg_eq_iff_eq_neg.mpr h, zpow_sub₀ (by norm_num)]
    ring

theorem thetaAlt_half_int {B : ℝ} (hB : 0 < B) (k : ℤ) : thetaAlt B (k + 1 / 2) = 0 := by
  rw [thetaAlt_split hB, sub_eq_zero, ← theta_neg, ← theta_add_int _ _ k]
  congr 1
  ring

theorem thetaAlt_zero_pos {B : ℝ} (hB : 0 < B) : 0 < thetaAlt B 0 := by
  obtain ⟨h1, h2⟩ := abs_thetaAlt_le hB (1 / 2)
  refine lt_of_le_of_ne ((abs_nonneg _).trans h1) fun h ↦ ?_
  have h0 : thetaAlt B (1 / 2) = 0 := by simpa using thetaAlt_half_int hB 0
  obtain ⟨k, hk⟩ := h2 (by rw [h0, abs_zero]; exact h)
  have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
  omega

/-! ## The lattices, their Gaussian sums and their deep holes -/

/-- Points of `ℝⁿ`, as coordinate vectors. -/
abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- The checkerboard lattice `D_n`: integer vectors with even coordinate sum. -/
def checkerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ m : Fin n → ℤ, Even (∑ i, m i) ∧ ∀ i, x i = m i}

/-- The dual lattice `D_n*`: the integer vectors and their translates by `(1/2, …, 1/2)`. -/
def dualCheckerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ (m : Fin n → ℤ) (b : ℝ), (b = 0 ∨ b = 1 / 2) ∧ ∀ i, x i = m i + b}

/-- The squared Euclidean distance. -/
noncomputable def distanceSquared {n : ℕ} (x y : Coordinates n) : ℝ :=
  ∑ i, (x i - y i) ^ 2

/-- The Gaussian sum `∑ exp (-a |x - z|²)` over the points `x` of `L`. -/
noncomputable def gaussianSum {n : ℕ} (L : Set (Coordinates n)) (a : ℝ)
    (z : Coordinates n) : ℝ :=
  ∑' x : L, Real.exp (-a * distanceSquared x.val z)

/-- The squared distance from `z` to `L`. -/
noncomputable def distanceToLatticeSquared {n : ℕ} (L : Set (Coordinates n))
    (z : Coordinates n) : ℝ :=
  sInf (Set.range (fun x : L => distanceSquared x.val z))

/-- `z` is a global minimizer of the Gaussian sum of `L` at scale `a`. -/
def ColdSpot {n : ℕ} (L : Set (Coordinates n)) (a : ℝ) (z : Coordinates n) : Prop :=
  ∀ x, gaussianSum L a z ≤ gaussianSum L a x

/-- `z` is at maximal distance from `L`. -/
def DeepHole {n : ℕ} (L : Set (Coordinates n)) (z : Coordinates n) : Prop :=
  ∀ x, distanceToLatticeSquared L x ≤ distanceToLatticeSquared L z

/-- `dualCheckerboard n` is the dual lattice of `checkerboard n`: it consists of the points whose
inner products with all points of `checkerboard n` are integers. -/
theorem mem_dualCheckerboard_iff {n : ℕ} (x : Coordinates n) :
    x ∈ dualCheckerboard n ↔ ∀ y ∈ checkerboard n, ∃ k : ℤ, ∑ i, x i * y i = k := by
  constructor
  · rintro ⟨m, b, hb, hx⟩ y ⟨l, ⟨s, hs⟩, hy⟩
    have h : ∑ i, x i * y i = ((∑ i, m i * l i : ℤ) : ℝ) + b * ((∑ i, l i : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, hy i]; ring
    rcases hb with rfl | rfl
    · exact ⟨∑ i, m i * l i, by rw [h]; ring⟩
    · exact ⟨∑ i, m i * l i + s, by rw [h, hs]; push_cast; ring⟩
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ ↦ 0, 0, Or.inl rfl, fun i ↦ i.elim0⟩
    let o : Fin n := ⟨0, hn⟩
    have hdiff : ∀ i, ∃ k : ℤ, x i - x o = k := by
      intro i
      obtain ⟨k, hk⟩ := h (fun j ↦ ((Pi.single i 1 - Pi.single o 1 : Fin n → ℤ) j : ℝ))
        ⟨_, by simp [Finset.sum_sub_distrib], fun _ ↦ rfl⟩
      refine ⟨k, hk ▸ ?_⟩
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    obtain ⟨k, hk⟩ := h (fun j ↦ ((Pi.single o 2 : Fin n → ℤ) j : ℝ))
      ⟨_, by simp, fun _ ↦ rfl⟩
    have hk' : x o * 2 = k := by
      rw [← hk]
      simp [Pi.single_apply]
    choose d hd using hdiff
    rcases Int.even_or_odd' k with ⟨s, rfl | rfl⟩
    · refine ⟨fun i ↦ d i + s, 0, Or.inl rfl, fun i ↦ ?_⟩
      have := hd i
      push_cast at hk' ⊢
      linarith
    · refine ⟨fun i ↦ d i + s, 1 / 2, Or.inr rfl, fun i ↦ ?_⟩
      have := hd i
      push_cast at hk' ⊢
      linarith

/-! ## Gaussian sums over the two lattices as products -/

/-- A sum over tuples of a product is the product of the sums. The proof is that of the private
lemma `GawronUlasPartitionSigns.summable_fin_prod` of this package. -/
private theorem hasSum_fin_prod {n : ℕ} (f : Fin n → ℤ → ℝ) (h : ∀ i, Summable (fun a ↦ ‖f i a‖)) :
    Summable (fun a : Fin n → ℤ ↦ ‖∏ i, f i (a i)‖) ∧
      (∑' a : Fin n → ℤ, ∏ i, f i (a i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℤ) := ⟨⟨Fin.elim0⟩, fun _ ↦ funext fun i ↦ i.elim0⟩
    have : Fintype (Fin 0 → ℤ) := Fintype.ofFinite _
    refine ⟨?_, by simp⟩
    simpa using (hasSum_fintype (fun _ : Fin 0 → ℤ ↦ (1 : ℝ))).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)
    have htail := ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)
    constructor
    · rw [← e.summable_iff]
      simpa [e, Function.comp_def, Fin.prod_univ_succ] using (h 0).mul_norm htail.1
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← htail.2,
        tsum_mul_tsum_of_summable_norm (h 0) htail.1]
      exact tsum_congr fun a ↦ by simp [e, Fin.prod_univ_succ]

private theorem exp_distanceSquared {n : ℕ} (a : ℝ) (x z : Coordinates n) :
    Real.exp (-a * distanceSquared x z) = ∏ i, Real.exp (-a * (x i - z i) ^ 2) := by
  rw [distanceSquared, Finset.mul_sum, Real.exp_sum]

private theorem hasSum_prod_theta {n : ℕ} {a : ℝ} (ha : 0 < a) (z : Coordinates n) :
    HasSum (fun m : Fin n → ℤ ↦ ∏ i, Real.exp (-a * (m i - z i) ^ 2)) (∏ i, theta a (z i)) := by
  have h := hasSum_fin_prod (fun i (m : ℤ) ↦ Real.exp (-a * (m - z i) ^ 2))
    (fun i ↦ (summable_theta ha (z i)).norm)
  have h' := h.1.of_norm.hasSum
  rwa [h.2] at h'

private theorem hasSum_prod_thetaAlt {n : ℕ} {a : ℝ} (ha : 0 < a) (z : Coordinates n) :
    HasSum (fun m : Fin n → ℤ ↦ (-1) ^ (∑ i, m i) * ∏ i, Real.exp (-a * (m i - z i) ^ 2))
      (∏ i, thetaAlt a (z i)) := by
  have h := hasSum_fin_prod (fun i (m : ℤ) ↦ (-1) ^ m * Real.exp (-a * (m - z i) ^ 2))
    (fun i ↦ by simpa [abs_zpow] using summable_theta ha (z i))
  have h' := h.1.of_norm.hasSum
  rw [h.2] at h'
  refine h'.congr_fun fun m ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
      zpow_add₀ (by norm_num), ih]

theorem gaussianSum_dualCheckerboard {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    gaussianSum (dualCheckerboard n) a z =
      ∏ i, theta a (z i) + ∏ i, theta a (z i - 1 / 2) := by
  set g : Coordinates n → ℝ := fun x ↦ Real.exp (-a * distanceSquared x z) with hg
  set e₀ : (Fin n → ℤ) → Coordinates n := fun m i ↦ m i with he₀
  set e₁ : (Fin n → ℤ) → Coordinates n := fun m i ↦ m i + 1 / 2 with he₁
  have i₀ : Function.Injective e₀ := fun x y h ↦ funext fun i ↦ by
    simpa [he₀] using congrFun h i
  have i₁ : Function.Injective e₁ := fun x y h ↦ funext fun i ↦ by
    simpa [he₁] using congrFun h i
  have hL : dualCheckerboard n = Set.range e₀ ∪ Set.range e₁ := by
    ext x
    constructor
    · rintro ⟨m, b, rfl | rfl, h⟩
      · exact Or.inl ⟨m, funext fun i ↦ by simp [he₀, h i]⟩
      · exact Or.inr ⟨m, funext fun i ↦ by simp [he₁, h i]⟩
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact ⟨m, 0, Or.inl rfl, fun i ↦ by simp [he₀]⟩
      · exact ⟨m, 1 / 2, Or.inr rfl, fun i ↦ rfl⟩
  have hd : Disjoint (Set.range e₀) (Set.range e₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨k, h⟩
    have h' : (k ⟨0, hn⟩ : ℝ) + 1 / 2 = m ⟨0, hn⟩ := congrFun h ⟨0, hn⟩
    have : (2 * k ⟨0, hn⟩ + 1 : ℤ) = 2 * m ⟨0, hn⟩ := by
      exact_mod_cast (by linarith : (2 * k ⟨0, hn⟩ + 1 : ℝ) = 2 * m ⟨0, hn⟩)
    omega
  have h₀ : HasSum (g ∘ e₀) (∏ i, theta a (z i)) :=
    (hasSum_prod_theta ha z).congr_fun fun m ↦ exp_distanceSquared a (e₀ m) z
  have h₁ : HasSum (g ∘ e₁) (∏ i, theta a (z i - 1 / 2)) := by
    refine (hasSum_prod_theta ha (fun i ↦ z i - 1 / 2)).congr_fun fun m ↦ ?_
    refine (exp_distanceSquared a (e₁ m) z).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    simp only [he₁]
    congr 2
    ring
  have h := HasSum.add_disjoint (f := g) hd (i₀.hasSum_range_iff.mpr h₀)
    (i₁.hasSum_range_iff.mpr h₁)
  rw [← hL] at h
  exact h.tsum_eq

theorem gaussianSum_checkerboard {n : ℕ} {a : ℝ} (ha : 0 < a) (z : Coordinates n) :
    gaussianSum (checkerboard n) a z =
      (∏ i, theta a (z i) + ∏ i, thetaAlt a (z i)) / 2 := by
  classical
  set g : Coordinates n → ℝ := fun x ↦ Real.exp (-a * distanceSquared x z) with hg
  set e : {m : Fin n → ℤ | Even (∑ i, m i)} → Coordinates n := fun m i ↦ m.val i with he
  have hi : Function.Injective e := fun x y h ↦ Subtype.ext <| funext fun i ↦ by
    simpa [he] using congrFun h i
  have hL : checkerboard n = Set.range e := by
    ext x
    constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨⟨m, hm⟩, funext fun i ↦ (h i).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m.val, m.property, fun i ↦ rfl⟩
  have h := ((hasSum_prod_theta ha z).add (hasSum_prod_thetaAlt ha z)).div_const 2
  have h' : HasSum (g ∘ e) ((∏ i, theta a (z i) + ∏ i, thetaAlt a (z i)) / 2) := by
    have hs : HasSum (({m : Fin n → ℤ | Even (∑ i, m i)}).indicator
        (fun m ↦ ∏ i, Real.exp (-a * (m i - z i) ^ 2)))
        ((∏ i, theta a (z i) + ∏ i, thetaAlt a (z i)) / 2) := by
      refine h.congr_fun fun m ↦ ?_
      by_cases hm : Even (∑ i, m i)
      · rw [Set.indicator_of_mem (show m ∈ {m : Fin n → ℤ | Even (∑ i, m i)} from hm),
          hm.neg_one_zpow]
        ring
      · rw [Set.indicator_of_notMem (show m ∉ {m : Fin n → ℤ | Even (∑ i, m i)} from hm),
          (Int.not_even_iff_odd.mp hm).neg_one_zpow]
        ring
    refine (hasSum_subtype_iff_indicator.mpr hs).congr_fun fun m ↦ ?_
    exact exp_distanceSquared a (e m) z
  have h'' := hi.hasSum_range_iff.mpr h'
  rw [← hL] at h''
  exact h''.tsum_eq

/-! ## Gaussian minimizers of the checkerboard lattice -/

/-- The explicit list for `D_n`, `n ≥ 3`: integer points with odd coordinate sum when `n ≤ 4`, and
points with all coordinates in `1/2 + ℤ` when `n ≥ 4`. -/
def CheckerboardHole (n : ℕ) (z : Coordinates n) : Prop :=
  (n ≤ 4 ∧ ∃ m : Fin n → ℤ, Odd (∑ i, m i) ∧ ∀ i, z i = m i) ∨
    (4 ≤ n ∧ ∀ i, ∃ k : ℤ, z i = k + 1 / 2)

theorem exists_checkerboardHole (n : ℕ) (hn : 0 < n) : ∃ z, CheckerboardHole n z := by
  by_cases h : 4 ≤ n
  · exact ⟨fun _ ↦ 1 / 2, Or.inr ⟨h, fun _ ↦ ⟨0, by simp⟩⟩⟩
  · refine ⟨fun i ↦ ((Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) i : ℝ),
      Or.inl ⟨by omega, _, ?_, fun i ↦ rfl⟩⟩
    rw [Finset.sum_pi_single']
    simp

/-- Four factors with `h⁴ + β⁴ ≤ α⁴`: two applications of the Cauchy-Schwarz inequality. -/
private theorem four_product {h : ℝ} (hh : 0 < h) (α β : Fin 4 → ℝ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 ≤ β i) (hq : ∀ i, h ^ 4 + β i ^ 4 ≤ α i ^ 4) :
    h ^ 4 + ∏ i, β i ≤ ∏ i, α i ∧
      (∏ i, α i = h ^ 4 + ∏ i, β i → ∀ i, α i ^ 4 = h ^ 4 + β i ^ 4) := by
  have hpos : ∀ i, 0 < h ^ 4 + β i ^ 4 := fun i ↦ by have := hβ i; positivity
  have cs : ∀ u v : ℝ, (h ^ 4 + u * v) ^ 2 ≤ (h ^ 4 + u ^ 2) * (h ^ 4 + v ^ 2) := by
    intro u v
    have : 0 ≤ h ^ 4 * (u - v) ^ 2 := by positivity
    nlinarith
  have hbase : (h ^ 4 + ∏ i, β i) ^ 4 ≤ ∏ i, (h ^ 4 + β i ^ 4) := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have b0 := hβ 0
    have b1 := hβ 1
    have b2 := hβ 2
    have b3 := hβ 3
    have c1 := cs (β 0 ^ 2) (β 1 ^ 2)
    have c2 := cs (β 2 ^ 2) (β 3 ^ 2)
    have c3 := cs (β 0 * β 1) (β 2 * β 3)
    calc (h ^ 4 + β 0 * β 1 * β 2 * β 3) ^ 4
        = ((h ^ 4 + β 0 * β 1 * (β 2 * β 3)) ^ 2) ^ 2 := by ring
      _ ≤ ((h ^ 4 + (β 0 * β 1) ^ 2) * (h ^ 4 + (β 2 * β 3) ^ 2)) ^ 2 := by gcongr
      _ = (h ^ 4 + β 0 ^ 2 * β 1 ^ 2) ^ 2 * (h ^ 4 + β 2 ^ 2 * β 3 ^ 2) ^ 2 := by ring
      _ ≤ (h ^ 4 + (β 0 ^ 2) ^ 2) * (h ^ 4 + (β 1 ^ 2) ^ 2) *
          ((h ^ 4 + (β 2 ^ 2) ^ 2) * (h ^ 4 + (β 3 ^ 2) ^ 2)) := by gcongr
      _ = _ := by ring
  have hprod : ∏ i, (h ^ 4 + β i ^ 4) ≤ (∏ i, α i) ^ 4 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun i _ ↦ (hpos i).le) fun i _ ↦ hq i
  refine ⟨le_of_pow_le_pow_left₀ (by norm_num) (Finset.prod_nonneg fun i _ ↦ (hα i).le)
    (hbase.trans hprod), fun he ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  have : ∏ i, (h ^ 4 + β i ^ 4) < ∏ i, α i ^ 4 :=
    Finset.prod_lt_prod (fun i _ ↦ hpos i) (fun i _ ↦ hq i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hq i) (Ne.symm hi)⟩
  rw [Finset.prod_pow, he] at this
  exact absurd hbase (not_le.mpr this)

/-- The same bound for at least four factors, when also `h ≤ α` and `β ≤ α`. -/
private theorem many_product {h : ℝ} (hh : 0 < h) (n : ℕ) (hn : 4 ≤ n) (α β : Fin n → ℝ)
    (hα : ∀ i, h ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hαβ : ∀ i, β i ≤ α i)
    (hq : ∀ i, h ^ 4 + β i ^ 4 ≤ α i ^ 4) : h ^ n + ∏ i, β i ≤ ∏ i, α i := by
  induction n, hn using Nat.le_induction with
  | base => exact (four_product hh α β (fun i ↦ hh.trans_le (hα i)) hβ hq).1
  | succ n hn ih =>
    have := ih (fun i ↦ α i.succ) (fun i ↦ β i.succ) (fun i ↦ hα _) (fun i ↦ hβ _)
      (fun i ↦ hαβ _) (fun i ↦ hq _)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hp : 0 ≤ ∏ i : Fin n, β i.succ := Finset.prod_nonneg fun i _ ↦ hβ _
    calc _ = h * h ^ n + β 0 * ∏ i : Fin n, β i.succ := by ring
      _ ≤ α 0 * h ^ n + α 0 * ∏ i : Fin n, β i.succ := by
          have := hα 0
          have := hαβ 0
          gcongr
      _ = α 0 * (h ^ n + ∏ i : Fin n, β i.succ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hh.le.trans (hα 0))

private theorem prod_thetaAlt_int {n : ℕ} {a : ℝ} (ha : 0 < a) (m : Fin n → ℤ) :
    ∏ i, thetaAlt a (m i) = (-1) ^ (∑ i, m i) * thetaAlt a 0 ^ n := by
  simp_rw [thetaAlt_int ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
      zpow_add₀ (by norm_num), ih]

private theorem theta_int (a : ℝ) (k : ℤ) : theta a k = theta a 0 := by
  simpa using theta_add_int a 0 k

private theorem theta_half_int (a : ℝ) (k : ℤ) : theta a (k + 1 / 2) = theta a (1 / 2) := by
  rw [add_comm, theta_add_int]

private theorem quartic_zero {a : ℝ} (ha : 0 < a) :
    theta a 0 ^ 4 = theta a (1 / 2) ^ 4 + thetaAlt a 0 ^ 4 := by
  have h2 := quartic_identity ha (1 / 2)
  have h0 := quartic_identity ha 0
  have hz : thetaAlt a (1 / 2) = 0 := by simpa using thetaAlt_half_int ha 0
  rw [hz, sub_self] at h2
  rw [zero_sub, theta_neg] at h0
  linarith

/-- An integer point at which the alternating product is negative has odd coordinate sum. -/
private theorem odd_of_prod_neg {n : ℕ} {a : ℝ} (ha : 0 < a) {z : Coordinates n}
    (hz : ∀ i, ∃ k : ℤ, z i = k) (hneg : ∏ i, thetaAlt a (z i) < 0) :
    ∃ m : Fin n → ℤ, Odd (∑ i, m i) ∧ ∀ i, z i = m i := by
  choose m hm using hz
  refine ⟨m, ?_, hm⟩
  by_contra ho
  simp_rw [hm] at hneg
  rw [prod_thetaAlt_int ha, (Int.not_odd_iff_even.mp ho).neg_one_zpow, one_mul] at hneg
  exact absurd hneg (not_lt.mpr (pow_pos (thetaAlt_zero_pos ha) n).le)

private theorem checkerboard_ge_five {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    theta a (1 / 2) ^ n ≤ ∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) ∧
      (∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) = theta a (1 / 2) ^ n ↔
        CheckerboardHole n z) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hh := theta_pos ha (1 / 2)
  have hq : ∀ t, theta a (1 / 2) ^ 4 + |thetaAlt a t| ^ 4 ≤ theta a t ^ 4 := fun t ↦ by
    rw [Even.pow_abs (by decide)]
    exact (quartic_ge ha t).1
  have hab : ∀ i, |thetaAlt a (z i)| ≤ theta a (z i) := fun i ↦ (abs_thetaAlt_lt ha _).le
  have habs : -∏ i, |thetaAlt a (z i)| ≤ ∏ i, thetaAlt a (z i) := by
    rw [← Finset.abs_prod]
    exact neg_abs_le _
  have hle := many_product hh (n + 1) (by omega) (fun i ↦ theta a (z i))
    (fun i ↦ |thetaAlt a (z i)|) (fun i ↦ (theta_half_le ha _).1) (fun i ↦ abs_nonneg _) hab
    (fun i ↦ hq _)
  refine ⟨by linarith, fun he ↦ Or.inr ⟨by omega, fun i ↦ (theta_half_le ha (z i)).2 ?_⟩, ?_⟩
  · have hrest := many_product hh n (by omega) (fun j ↦ theta a (z (i.succAbove j)))
      (fun j ↦ |thetaAlt a (z (i.succAbove j))|) (fun i ↦ (theta_half_le ha _).1)
      (fun i ↦ abs_nonneg _) (fun j ↦ hab _) (fun i ↦ hq _)
    have h1 : ∏ i, theta a (z i) ≤ theta a (1 / 2) ^ (n + 1) + ∏ i, |thetaAlt a (z i)| := by
      linarith
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i] at h1
    set R := ∏ j, |thetaAlt a (z (i.succAbove j))| with hR
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun j _ ↦ abs_nonneg _
    have ht := theta_pos ha (z i)
    have h2 := mul_le_mul_of_nonneg_left hrest ht.le
    have h3 : |thetaAlt a (z i)| * R ≤ theta a (z i) * R :=
      mul_le_mul_of_nonneg_right (hab i) hR0
    have h4 : theta a (z i) * theta a (1 / 2) ^ n ≤ theta a (1 / 2) * theta a (1 / 2) ^ n := by
      rw [pow_succ] at h1
      linarith
    exact le_antisymm (le_of_mul_le_mul_right h4 (pow_pos hh n)) (theta_half_le ha _).1
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · choose k hk using h
      simp_rw [hk, theta_half_int, thetaAlt_half_int ha]
      simp

private theorem checkerboard_four {a : ℝ} (ha : 0 < a) (z : Coordinates 4) :
    theta a (1 / 2) ^ 4 ≤ ∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) ∧
      (∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) = theta a (1 / 2) ^ 4 ↔
        CheckerboardHole 4 z) := by
  have hh := theta_pos ha (1 / 2)
  have hb0 := thetaAlt_zero_pos ha
  have h04 := quartic_zero ha
  obtain ⟨hle, heq⟩ := four_product hh (fun i ↦ theta a (z i)) (fun i ↦ |thetaAlt a (z i)|)
    (fun i ↦ theta_pos ha _) (fun i ↦ abs_nonneg _) (fun i ↦ by
      rw [Even.pow_abs (by decide)]
      exact (quartic_ge ha _).1)
  have habs : -∏ i, |thetaAlt a (z i)| ≤ ∏ i, thetaAlt a (z i) := by
    rw [← Finset.abs_prod]
    exact neg_abs_le _
  refine ⟨by linarith, fun he ↦ ?_, ?_⟩
  · have hz : ∀ i, ∃ k : ℤ, z i = k / 2 := fun i ↦ (quartic_ge ha (z i)).2 (by
      have := heq (by linarith) i
      rwa [Even.pow_abs (by decide)] at this)
    have hz' : ∀ i, (∃ k : ℤ, z i = k) ∨ ∃ k : ℤ, z i = k + 1 / 2 := by
      intro i
      obtain ⟨k, hk⟩ := hz i
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, by rw [hk]; push_cast; ring⟩
      · exact Or.inr ⟨j, by rw [hk]; push_cast; ring⟩
    by_cases hall : ∀ i, ∃ k : ℤ, z i = k
    · refine Or.inl ⟨le_rfl, odd_of_prod_neg ha hall ?_⟩
      have : ∏ i, theta a (z i) = theta a 0 ^ 4 := by
        choose k hk using hall
        simp [hk, theta_int]
      rw [this] at he
      have := pow_pos hb0 4
      linarith
    · refine Or.inr ⟨le_rfl, fun i ↦ ?_⟩
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨k, hk⟩ := (hz' j).resolve_left (by push Not; exact hj)
      have h0 : ∏ i, thetaAlt a (z i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hk, thetaAlt_half_int ha])
      by_contra hi
      have hlt : ∏ _i : Fin 4, theta a (1 / 2) < ∏ i, theta a (z i) :=
        Finset.prod_lt_prod (fun _ _ ↦ hh) (fun i _ ↦ (theta_half_le ha _).1)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (theta_half_le ha _).1
            fun h ↦ hi ((theta_half_le ha _).2 h.symm)⟩
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlt
      linarith
  · rintro (⟨-, m, hm, hz⟩ | ⟨-, h⟩)
    · simp_rw [hz, theta_int]
      rw [prod_thetaAlt_int ha, hm.neg_one_zpow]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      linarith
    · choose k hk using h
      simp_rw [hk, theta_half_int, thetaAlt_half_int ha]
      simp

private theorem checkerboard_three {a : ℝ} (ha : 0 < a) (z : Coordinates 3) :
    theta a 0 ^ 3 - thetaAlt a 0 ^ 3 ≤ ∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) ∧
      (∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) = theta a 0 ^ 3 - thetaAlt a 0 ^ 3 ↔
        CheckerboardHole 3 z) := by
  have hh := theta_pos ha (1 / 2)
  have ha0 := theta_pos ha 0
  have hb0 := thetaAlt_zero_pos ha
  have h04 := quartic_zero ha
  have hba : thetaAlt a 0 < theta a 0 := (le_abs_self _).trans_lt (abs_thetaAlt_lt ha 0)
  have hle := (four_product hh (Fin.cons (theta a 0) fun i ↦ theta a (z i))
    (Fin.cons (thetaAlt a 0) fun i ↦ |thetaAlt a (z i)|)
    (Fin.cases ha0 fun i ↦ theta_pos ha _) (Fin.cases hb0.le fun i ↦ abs_nonneg _)
    (Fin.cases h04.ge fun i ↦ by
      simp only [Fin.cons_succ]
      rw [Even.pow_abs (by decide)]
      exact (quartic_ge ha _).1)).1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := 3)] at hle
  simp only [Fin.cons_zero, Fin.cons_succ] at hle
  have habs : -∏ i, |thetaAlt a (z i)| ≤ ∏ i, thetaAlt a (z i) := by
    rw [← Finset.abs_prod]
    exact neg_abs_le _
  have hβ : ∏ i, |thetaAlt a (z i)| ≤ thetaAlt a 0 ^ 3 := by
    have := Finset.prod_le_prod (s := Finset.univ) (fun i _ ↦ abs_nonneg (thetaAlt a (z i)))
      fun i _ ↦ (abs_thetaAlt_le ha (z i)).1
    simpa using this
  set β := ∏ i, |thetaAlt a (z i)|
  set A := ∏ i, theta a (z i)
  have hgap : (theta a 0 - thetaAlt a 0) * (thetaAlt a 0 ^ 3 - β) ≤
      theta a 0 * (A - β - (theta a 0 ^ 3 - thetaAlt a 0 ^ 3)) := by
    linear_combination hle + h04
  have hd : 0 < theta a 0 - thetaAlt a 0 := sub_pos.mpr hba
  have hmain : theta a 0 ^ 3 - thetaAlt a 0 ^ 3 ≤ A - β := by
    have h1 : 0 ≤ theta a 0 * (A - β - (theta a 0 ^ 3 - thetaAlt a 0 ^ 3)) :=
      (mul_nonneg hd.le (sub_nonneg.mpr hβ)).trans hgap
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 ha0)
  refine ⟨by linarith, fun he ↦ Or.inl ⟨by norm_num, ?_⟩, ?_⟩
  · have h1 : A - β - (theta a 0 ^ 3 - thetaAlt a 0 ^ 3) = 0 := by linarith
    rw [h1, mul_zero] at hgap
    have hβ' : β = thetaAlt a 0 ^ 3 := le_antisymm hβ
      (by linarith [nonpos_of_mul_nonpos_right hgap hd])
    refine odd_of_prod_neg ha (fun i ↦ (abs_thetaAlt_le ha (z i)).2 ?_) ?_
    · by_contra hne
      have hpos : ∀ j, 0 < |thetaAlt a (z j)| := by
        intro j
        refine lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ ?_
        have : β = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
        rw [hβ'] at this
        exact (pow_pos hb0 3).ne' this
      have := Finset.prod_lt_prod (fun j _ ↦ hpos j)
        (fun j _ ↦ (abs_thetaAlt_le ha (z j)).1)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (abs_thetaAlt_le ha (z i)).1 hne⟩
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this.ne hβ'
    · have := pow_pos hb0 3
      linarith
  · rintro (⟨-, m, hm, hz⟩ | ⟨h, -⟩)
    · simp only [A, hz, theta_int]
      rw [prod_thetaAlt_int ha, hm.neg_one_zpow]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · omega

/-- If `G ≥ v` with equality exactly on a nonempty set, that set is the set of minimizers. -/
private theorem minimizer_iff {X : Type*} {G : X → ℝ} {H : X → Prop} {v : ℝ}
    (hG : ∀ z, v ≤ G z ∧ (G z = v ↔ H z)) (hne : ∃ z, H z) (z : X) :
    (∀ x, G z ≤ G x) ↔ H z := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hne
    exact (hG z).2.mp (le_antisymm ((h w).trans ((hG w).2.mpr hw).le) (hG z).1)
  · intro h x
    exact ((hG z).2.mpr h).le.trans (hG x).1

/-- The Gaussian minimizers of `D_n`, for `n ≥ 3` and every scale. -/
theorem coldSpot_checkerboard_iff {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) (z : Coordinates n) :
    ColdSpot (checkerboard n) a z ↔ CheckerboardHole n z := by
  obtain ⟨v, hv⟩ : ∃ v, ∀ z : Coordinates n,
      v ≤ ∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) ∧
        (∏ i, theta a (z i) + ∏ i, thetaAlt a (z i) = v ↔ CheckerboardHole n z) := by
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
    · exact ⟨_, checkerboard_three ha⟩
    · exact ⟨_, checkerboard_four ha⟩
    · exact ⟨_, checkerboard_ge_five h5 ha⟩
  rw [← minimizer_iff hv (exists_checkerboardHole n (by omega)) z]
  simp only [ColdSpot, gaussianSum_checkerboard ha]
  exact forall_congr' fun x ↦ div_le_div_iff_of_pos_right two_pos

/-! ## Gaussian minimizers of the dual checkerboard lattice -/

/-- The common pattern of the minimizers and deep holes of `D_n*` in terms of a coordinate `v i` in
`[-1, 1]` that is `±1` at integers and half-odd numbers and `0` at quarter points. -/
private def Balanced {n : ℕ} (v : Fin n → ℝ) : Prop :=
  {i | v i = 1}.ncard = n / 2 ∧ {i | v i = -1}.ncard = n / 2 ∧ {i | v i = 0}.ncard = n % 2

/-- The explicit list for `D_n*`: equally many integer and half-odd coordinates, and for odd `n`
one more coordinate in `1/4 + (1/2)ℤ`. -/
def DualCheckerboardHole (n : ℕ) (z : Coordinates n) : Prop :=
  {i | ∃ k : ℤ, z i = k}.ncard = n / 2 ∧ {i | ∃ k : ℤ, z i = k + 1 / 2}.ncard = n / 2 ∧
    {i | ∃ k : ℤ, z i = 1 / 4 + k / 2}.ncard = n % 2

private theorem ncard_eq_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {i | p i}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  simp

private theorem ncard_interval {n a b : ℕ} (hb : b ≤ n) :
    {i : Fin n | a ≤ i.val ∧ i.val < b}.ncard = b - a := by
  rw [ncard_eq_card, ← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hk
    exact ⟨⟨k, by omega⟩, hk, rfl⟩

theorem exists_dualCheckerboardHole (n : ℕ) : ∃ z, DualCheckerboardHole n z := by
  refine ⟨fun i ↦ if i.val < n / 2 then 0 else if i.val < 2 * (n / 2) then 1 / 2 else 1 / 4,
    ?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((ncard_interval (a := 0) (by omega : n / 2 ≤ n)).trans (by omega))
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, zero_le, true_and]
    split_ifs with h1 h2
    · exact iff_of_true ⟨0, by simp⟩ (by omega)
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * k)
      omega
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (1 : ℤ) = 4 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * k)
      omega
  · refine Eq.trans ?_ ((ncard_interval (a := n / 2) (by omega : 2 * (n / 2) ≤ n)).trans
      (by omega))
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (0 : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (0 : ℝ) = 2 * k + 1)
      omega
    · exact iff_of_true ⟨0, by simp⟩ (by omega)
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (1 : ℤ) = 4 * k + 2 := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * k + 2)
      omega
  · refine Eq.trans ?_ ((ncard_interval (a := 2 * (n / 2)) (le_refl n)).trans (by omega))
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, i.isLt, and_true]
    split_ifs with h1 h2
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (0 : ℤ) = 1 + 2 * k := by exact_mod_cast (by linarith : (0 : ℝ) = 1 + 2 * k)
      omega
    · refine iff_of_false (not_exists.mpr fun k hk ↦ ?_) (by omega)
      have : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * k)
      omega
    · exact iff_of_true ⟨0, by simp⟩ (by omega)

/-- If all entries indexed by `S` are `±1`, the entries `1` and the entries `-1` exhaust `S`. -/
private theorem card_signs {ι : Type*} (S : Finset ι) {v : ι → ℝ}
    (hv : ∀ i ∈ S, v i = 1 ∨ v i = -1) :
    (S.filter fun i ↦ v i = 1).card + (S.filter fun i ↦ v i = -1).card = S.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i ↦ v i = 1)]
  congr 2
  refine Finset.filter_congr fun i hi ↦ ?_
  rcases hv i hi with h | h <;> rw [h] <;> norm_num

private theorem prod_signs {ι : Type*} (S : Finset ι) {v : ι → ℝ}
    (hv : ∀ i ∈ S, v i = 1 ∨ v i = -1) (F : ℝ → ℝ) :
    ∏ i ∈ S, F (v i) =
      F 1 ^ (S.filter fun i ↦ v i = 1).card * F (-1) ^ (S.filter fun i ↦ v i = -1).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ v i = 1)]
  have h : (S.filter fun i ↦ ¬v i = 1) = S.filter fun i ↦ v i = -1 := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rcases hv i hi with h | h <;> rw [h] <;> norm_num
  rw [h]
  congr 1
  · exact Finset.prod_eq_pow_card fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  · exact Finset.prod_eq_pow_card fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private theorem prod_neg_signs {ι : Type*} (S : Finset ι) {v : ι → ℝ}
    (hv : ∀ i ∈ S, v i = 1 ∨ v i = -1) (F : ℝ → ℝ) :
    ∏ i ∈ S, F (-v i) =
      F (-1) ^ (S.filter fun i ↦ v i = 1).card * F 1 ^ (S.filter fun i ↦ v i = -1).card := by
  simpa using prod_signs S hv (fun x ↦ F (-x))

private theorem neg_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : -x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Even length: the sum of the two products is smallest exactly at the balanced vectors. -/
private theorem dual_even {F : ℝ → ℝ} (hF : Profile F) (h : ℕ) (v : Fin (2 * h) → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) :
    2 * (F 1 * F (-1)) ^ h ≤ ∏ i, F (v i) + ∏ i, F (-v i) ∧
      (∏ i, F (v i) + ∏ i, F (-v i) = 2 * (F 1 * F (-1)) ^ h ↔ Balanced v) := by
  have hp1 : 0 < F 1 := hF.pos 1 (by norm_num)
  have hq1 : 0 < F (-1) := hF.pos (-1) (by norm_num)
  have hlt : F (-1) < F 1 := hF.mono (by norm_num) (by norm_num) (by norm_num)
  set c := F 1 * F (-1) with hc
  have hc0 : 0 < c := mul_pos hp1 hq1
  set P := ∏ i, F (v i) with hP
  set R := ∏ i, F (-v i) with hR
  have hP0 : 0 < P := Finset.prod_pos fun i _ ↦ hF.pos _ (hv i)
  have hR0 : 0 < R := Finset.prod_pos fun i _ ↦ hF.pos _ (neg_mem (hv i))
  have hPR : P * R = ∏ i, F (v i) * F (-v i) := Finset.prod_mul_distrib.symm
  have hconst : ∏ _i : Fin (2 * h), c = (c ^ h) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hge : (c ^ h) ^ 2 ≤ P * R := by
    rw [hPR, ← hconst]
    exact Finset.prod_le_prod (fun _ _ ↦ hc0.le) fun i _ ↦ (hF.mul_neg_ge (hv i)).1
  have hch : 0 < c ^ h := pow_pos hc0 h
  refine ⟨?_, fun he ↦ ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (P - R)]
  · have hsq : (P + R) ^ 2 = 4 * (c ^ h) ^ 2 := by rw [he]; ring
    have hPReq : P = R := by
      have : (P - R) ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
    have hprod : P * R = (c ^ h) ^ 2 := by rw [← hPReq] at hsq ⊢; nlinarith
    have hsign : ∀ i ∈ Finset.univ, v i = 1 ∨ v i = -1 := by
      intro i _
      by_contra hne
      have := Finset.prod_lt_prod (s := Finset.univ) (fun _ _ ↦ hc0)
        (fun i _ ↦ (hF.mul_neg_ge (hv i)).1) ⟨i, Finset.mem_univ i,
          lt_of_le_of_ne (hF.mul_neg_ge (hv i)).1 fun h ↦ hne ((hF.mul_neg_ge (hv i)).2 h.symm)⟩
      rw [hconst, ← hPR, hprod] at this
      exact lt_irrefl _ this
    have hcard := card_signs Finset.univ hsign
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [hP, hR, prod_signs _ hsign, prod_neg_signs _ hsign] at hPReq
    set k := (Finset.univ.filter fun i ↦ v i = 1).card with hk
    set l := (Finset.univ.filter fun i ↦ v i = -1).card with hl
    have key : ∀ s d : ℕ, 0 < d → F (-1) ^ (s + d) * F 1 ^ s < F 1 ^ (s + d) * F (-1) ^ s := by
      intro s d hd
      have h1 := pow_lt_pow_left₀ hlt hq1.le hd.ne'
      have h2 := mul_lt_mul_of_pos_left h1 (mul_pos (pow_pos hp1 s) (pow_pos hq1 s))
      rw [pow_add, pow_add]
      linarith
    have hkl : k = l := by
      rcases lt_trichotomy k l with h' | h' | h'
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h'
        have := key k (d + 1) (by omega)
        rw [show k + (d + 1) = l by omega] at this
        linarith
      · exact h'
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h'
        have := key l (d + 1) (by omega)
        rw [show l + (d + 1) = k by omega] at this
        linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [ncard_eq_card, ← hk]; omega
    · rw [ncard_eq_card, ← hl]; omega
    · rw [ncard_eq_card, Finset.filter_false_of_mem]
      · simp
      · intro i hi h0
        rcases hsign i hi with h | h <;> rw [h] at h0 <;> norm_num at h0
  · rintro ⟨h1, h2, h3⟩
    rw [ncard_eq_card] at h1 h2
    have hsign : ∀ i ∈ Finset.univ, v i = 1 ∨ v i = -1 := by
      have hd : Disjoint (Finset.univ.filter fun i ↦ v i = 1)
          (Finset.univ.filter fun i ↦ v i = -1) := by
        rw [Finset.disjoint_filter]
        intro i _ h h'
        rw [h] at h'
        norm_num at h'
      have hu := Finset.eq_univ_of_card _ (by
        rw [Finset.card_union_of_disjoint hd, h1, h2, Fintype.card_fin]; omega)
      intro i hi
      rw [← hu] at hi
      simpa using hi
    rw [hP, hR, prod_signs _ hsign, prod_neg_signs _ hsign, h1, h2,
      show 2 * h / 2 = h by omega, hc, mul_pow]
    ring

/-- One coordinate `y` is free and the others are `±1`: comparison with the balanced choice. -/
private theorem one_free {p q A B : ℝ} (hq : 0 < q) (hqp : q < p) (hA : q ≤ A) (hB : B ≤ p)
    (l d : ℕ) : (p * q) ^ (l + d) * (A + B) ≤ p ^ (l + 2 * d) * q ^ l * A +
      p ^ l * q ^ (l + 2 * d) * B ∧
    (p ^ (l + 2 * d) * q ^ l * A + p ^ l * q ^ (l + 2 * d) * B = (p * q) ^ (l + d) * (A + B) →
      d = 0 ∨ A = q) := by
  have hp : 0 < p := hq.trans hqp
  have hid : p ^ (l + 2 * d) * q ^ l * A + p ^ l * q ^ (l + 2 * d) * B -
      (p * q) ^ (l + d) * (A + B) =
        (p ^ l * q ^ l) * ((p ^ d - q ^ d) * (p ^ d * A - q ^ d * B)) := by
    rw [mul_pow]
    ring
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨by rw [mul_pow]; simp only [mul_zero, add_zero]; linarith, fun _ ↦ Or.inl rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 : 0 < p ^ (e + 1) - q ^ (e + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hqp hq.le (by omega))
  have h2 : 0 < p ^ l * q ^ l := by positivity
  have h3 : q ^ e ≤ p ^ e := pow_le_pow_left₀ hq.le hqp.le e
  have h4 : q ^ (e + 1) * B ≤ q ^ (e + 1) * p := by gcongr
  have h5 : q ^ (e + 1) * p ≤ p ^ (e + 1) * q := by
    have := mul_le_mul_of_nonneg_left h3 (mul_pos hp hq).le
    rw [pow_succ, pow_succ]
    linarith
  have h6 : 0 ≤ p ^ (e + 1) * (A - q) := mul_nonneg (by positivity) (sub_nonneg.mpr hA)
  have h7 : 0 ≤ p ^ (e + 1) * A - q ^ (e + 1) * B := by linarith
  have h8 := mul_nonneg h2.le (mul_nonneg h1.le h7)
  refine ⟨by linarith, fun he ↦ Or.inr ?_⟩
  rw [he, sub_self] at hid
  have h9 : p ^ (e + 1) * A - q ^ (e + 1) * B = 0 := by
    rcases mul_eq_zero.mp hid.symm with h | h
    · exact absurd h h2.ne'
    · exact (mul_eq_zero.mp h).resolve_left h1.ne'
  have h10 : p ^ (e + 1) * (A - q) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left (by positivity))

/-- Two coordinates in the open interval can be moved apart until one of them is `±1`; this
decreases the sum of the two products. -/
private theorem reduce_pair {F : ℝ → ℝ} (hF : Profile F) {n : ℕ} (v : Fin n → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) {i j : Fin n} (hij : i ≠ j)
    (hi : ¬(v i = 1 ∨ v i = -1)) (hj : ¬(v j = 1 ∨ v j = -1)) :
    ∃ w : Fin n → ℝ, (∀ i, w i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∏ i, F (w i) + ∏ i, F (-w i) < ∏ i, F (v i) + ∏ i, F (-v i) ∧
      (Finset.univ.filter fun i ↦ ¬(w i = 1 ∨ w i = -1)).card <
        (Finset.univ.filter fun i ↦ ¬(v i = 1 ∨ v i = -1)).card := by
  push Not at hi hj
  have open_of : ∀ k, v k ≠ 1 ∧ v k ≠ -1 → -1 < v k ∧ v k < 1 := fun k hk ↦
    ⟨lt_of_le_of_ne (hv k).1 (Ne.symm hk.2), lt_of_le_of_ne (hv k).2 hk.1⟩
  obtain ⟨i1, i2⟩ := open_of i hi
  obtain ⟨j1, j2⟩ := open_of j hj
  obtain ⟨s, hs, hsm, htm, hlt⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s ∈ Set.Icc (-1 : ℝ) 1 ∧
      v i + v j - s ∈ Set.Icc (-1 : ℝ) 1 ∧ s * (v i + v j - s) < v i * v j := by
    rcases le_total 0 (v i + v j) with h | h
    · exact ⟨1, Or.inl rfl, by norm_num, ⟨by linarith, by linarith⟩, by
        nlinarith [mul_pos (sub_pos.mpr i2) (sub_pos.mpr j2)]⟩
    · exact ⟨-1, Or.inr rfl, by norm_num, ⟨by linarith, by linarith⟩, by
        nlinarith [mul_pos (neg_lt_iff_pos_add.mp i1) (neg_lt_iff_pos_add.mp j1)]⟩
  set w : Fin n → ℝ := Function.update (Function.update v j (v i + v j - s)) i s with hw
  have wi : w i = s := by simp [hw]
  have wj : w j = v i + v j - s := by simp [hw, hij.symm]
  have wk : ∀ k, k ≠ i → k ≠ j → w k = v k := fun k h1 h2 ↦ by simp [hw, h1, h2]
  have hwm : ∀ k, w k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    by_cases h1 : k = i
    · rw [h1, wi]; exact hsm
    by_cases h2 : k = j
    · rw [h2, wj]; exact htm
    rw [wk k h1 h2]; exact hv k
  have hsplit : ∀ (G : ℝ → ℝ) (u : Fin n → ℝ), ∏ k, G (u k) =
      G (u i) * G (u j) * ∏ k ∈ (Finset.univ.erase i).erase j, G (u k) := by
    intro G u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
  have hdec : ∀ G : ℝ → ℝ, (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < G x) →
      G (w i) * G (w j) < G (v i) * G (v j) → ∏ k, G (w k) < ∏ k, G (v k) := by
    intro G hG h
    rw [hsplit G w, hsplit G v]
    have : ∏ k ∈ (Finset.univ.erase i).erase j, G (w k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, G (v k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [wk k hk.2 hk.1]
    rw [this]
    exact mul_lt_mul_of_pos_right h (Finset.prod_pos fun k _ ↦ hG _ (hv k))
  refine ⟨w, hwm, add_lt_add (hdec F hF.pos ?_) (hdec (fun x ↦ F (-x))
    (fun x hx ↦ hF.pos _ (neg_mem hx)) ?_), Finset.card_lt_card ?_⟩
  · exact hF.spread _ (hv i) _ (hv j) _ (hwm i) _ (hwm j) (by rw [wi, wj]; ring)
      (by rw [wi, wj]; exact hlt)
  · exact hF.spread _ (neg_mem (hv i)) _ (neg_mem (hv j)) _ (neg_mem (hwm i)) _
      (neg_mem (hwm j)) (by rw [wi, wj]; ring) (by rw [wi, wj]; linarith)
  · rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simpa using hi, by rcases hs with h | h <;> simp [wi, h]⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases h1 : k = i
      · rw [h1]; push Not; exact hi
      by_cases h2 : k = j
      · rw [h2]; push Not; exact hj
      rwa [wk k h1 h2] at hk

/-- A balanced vector of odd length has exactly one entry other than `±1`. -/
private theorem card_free_of_balanced {h : ℕ} {v : Fin (2 * h + 1) → ℝ} (hb : Balanced v) :
    (Finset.univ.filter fun i ↦ ¬(v i = 1 ∨ v i = -1)).card = 1 := by
  obtain ⟨h1, h2, -⟩ := hb
  rw [ncard_eq_card] at h1 h2
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * h + 1))))
    (fun i ↦ v i = 1 ∨ v i = -1)
  have hd : Disjoint (Finset.univ.filter fun i ↦ v i = 1)
      (Finset.univ.filter fun i ↦ v i = -1) := by
    rw [Finset.disjoint_filter]
    intro i _ h h'
    rw [h] at h'
    norm_num at h'
  rw [Finset.filter_or, Finset.card_union_of_disjoint hd, h1, h2, Finset.card_univ,
    Fintype.card_fin] at hs
  omega

/-- The case of `dual_odd` in which all entries but the one at `i₀` are `±1`. -/
private theorem dual_odd_single {F : ℝ → ℝ} (hF : Profile F)
    (hF0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 2 * F 0 ≤ F x + F (-x) ∧ (F x + F (-x) = 2 * F 0 → x = 0))
    (h : ℕ) (v : Fin (2 * h + 1) → ℝ) (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1)
    (i₀ : Fin (2 * h + 1)) (hi₀ : ∀ i ∈ Finset.univ.erase i₀, v i = 1 ∨ v i = -1) :
    (F 1 * F (-1)) ^ h * (2 * F 0) ≤ ∏ i, F (v i) + ∏ i, F (-v i) ∧
      (∏ i, F (v i) + ∏ i, F (-v i) = (F 1 * F (-1)) ^ h * (2 * F 0) ↔ Balanced v) := by
  have hp : 0 < F 1 := hF.pos 1 (by norm_num)
  have hq : 0 < F (-1) := hF.pos (-1) (by norm_num)
  have hlt : F (-1) < F 1 := hF.mono (by norm_num) (by norm_num) (by norm_num)
  have h0 : F (-1) < F 0 := hF.mono (by norm_num) (by norm_num) (by norm_num)
  have hcard := card_signs _ hi₀
  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hcard
  set S := Finset.univ.erase i₀ with hS
  have hfil : v i₀ = 0 → ∀ c : ℝ, c ≠ 0 →
      (Finset.univ.filter fun i ↦ v i = c) = S.filter fun i ↦ v i = c := by
    intro hy c hc
    ext i
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨fun hi ↦ ⟨?_, hi⟩, fun hi ↦ hi.2⟩
    rintro rfl
    exact hc (hi.symm.trans hy)
  have hbal : Balanced v ↔ v i₀ = 0 ∧ (S.filter fun i ↦ v i = 1).card = h ∧
      (S.filter fun i ↦ v i = -1).card = h := by
    unfold Balanced
    simp only [ncard_eq_card, show (2 * h + 1) / 2 = h by omega,
      show (2 * h + 1) % 2 = 1 by omega]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h3
      have hj' : v j = 0 := by
        have : j ∈ Finset.univ.filter fun i ↦ v i = 0 := by rw [hj]; simp
        simpa using this
      have hy : v i₀ = 0 := by
        by_cases hji : j = i₀
        · rw [← hji, hj']
        · rcases hi₀ j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) with h | h <;>
            rw [h] at hj' <;> norm_num at hj'
      rw [hfil hy 1 (by norm_num)] at h1
      rw [hfil hy (-1) (by norm_num)] at h2
      exact ⟨hy, h1, h2⟩
    · rintro ⟨hy, h1, h2⟩
      rw [hfil hy 1 (by norm_num), hfil hy (-1) (by norm_num)]
      refine ⟨h1, h2, Finset.card_eq_one.mpr ⟨i₀, ?_⟩⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ hy⟩
      by_contra hne
      rcases hi₀ i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) with h | h <;>
        rw [h] at hi <;> norm_num at hi
  rw [hbal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ F (-v i)) (Finset.mem_univ i₀), ← hS,
    prod_signs S hi₀, prod_neg_signs S hi₀]
  generalize (S.filter fun i ↦ v i = 1).card = k at hcard ⊢
  generalize (S.filter fun i ↦ v i = -1).card = l at hcard ⊢
  obtain ⟨g1, g2⟩ := hF0 _ (hv i₀)
  have hy := hv i₀
  generalize v i₀ = y at g1 g2 hy ⊢
  have hc : 0 < (F 1 * F (-1)) ^ h := pow_pos (mul_pos hp hq) h
  have g3 := mul_le_mul_of_nonneg_left g1 hc.le
  have hback : y = 0 ∧ k = h ∧ l = h →
      F y * (F 1 ^ k * F (-1) ^ l) + F (-y) * (F (-1) ^ k * F 1 ^ l) =
        (F 1 * F (-1)) ^ h * (2 * F 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    rw [neg_zero, mul_pow]
    ring
  have hzero : (F 1 * F (-1)) ^ h * (F y + F (-y)) = (F 1 * F (-1)) ^ h * (2 * F 0) → y = 0 :=
    fun he ↦ g2 (mul_left_cancel₀ hc.ne' he)
  rcases le_total l k with hlk | hlk
  · obtain ⟨d, hd⟩ : ∃ d, k = l + 2 * d := ⟨(k - l) / 2, by omega⟩
    obtain ⟨o1, o2⟩ := one_free hq hlt (hF.neg_one_le hy) (hF.le_one (neg_mem hy)) l d
    rw [show l + d = h by omega, ← hd] at o1 o2
    refine ⟨by linarith, fun he ↦ ?_, hback⟩
    have hy0 : y = 0 := hzero (by linarith)
    have hd0 := (o2 (by linarith)).resolve_right (by rw [hy0]; exact h0.ne')
    exact ⟨hy0, by omega, by omega⟩
  · obtain ⟨d, hd⟩ : ∃ d, l = k + 2 * d := ⟨(l - k) / 2, by omega⟩
    obtain ⟨o1, o2⟩ := one_free hq hlt (hF.neg_one_le (neg_mem hy)) (hF.le_one hy) k d
    rw [show k + d = h by omega, ← hd] at o1 o2
    refine ⟨by linarith, fun he ↦ ?_, hback⟩
    have hy0 : y = 0 := hzero (by linarith)
    have hd0 := (o2 (by linarith)).resolve_right (by rw [hy0, neg_zero]; exact h0.ne')
    exact ⟨hy0, by omega, by omega⟩

/-- Odd length: the sum of the two products is smallest exactly at the balanced vectors. The
induction is on the number `N` of entries other than `±1`. -/
private theorem dual_odd {F : ℝ → ℝ} (hF : Profile F)
    (hF0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 2 * F 0 ≤ F x + F (-x) ∧ (F x + F (-x) = 2 * F 0 → x = 0))
    (h : ℕ) (N : ℕ) : ∀ v : Fin (2 * h + 1) → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
      (Finset.univ.filter fun i ↦ ¬(v i = 1 ∨ v i = -1)).card = N →
      (F 1 * F (-1)) ^ h * (2 * F 0) ≤ ∏ i, F (v i) + ∏ i, F (-v i) ∧
      (∏ i, F (v i) + ∏ i, F (-v i) = (F 1 * F (-1)) ^ h * (2 * F 0) ↔ Balanced v) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hv hN
    by_cases hpair : ∃ i j, i ≠ j ∧ ¬(v i = 1 ∨ v i = -1) ∧ ¬(v j = 1 ∨ v j = -1)
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair
      obtain ⟨w, hw, hlt, hcard⟩ := reduce_pair hF v hv hij hi hj
      have hle := (ih _ (hN ▸ hcard) w hw rfl).1
      refine ⟨(hle.trans_lt hlt).le, fun he ↦ absurd he (hle.trans_lt hlt).ne', fun hb ↦ ?_⟩
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (card_free_of_balanced hb)
      have mem : ∀ m, ¬(v m = 1 ∨ v m = -1) → m = k := fun m hm ↦ by
        have : m ∈ Finset.univ.filter fun i ↦ ¬(v i = 1 ∨ v i = -1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
        rwa [hk, Finset.mem_singleton] at this
      exact absurd ((mem i hi).trans (mem j hj).symm) hij
    · have hex : ∃ i₀, ∀ i ∈ Finset.univ.erase i₀, v i = 1 ∨ v i = -1 := by
        by_cases hfree : ∃ i₀, ¬(v i₀ = 1 ∨ v i₀ = -1)
        · obtain ⟨i₀, h₀⟩ := hfree
          refine ⟨i₀, fun i hi ↦ ?_⟩
          by_contra hne
          exact hpair ⟨i, i₀, (Finset.mem_erase.mp hi).1, hne, h₀⟩
        · push Not at hfree
          exact ⟨0, fun i _ ↦ hfree i⟩
      obtain ⟨i₀, hi₀⟩ := hex
      exact dual_odd_single hF hF0 h v hv i₀ hi₀

/-- `a(t) + a(t - 1/2)` is smallest exactly at the quarter points. -/
private theorem profile_add_neg {B : ℝ} (hB : 0 < B) {F : ℝ → ℝ}
    (hθ : ∀ t, theta B t = F (Real.cos (2 * Real.pi * t))) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    2 * F 0 ≤ F x + F (-x) ∧ (F x + F (-x) = 2 * F 0 → x = 0) := by
  have h4 : 0 < B / 4 := by positivity
  obtain ⟨G, hG, hGθ⟩ := exists_profile h4
  have key : ∀ y ∈ Set.Icc (-1 : ℝ) 1, F y + F (-y) = G (2 * y ^ 2 - 1) := by
    intro y hy
    have hpi := Real.pi_pos
    have hcos : Real.cos (2 * Real.pi * (Real.arccos y / (2 * Real.pi))) = y := by
      rw [mul_div_cancel₀ _ (by positivity), Real.cos_arccos hy.1 hy.2]
    have hs := theta_split h4 (2 * (Real.arccos y / (2 * Real.pi)))
    rw [show 4 * (B / 4) = B by ring, mul_div_cancel_left₀ _ (two_ne_zero), hθ, hθ, cos_shift,
      hcos, hGθ, mul_left_comm, Real.cos_two_mul, hcos] at hs
    exact hs.symm
  have hmem : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 2 * y ^ 2 - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro y ⟨h1, h2⟩
    constructor <;> nlinarith
  have h0 := key 0 (by norm_num)
  rw [neg_zero, show (2 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num] at h0
  rw [two_mul, h0, key x hx]
  refine ⟨hG.neg_one_le (hmem x hx), fun he ↦ ?_⟩
  have := hG.mono.injOn (hmem x hx) (by norm_num) he
  exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)

private theorem balanced_cos_iff {n : ℕ} (z : Coordinates n) :
    Balanced (fun i ↦ Real.cos (2 * Real.pi * z i)) ↔ DualCheckerboardHole n z := by
  simp only [Balanced, DualCheckerboardHole, cos_eq_one_iff, cos_eq_neg_one_iff,
    cos_eq_zero_iff]

/-- The Gaussian minimizers of `D_n*`, for `n ≥ 1` and every scale. -/
theorem coldSpot_dualCheckerboard_iff {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    ColdSpot (dualCheckerboard n) a z ↔ DualCheckerboardHole n z := by
  obtain ⟨F, hF, hθ⟩ := exists_profile ha
  have hsum : ∀ z : Coordinates n, gaussianSum (dualCheckerboard n) a z =
      ∏ i, F (Real.cos (2 * Real.pi * z i)) + ∏ i, F (-Real.cos (2 * Real.pi * z i)) := by
    intro z
    simp only [gaussianSum_dualCheckerboard hn ha, hθ, cos_shift]
  obtain ⟨v, hv⟩ : ∃ v, ∀ z : Coordinates n, v ≤ gaussianSum (dualCheckerboard n) a z ∧
      (gaussianSum (dualCheckerboard n) a z = v ↔ DualCheckerboardHole n z) := by
    simp only [hsum, ← balanced_cos_iff]
    rcases Nat.even_or_odd' n with ⟨h, rfl | rfl⟩
    · exact ⟨_, fun z ↦ dual_even hF h _ fun i ↦ cos_mem _⟩
    · exact ⟨_, fun z ↦ dual_odd hF (profile_add_neg ha hθ) h _ _ (fun i ↦ cos_mem _) rfl⟩
  exact minimizer_iff hv (exists_dualCheckerboardHole n) z

/-! ## Deep holes -/

private theorem distance_le {n : ℕ} {L : Set (Coordinates n)} {x : Coordinates n} (hx : x ∈ L)
    (z : Coordinates n) : distanceToLatticeSquared L z ≤ distanceSquared x z := by
  refine csInf_le ⟨0, ?_⟩ ⟨⟨x, hx⟩, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private theorem le_distance {n : ℕ} {L : Set (Coordinates n)} (hL : L.Nonempty)
    {z : Coordinates n} {c : ℝ} (h : ∀ x ∈ L, c ≤ distanceSquared x z) :
    c ≤ distanceToLatticeSquared L z := by
  obtain ⟨x, hx⟩ := hL
  refine le_csInf ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩ ?_
  rintro _ ⟨y, rfl⟩
  exact h _ y.property

private theorem deepHole_iff {n : ℕ} {L : Set (Coordinates n)} {H : Coordinates n → Prop} {v : ℝ}
    (hD : ∀ z, distanceToLatticeSquared L z ≤ v ∧ (distanceToLatticeSquared L z = v ↔ H z))
    (hne : ∃ z, H z) (z : Coordinates n) : DeepHole L z ↔ H z := by
  rw [← minimizer_iff (G := fun z ↦ -distanceToLatticeSquared L z) (v := -v)
    (fun z ↦ ⟨neg_le_neg (hD z).1, neg_inj.trans (hD z).2⟩) hne z]
  exact forall_congr' fun x ↦ neg_le_neg_iff.symm

/-- The distance from `t` to the nearest integer. -/
private noncomputable def nearest (t : ℝ) : ℝ := |t - round t|

private theorem nearest_nonneg (t : ℝ) : 0 ≤ nearest t := abs_nonneg _

private theorem nearest_le_half (t : ℝ) : nearest t ≤ 1 / 2 := abs_sub_round t

private theorem nearest_eq_zero_iff (t : ℝ) : nearest t = 0 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    exact ⟨round t, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨k, rfl⟩
    simp [nearest]

/-- A half-odd number is at distance at least `1/2 - nearest t` from `t`. -/
private theorem half_sub_nearest_le (t : ℝ) (k : ℤ) : 1 / 2 - nearest t ≤ |k + 1 / 2 - t| := by
  have h1 : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2 - round t| := by
    rcases le_or_gt (round t) k with h | h
    · have : (round t : ℝ) ≤ k := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (k : ℝ) + 1 ≤ round t := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  have h2 := abs_add_le ((k : ℝ) + 1 / 2 - t) (t - round t)
  rw [show (k : ℝ) + 1 / 2 - t + (t - round t) = k + 1 / 2 - round t by ring] at h2
  unfold nearest
  linarith

private theorem floor_half_distance (t : ℝ) : |(⌊t⌋ : ℝ) + 1 / 2 - t| = 1 / 2 - nearest t := by
  have h : (⌊t⌋ : ℝ) = t - Int.fract t := by rw [Int.fract]; ring
  rw [nearest, abs_sub_round_eq_min, h]
  rcases le_total (Int.fract t) (1 - Int.fract t) with h1 | h1
  · rw [min_eq_left h1, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h1, abs_of_nonpos (by linarith)]; ring

private theorem nearest_eq_half_iff (t : ℝ) : nearest t = 1 / 2 ↔ ∃ k : ℤ, t = k + 1 / 2 := by
  constructor
  · intro h
    have := floor_half_distance t
    rw [h, sub_self, abs_eq_zero] at this
    exact ⟨⌊t⌋, by linarith⟩
  · rintro ⟨k, rfl⟩
    have := half_sub_nearest_le (k + 1 / 2) k
    rw [sub_self, abs_zero] at this
    linarith [nearest_le_half (k + 1 / 2)]

private theorem nearest_eq_quarter_iff (t : ℝ) :
    nearest t = 1 / 4 ↔ ∃ k : ℤ, t = 1 / 4 + k / 2 := by
  constructor
  · intro h
    rcases abs_choice (t - round t) with h' | h' <;> rw [nearest, h'] at h
    · exact ⟨2 * round t, by push_cast; linarith⟩
    · exact ⟨2 * round t - 1, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h1 : nearest (1 / 4 + (2 * j : ℤ) / 2) ≤ 1 / 4 := by
        refine (round_le _ j).trans_eq ?_
        push_cast
        rw [show (1 / 4 + 2 * (j : ℝ) / 2 - j) = 1 / 4 by ring, abs_of_pos (by norm_num)]
      have h2 := half_sub_nearest_le (1 / 4 + (2 * j : ℤ) / 2) j
      rw [show (j : ℝ) + 1 / 2 - (1 / 4 + (2 * j : ℤ) / 2) = 1 / 4 by push_cast; ring,
        abs_of_pos (by norm_num)] at h2
      linarith
    · have h1 : nearest (1 / 4 + (2 * j + 1 : ℤ) / 2) ≤ 1 / 4 := by
        refine (round_le _ (j + 1)).trans_eq ?_
        push_cast
        rw [show (1 / 4 + (2 * (j : ℝ) + 1) / 2 - (j + 1)) = -(1 / 4) by ring, abs_neg,
          abs_of_pos (by norm_num)]
      have h2 := half_sub_nearest_le (1 / 4 + (2 * j + 1 : ℤ) / 2) j
      rw [show (j : ℝ) + 1 / 2 - (1 / 4 + (2 * j + 1 : ℤ) / 2) = -(1 / 4) by push_cast; ring,
        abs_neg, abs_of_pos (by norm_num)] at h2
      linarith

/-! ### The dual checkerboard lattice -/

/-- The squared distance to `D_n*` in terms of `w = 4 * nearest - 1`. -/
private theorem distance_dual {n : ℕ} (z : Coordinates n) :
    16 * distanceToLatticeSquared (dualCheckerboard n) z =
      2 * n - (∑ i, (1 - (4 * nearest (z i) - 1) ^ 2) + 2 * |∑ i, (4 * nearest (z i) - 1)|) := by
  have hmin : distanceToLatticeSquared (dualCheckerboard n) z =
      min (∑ i, nearest (z i) ^ 2) (∑ i, (1 / 2 - nearest (z i)) ^ 2) := by
    refine le_antisymm (le_min ?_ ?_) (le_distance (L := dualCheckerboard n)
      ⟨fun _ ↦ 0, fun _ ↦ 0, 0, Or.inl rfl,
      fun _ ↦ by simp⟩ ?_)
    · refine (distance_le (L := dualCheckerboard n) (x := fun i ↦ (round (z i) : ℝ))
        ⟨fun i ↦ round (z i), 0, Or.inl rfl, fun i ↦ by simp⟩ z).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [nearest, sq_abs]
      ring
    · refine (distance_le (L := dualCheckerboard n) (x := fun i ↦ (⌊z i⌋ : ℝ) + 1 / 2)
        ⟨fun i ↦ ⌊z i⌋, 1 / 2, Or.inr rfl, fun i ↦ rfl⟩ z).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← floor_half_distance, sq_abs]
    · rintro x ⟨m, b, rfl | rfl, hx⟩
      · refine (min_le_left _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hx i, add_zero, ← sq_abs ((m i : ℝ) - z i), abs_sub_comm]
        have := round_le (z i) (m i)
        have := nearest_nonneg (z i)
        unfold nearest at *
        gcongr
      · refine (min_le_right _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hx i, ← sq_abs ((m i : ℝ) + 1 / 2 - z i)]
        have := half_sub_nearest_le (z i) (m i)
        have := nearest_le_half (z i)
        have : 0 ≤ 1 / 2 - nearest (z i) := by linarith
        gcongr
  have e1 : 16 * ∑ i, nearest (z i) ^ 2 =
      2 * n - ∑ i, (1 - (4 * nearest (z i) - 1) ^ 2) + 2 * ∑ i, (4 * nearest (z i) - 1) := by
    have : (2 * n : ℝ) = ∑ _i : Fin n, 2 := by simp [mul_comm]
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : 16 * ∑ i, (1 / 2 - nearest (z i)) ^ 2 =
      2 * n - ∑ i, (1 - (4 * nearest (z i) - 1) ^ 2) - 2 * ∑ i, (4 * nearest (z i) - 1) := by
    have : (2 * n : ℝ) = ∑ _i : Fin n, 2 := by simp [mul_comm]
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmin, mul_min_of_nonneg _ _ (by norm_num), e1, e2]
  rcases le_total 0 (∑ i, (4 * nearest (z i) - 1)) with h | h
  · rw [min_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [min_eq_left (by linarith), abs_of_nonpos h]; ring

/-- Sums over a vector with entries `1`, `-1` and `0`. -/
private theorem sums_of_signs {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0) :
    ∑ i, w i = ({i | w i = 1}.ncard : ℝ) - {i | w i = -1}.ncard ∧
      ∑ i, (1 - w i ^ 2) = ({i | w i = 0}.ncard : ℝ) ∧
      {i | w i = 1}.ncard + {i | w i = -1}.ncard + {i | w i = 0}.ncard = n := by
  have h1 : ∑ i, w i = ({i | w i = 1}.ncard : ℝ) - {i | w i = -1}.ncard := by
    rw [ncard_eq_card, ncard_eq_card, ← Finset.sum_boole, ← Finset.sum_boole,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hw i with h | h | h <;> rw [h] <;> norm_num
  have h2 : ∑ i, (1 - w i ^ 2) = ({i | w i = 0}.ncard : ℝ) := by
    rw [ncard_eq_card, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hw i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨h1, h2, ?_⟩
  have h3 : ((({i | w i = 1}.ncard + {i | w i = -1}.ncard + {i | w i = 0}.ncard : ℕ)) : ℝ) = n := by
    push_cast
    rw [ncard_eq_card, ncard_eq_card, ncard_eq_card, ← Finset.sum_boole, ← Finset.sum_boole,
      ← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hw i with h | h | h <;> rw [h] <;> norm_num
      _ = n := by simp
  exact_mod_cast h3

private theorem signs_of_balanced {n : ℕ} {w : Fin n → ℝ} (hb : Balanced w) (i : Fin n) :
    w i = 1 ∨ w i = -1 ∨ w i = 0 := by
  obtain ⟨h1, h2, h3⟩ := hb
  rw [ncard_eq_card] at h1 h2 h3
  have d1 : Disjoint (Finset.univ.filter fun i ↦ w i = 1)
      (Finset.univ.filter fun i ↦ w i = -1) := by
    rw [Finset.disjoint_filter]
    intro i _ h h'
    rw [h] at h'
    norm_num at h'
  have d2 : Disjoint ((Finset.univ.filter fun i ↦ w i = 1) ∪ Finset.univ.filter fun i ↦ w i = -1)
      (Finset.univ.filter fun i ↦ w i = 0) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
    constructor <;> intro i _ h h' <;> rw [h] at h' <;> norm_num at h'
  have hu := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, h1, h2, h3,
      Fintype.card_fin]
    omega)
  have hi := Finset.mem_univ i
  rw [← hu] at hi
  simpa [or_assoc] using hi

/-- For entries in `[-1, 1]` the quantity `∑ (1 - w²) + 2 |∑ w|` is at least the parity of `n`,
with equality exactly at the balanced vectors. -/
private theorem balanced_excess {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ((n % 2 : ℕ) : ℝ) ≤ ∑ i, (1 - w i ^ 2) + 2 * |∑ i, w i| ∧
      (∑ i, (1 - w i ^ 2) + 2 * |∑ i, w i| = ((n % 2 : ℕ) : ℝ) ↔ Balanced w) := by
  set r : ℝ := ((n % 2 : ℕ) : ℝ) with hr
  set e := ∑ i, (1 - |w i|) with he
  have he0 : 0 ≤ e := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hw i)
  have hterm : ∀ i, 0 ≤ (1 - w i ^ 2) - (1 - |w i|) := by
    intro i
    rw [← sq_abs]
    nlinarith [hw i, abs_nonneg (w i)]
  have hdiff : ∑ i, ((1 - w i ^ 2) - (1 - |w i|)) = ∑ i, (1 - w i ^ 2) - e :=
    Finset.sum_sub_distrib _ _
  have hSe : e ≤ ∑ i, (1 - w i ^ 2) := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hterm i
    linarith
  have hsum : r - e ≤ |∑ i, w i| := by
    have h1 : |∑ i, w i - ∑ i, (if 0 ≤ w i then (1 : ℝ) else -1)| ≤ e := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have := hw i
      split_ifs with h
      · rw [abs_of_nonneg h] at this ⊢
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_neg (not_le.mp h)] at this ⊢
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h2 : r ≤ |∑ i, (if 0 ≤ w i then (1 : ℝ) else -1)| := by
      have h3 : ∑ i, (if 0 ≤ w i then (1 : ℝ) else -1) =
          ((2 * ((Finset.univ.filter fun i ↦ 0 ≤ w i).card : ℤ) - n : ℤ) : ℝ) := by
        push_cast
        rw [← Finset.sum_boole, Finset.mul_sum, show (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) by simp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> norm_num
      rw [h3, hr, ← Int.cast_abs]
      have : ((n % 2 : ℕ) : ℤ) ≤ |2 * ((Finset.univ.filter fun i ↦ 0 ≤ w i).card : ℤ) - n| :=
        le_abs.mpr (by omega)
      have h := (Int.cast_le (R := ℝ)).mpr this
      rwa [Int.cast_natCast] at h
    have h4 := abs_sub_abs_le_abs_sub (∑ i, (if 0 ≤ w i then (1 : ℝ) else -1)) (∑ i, w i)
    rw [abs_sub_comm] at h4
    linarith
  have habs := abs_nonneg (∑ i, w i)
  refine ⟨?_, fun heq ↦ ?_, fun hb ↦ ?_⟩
  · rcases le_total e r with h | h <;> linarith
  · have her : e = r := by
      rcases le_total e r with h | h <;> linarith
    have hS0 : |∑ i, w i| = 0 := by linarith
    have hzero : ∑ i, ((1 - w i ^ 2) - (1 - |w i|)) = 0 := by linarith
    have hsign : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).mp hzero i (Finset.mem_univ i)
      rw [← sq_abs] at h
      have h' : |w i| * (1 - |w i|) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h1
      · exact Or.inr (Or.inr (abs_eq_zero.mp h0))
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (by linarith : |w i| = 1) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    obtain ⟨s1, s2, s3⟩ := sums_of_signs hsign
    have s4 : ({i | w i = 0}.ncard : ℝ) = ((n % 2 : ℕ) : ℝ) := by rw [← s2, ← hr]; linarith
    have s5 : ({i | w i = 1}.ncard : ℝ) = {i | w i = -1}.ncard := by
      have := abs_eq_zero.mp hS0
      linarith
    have s4' : {i | w i = 0}.ncard = n % 2 := by exact_mod_cast s4
    have s5' : {i | w i = 1}.ncard = {i | w i = -1}.ncard := by exact_mod_cast s5
    exact ⟨by omega, by omega, s4'⟩
  · obtain ⟨s1, s2, -⟩ := sums_of_signs (signs_of_balanced hb)
    rw [s1, s2, hb.1, hb.2.1, hb.2.2, sub_self, abs_zero, mul_zero, add_zero]

/-- The deep holes of `D_n*`, in every dimension. -/
theorem deepHole_dualCheckerboard_iff {n : ℕ} (z : Coordinates n) :
    DeepHole (dualCheckerboard n) z ↔ DualCheckerboardHole n z := by
  refine deepHole_iff (v := (2 * n - ((n % 2 : ℕ) : ℝ)) / 16) (fun z ↦ ?_)
    (exists_dualCheckerboardHole n) z
  have hw : ∀ i, |4 * nearest (z i) - 1| ≤ 1 := fun i ↦ abs_le.mpr
    ⟨by linarith [nearest_nonneg (z i)], by linarith [nearest_le_half (z i)]⟩
  have hbal : Balanced (fun i ↦ 4 * nearest (z i) - 1) ↔ DualCheckerboardHole n z := by
    have w1 : ∀ i, 4 * nearest (z i) - 1 = 1 ↔ ∃ k : ℤ, z i = k + 1 / 2 := fun i ↦ by
      rw [← nearest_eq_half_iff]
      constructor <;> intro h <;> linarith
    have w2 : ∀ i, 4 * nearest (z i) - 1 = -1 ↔ ∃ k : ℤ, z i = k := fun i ↦ by
      rw [← nearest_eq_zero_iff]
      constructor <;> intro h <;> linarith
    have w3 : ∀ i, 4 * nearest (z i) - 1 = 0 ↔ ∃ k : ℤ, z i = 1 / 4 + k / 2 := fun i ↦ by
      rw [← nearest_eq_quarter_iff]
      constructor <;> intro h <;> linarith
    simp only [Balanced, DualCheckerboardHole, w1, w2, w3]
    exact and_left_comm
  obtain ⟨b1, b2⟩ := balanced_excess _ hw
  have hd := distance_dual z
  rw [← hbal, ← b2]
  exact ⟨by linarith, fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### The checkerboard lattice -/

private theorem checkerboard_nonempty (n : ℕ) : (checkerboard n).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, fun _ ↦ by simp⟩

/-- Upper bound for the distance to `D_n` at a point whose nearest integer vector has odd
coordinate sum: change one coordinate to the second nearest integer. -/
private theorem distance_flip {n : ℕ} (z : Coordinates n) (hodd : Odd (∑ i, round (z i)))
    (i : Fin n) : distanceToLatticeSquared (checkerboard n) z ≤
      ∑ j, nearest (z j) ^ 2 + 1 - 2 * nearest (z i) := by
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℤ, Odd s ∧
      ((round (z i) + s : ℤ) - z i) ^ 2 = (1 - nearest (z i)) ^ 2 := by
    rcases abs_choice (z i - round (z i)) with h | h
    · exact ⟨1, odd_one, by rw [nearest, h]; push_cast; ring⟩
    · exact ⟨-1, odd_neg_one, by rw [nearest, h]; push_cast; ring⟩
  set m : Fin n → ℤ := fun j ↦ round (z j) + if j = i then s else 0 with hm
  refine (distance_le (L := checkerboard n) (x := fun j ↦ (m j : ℝ))
    ⟨m, ?_, fun _ ↦ rfl⟩ z).trans_eq ?_
  · rw [hm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i)]
    exact hodd.add_odd hs
  · have hterm : ∀ j, ((m j : ℝ) - z j) ^ 2 =
        nearest (z j) ^ 2 + if j = i then 1 - 2 * nearest (z i) else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [hm, ite_true]
        rw [hsd]
        ring
      · simp only [hm, if_neg hj, add_zero]
        rw [nearest, sq_abs]
        ring
    simp only [distanceSquared, hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    ring

/-- The deep holes of `D_n`, for `n ≥ 3`. -/
theorem deepHole_checkerboard_iff {n : ℕ} (hn : 3 ≤ n) (z : Coordinates n) :
    DeepHole (checkerboard n) z ↔ CheckerboardHole n z := by
  refine deepHole_iff (v := max 1 (n / 4 : ℝ)) (fun z ↦ ?_)
    (exists_checkerboardHole n (by omega)) z
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hv1 : (1 : ℝ) ≤ max 1 (n / 4 : ℝ) := le_max_left _ _
  have hv2 : (n / 4 : ℝ) ≤ max 1 (n / 4 : ℝ) := le_max_right _ _
  have hcast : (n / 4 : ℝ) = ∑ _i : Fin n, (1 / 4 : ℝ) := by simp; ring
  have hhalf : (∀ i, nearest (z i) = 1 / 2) → 4 ≤ n → CheckerboardHole n z := fun h h4 ↦
    Or.inr ⟨h4, fun i ↦ (nearest_eq_half_iff _).mp (h i)⟩
  have hsq : ∀ i, nearest (z i) ^ 2 ≤ 1 / 4 := fun i ↦ by
    nlinarith [nearest_nonneg (z i), nearest_le_half (z i)]
  have upper : distanceToLatticeSquared (checkerboard n) z ≤ max 1 (n / 4 : ℝ) ∧
      (distanceToLatticeSquared (checkerboard n) z = max 1 (n / 4 : ℝ) →
        CheckerboardHole n z) := by
    rcases Int.even_or_odd (∑ i, round (z i)) with heven | hodd
    · have h1 : distanceToLatticeSquared (checkerboard n) z ≤ ∑ i, nearest (z i) ^ 2 := by
        refine (distance_le (L := checkerboard n) (x := fun i ↦ (round (z i) : ℝ))
          ⟨_, heven, fun _ ↦ rfl⟩ z).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [nearest, sq_abs]
        ring
      have h2 : ∑ i, nearest (z i) ^ 2 ≤ n / 4 := by
        rw [hcast]
        exact Finset.sum_le_sum fun i _ ↦ hsq i
      refine ⟨by linarith, fun he ↦ hhalf ?_ ?_⟩
      · have h3 : ∑ i, nearest (z i) ^ 2 = ∑ _i : Fin n, (1 / 4 : ℝ) := by
          rw [← hcast]; linarith
        intro i
        have h4 := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hsq i).mp h3 i (Finset.mem_univ i)
        nlinarith [nearest_nonneg (z i)]
      · have : (4 : ℝ) ≤ n := by linarith
        exact_mod_cast this
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ nearest (z i)
      have h1 := distance_flip z hodd i
      set M := nearest (z i) with hM
      have hM0 : 0 ≤ M := nearest_nonneg _
      have hM1 : M ≤ 1 / 2 := nearest_le_half _
      have hsqM : ∀ j, nearest (z j) ^ 2 ≤ M ^ 2 := fun j ↦
        pow_le_pow_left₀ (nearest_nonneg _) (hi j) 2
      have hcM : (n : ℝ) * M ^ 2 = ∑ _j : Fin n, M ^ 2 := by simp
      have h2 : ∑ j, nearest (z j) ^ 2 ≤ n * M ^ 2 := by
        rw [hcM]
        exact Finset.sum_le_sum fun j _ ↦ hsqM j
      rcases hM0.eq_or_lt with h0 | h0
      · rw [← h0] at h1 h2
        refine ⟨by linarith, fun he ↦ Or.inl ⟨?_, fun j ↦ round (z j), hodd, fun j ↦ ?_⟩⟩
        · have : (n : ℝ) ≤ 4 := by linarith
          exact_mod_cast this
        · have : nearest (z j) = 0 := le_antisymm (h0 ▸ hi j) (nearest_nonneg _)
          exact sub_eq_zero.mp (abs_eq_zero.mp this)
      rcases hM1.eq_or_lt with h5 | h5
      · rw [h5] at h1 h2
        refine ⟨by linarith, fun he ↦ hhalf ?_ ?_⟩
        · have h3 : ∑ j, nearest (z j) ^ 2 = ∑ _i : Fin n, M ^ 2 := by
            rw [← hcM, h5]; linarith
          intro j
          have h4 := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hsqM j).mp h3 j (Finset.mem_univ j)
          rw [← h5]
          exact (pow_left_inj₀ (nearest_nonneg _) hM0 two_ne_zero).mp h4
        · have : (4 : ℝ) ≤ n := by linarith
          exact_mod_cast this
      · have hlt : (n : ℝ) * M ^ 2 + 1 - 2 * M < max 1 (n / 4 : ℝ) := by
          rcases le_or_gt (n : ℝ) 4 with h4 | h4
          · refine lt_of_lt_of_le ?_ hv1
            have : (n : ℝ) * M < 2 := by nlinarith
            nlinarith
          · refine lt_of_lt_of_le ?_ hv2
            have h6 : 0 < (n : ℝ) * (1 / 2 + M) - 2 := by nlinarith
            nlinarith [mul_pos (sub_pos.mpr h5) h6]
        exact ⟨by linarith, fun he ↦ absurd he (by linarith)⟩
  refine ⟨upper.1, upper.2, fun h ↦ le_antisymm upper.1 (le_distance (checkerboard_nonempty n) ?_)⟩
  rintro x ⟨m, hm, hx⟩
  rcases h with ⟨h4, k, hk, hz⟩ | ⟨h4, hz⟩
  · have : (n : ℝ) ≤ 4 := by exact_mod_cast h4
    rw [max_eq_left (by linarith)]
    have hint : distanceSquared x z = ((∑ i, (m i - k i) ^ 2 : ℤ) : ℝ) := by
      unfold distanceSquared
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, hz i]
    have hnn : 0 ≤ ∑ i, (m i - k i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hne : ∑ i, (m i - k i) ^ 2 ≠ 0 := by
      intro h0
      have : m = k := funext fun i ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h0 i
          (Finset.mem_univ i)
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      rw [this] at hm
      exact (Int.not_even_iff_odd.mpr hk) hm
    rw [hint]
    exact_mod_cast (by omega : 1 ≤ ∑ i, (m i - k i) ^ 2)
  · have : (4 : ℝ) ≤ n := by exact_mod_cast h4
    rw [max_eq_right (by linarith), hcast]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 1 / 2 ≤ |x i - z i| := by
      rw [hx i, abs_sub_comm]
      calc (1 / 2 : ℝ) = nearest (z i) := ((nearest_eq_half_iff _).mpr (hz i)).symm
        _ ≤ _ := round_le _ _
    rw [← sq_abs]
    nlinarith

/-! ## The main theorem and the explicit lists -/

/-- **Universal cold spots of `D_n` and `D_n*`.** For every `n ≥ 3` and every scale `a > 0` the
global minimizers of the Gaussian sum of `D_n` are exactly the deep holes of `D_n`, and likewise
for `D_n*`. -/
theorem universal_cold_spots (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a) (z : Coordinates n) :
    (ColdSpot (checkerboard n) a z ↔ DeepHole (checkerboard n) z) ∧
    (ColdSpot (dualCheckerboard n) a z ↔ DeepHole (dualCheckerboard n) z) :=
  ⟨(coldSpot_checkerboard_iff hn ha z).trans (deepHole_checkerboard_iff hn z).symm,
    (coldSpot_dualCheckerboard_iff (by omega) ha z).trans (deepHole_dualCheckerboard_iff z).symm⟩

/-- For even `n ≥ 2` the minimizers for `D_n*` are the points with all coordinates in `(1/2)ℤ`,
exactly half of them integers. -/
theorem coldSpot_dualCheckerboard_even {n : ℕ} (hn : 0 < n) (he : Even n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    ColdSpot (dualCheckerboard n) a z ↔
      (∀ i, ∃ k : ℤ, z i = k / 2) ∧ 2 * {i | ∃ k : ℤ, z i = k}.ncard = n := by
  rw [coldSpot_dualCheckerboard_iff hn ha]
  obtain ⟨h, rfl⟩ := he
  constructor
  · intro hz
    refine ⟨fun i ↦ ?_, by have := hz.1; omega⟩
    have h0 : {i | ∃ k : ℤ, z i = 1 / 4 + k / 2} = ∅ := by
      rw [← Set.ncard_eq_zero, hz.2.2]
      omega
    rcases signs_of_balanced ((balanced_cos_iff z).mpr hz) i with h1 | h1 | h1
    · obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h1
      exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
    · obtain ⟨k, hk⟩ := (cos_eq_neg_one_iff _).mp h1
      exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩
    · exact absurd ((cos_eq_zero_iff _).mp h1) (Set.eq_empty_iff_forall_notMem.mp h0 i)
  · rintro ⟨hz, hcard⟩
    have hsign : ∀ i, Real.cos (2 * Real.pi * z i) = 1 ∨ Real.cos (2 * Real.pi * z i) = -1 := by
      intro i
      obtain ⟨k, hk⟩ := hz i
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact Or.inl ((cos_eq_one_iff _).mpr ⟨j, by rw [hk]; push_cast; ring⟩)
      · exact Or.inr ((cos_eq_neg_one_iff _).mpr ⟨j, by rw [hk]; push_cast; ring⟩)
    have h0 : {i | Real.cos (2 * Real.pi * z i) = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun i (hi : _ = _) ↦ ?_
      rcases hsign i with h1 | h1 <;> rw [h1] at hi <;> norm_num at hi
    have hsum := (sums_of_signs fun i ↦ (hsign i).imp_right Or.inl).2.2
    rw [h0, Set.ncard_empty] at hsum
    simp only [cos_eq_one_iff, cos_eq_neg_one_iff] at hsum
    simp only [cos_eq_zero_iff] at h0
    rw [DualCheckerboardHole, h0, Set.ncard_empty]
    omega

/-- For odd `n` the minimizers for `D_n*` are the points with exactly one coordinate in
`1/4 + (1/2)ℤ`, exactly `(n - 1)/2` integer coordinates and exactly `(n - 1)/2` coordinates in
`1/2 + ℤ`. -/
theorem coldSpot_dualCheckerboard_odd {n : ℕ} (ho : Odd n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    ColdSpot (dualCheckerboard n) a z ↔
      {i | ∃ k : ℤ, z i = 1 / 4 + k / 2}.ncard = 1 ∧
      {i | ∃ k : ℤ, z i = k}.ncard = (n - 1) / 2 ∧
      {i | ∃ k : ℤ, z i = k + 1 / 2}.ncard = (n - 1) / 2 := by
  rw [coldSpot_dualCheckerboard_iff ho.pos ha]
  obtain ⟨h, rfl⟩ := ho
  rw [DualCheckerboardHole, show (2 * h + 1) / 2 = h by omega, show (2 * h + 1) % 2 = 1 by omega,
    show (2 * h + 1 - 1) / 2 = h by omega]
  tauto

/-- The minimizers for `D_3` (FCC) are the integer points with odd coordinate sum. -/
theorem coldSpot_checkerboard_three {a : ℝ} (ha : 0 < a) (z : Coordinates 3) :
    ColdSpot (checkerboard 3) a z ↔ ∃ m : Fin 3 → ℤ, Odd (∑ i, m i) ∧ ∀ i, z i = m i := by
  rw [coldSpot_checkerboard_iff le_rfl ha]
  simp [CheckerboardHole]

/-- The minimizers for `D_4` are the integer points with odd coordinate sum and the points with
all coordinates in `1/2 + ℤ`. -/
theorem coldSpot_checkerboard_four {a : ℝ} (ha : 0 < a) (z : Coordinates 4) :
    ColdSpot (checkerboard 4) a z ↔
      (∃ m : Fin 4 → ℤ, Odd (∑ i, m i) ∧ ∀ i, z i = m i) ∨ ∀ i, ∃ k : ℤ, z i = k + 1 / 2 := by
  rw [coldSpot_checkerboard_iff (by norm_num) ha]
  simp [CheckerboardHole]

/-- For `n ≥ 5` the minimizers for `D_n` are the points with all coordinates in `1/2 + ℤ`. -/
theorem coldSpot_checkerboard_ge_five {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    (z : Coordinates n) :
    ColdSpot (checkerboard n) a z ↔ ∀ i, ∃ k : ℤ, z i = k + 1 / 2 := by
  rw [coldSpot_checkerboard_iff (by omega) ha]
  simp only [CheckerboardHole, show ¬n ≤ 4 by omega, show 4 ≤ n by omega, false_and, false_or,
    true_and]

end BeterminColdSpots

theorem solution (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a)
    (z : Prove2MeCheckerboardColdSpots.Coordinates n) :
    (Prove2MeCheckerboardColdSpots.ColdSpot
        (Prove2MeCheckerboardColdSpots.checkerboard n) a z ↔
      Prove2MeCheckerboardColdSpots.DeepHole
        (Prove2MeCheckerboardColdSpots.checkerboard n) z) ∧
    (Prove2MeCheckerboardColdSpots.ColdSpot
        (Prove2MeCheckerboardColdSpots.dualCheckerboard n) a z ↔
      Prove2MeCheckerboardColdSpots.DeepHole
        (Prove2MeCheckerboardColdSpots.dualCheckerboard n) z) := by
  exact BeterminColdSpots.universal_cold_spots n hn a ha z
