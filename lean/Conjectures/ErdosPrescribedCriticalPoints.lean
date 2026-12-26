import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Erdős's question on prescribed critical points: the sharp radius `√3`

For every `n ≥ 1` and every list `x₁, …, xₙ` in the closed unit disk there is a polynomial `P`
with `P' = ∏ (X - xᵢ)` all of whose roots have modulus at most `√3`.  The roots can be taken
strictly inside that circle unless the list is an antipodal pair on the unit circle, and for
such a pair every cubic with those critical points has a root of modulus at least `√3`.

This follows sections 1–5 of `results/erdos-prescribed-critical-points/PROOF.md`.  The one
change of route is in section 5: Mathlib has no Rouché theorem, so the root count is replaced
by the maximum modulus principle applied to the quotient of the two reversed polynomials.
The large-degree appendix of the written proof is not formalized here.
-/

open Polynomial Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace ErdosPrescribedCriticalPoints

/-! ## A common point of a family of disks (section 2) -/

/-- The weighted mean square distance between unit vectors. -/
lemma sum_sum_weight_norm_sub_sq {κ : Type*} [Fintype κ] (w : κ → ℝ) (y : κ → ℂ)
    (hw : ∑ k, w k = 1) (hy : ∀ k, ‖y k‖ = 1) :
    ∑ k, ∑ l, w k * w l * ‖y k - y l‖ ^ 2 = 2 - 2 * ‖∑ k, w k • y k‖ ^ 2 := by
  have h2 : ‖∑ k, w k • y k‖ ^ 2 = ∑ k, ∑ l, w k * w l * ⟪y k, y l⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h1 : ∀ k l, w k * w l * ‖y k - y l‖ ^ 2
      = 2 * (w k * w l) - 2 * (w k * w l * ⟪y k, y l⟫) := by
    intro k l
    rw [norm_sub_sq_real, hy, hy]
    ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h2]
  simp only [← Finset.sum_mul, hw]
  ring

/-- The finite case of the common point lemma. -/
lemma exists_common_point_finset {ι : Type*} (u f : ι → ℂ) (d : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ‖f i - f j‖ ≤ (d i + d j) / 2 * ‖u i - u j‖) (s : Finset ι) :
    ∃ C : ℂ, ∀ i ∈ s, ‖C - f i‖ ≤ d i := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  set Φ : ℂ → ℝ := fun C => s.sup' hs fun i => ‖C - f i‖ / d i with hΦ
  have hcont : Continuous Φ := by
    refine Continuous.finset_sup'_apply hs fun i _ => ?_
    fun_prop
  obtain ⟨i0, hi0⟩ := hs
  have hco : Filter.Tendsto Φ (Filter.cocompact ℂ) Filter.atTop := by
    have h1 : Filter.Tendsto (fun C : ℂ => (‖C‖ + -‖f i0‖) / d i0)
        (Filter.cocompact ℂ) Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop).atTop_div_const
        (hd i0)
    refine Filter.tendsto_atTop_mono (fun C => ?_) h1
    refine le_trans ?_ (Finset.le_sup' (fun i => ‖C - f i‖ / d i) hi0)
    have := (hd i0).le
    have := norm_sub_norm_le C (f i0)
    exact div_le_div_of_nonneg_right (by linarith) (by assumption)
  obtain ⟨C0, hC0⟩ := hcont.exists_forall_le hco
  set T := Φ C0 with hT
  have hle : ∀ i ∈ s, ‖C0 - f i‖ / d i ≤ T := fun i hi =>
    Finset.le_sup' (fun i => ‖C0 - f i‖ / d i) hi
  by_cases hT1 : T ≤ 1
  · refine ⟨C0, fun i hi => ?_⟩
    have := (hle i hi).trans hT1
    rwa [div_le_one (hd i)] at this
  exfalso
  replace hT1 : 1 < T := not_le.1 hT1
  have hT0 : 0 < T := one_pos.trans hT1
  set A := s.filter fun i => ‖C0 - f i‖ / d i = T with hA
  set v : ι → ℂ := fun i => (T * d i)⁻¹ • (f i - C0) with hv
  have hfv : ∀ i, f i - C0 = (T * d i) • v i := fun i => by
    rw [hv]
    exact (smul_inv_smul₀ (mul_pos hT0 (hd i)).ne' _).symm
  have hv1 : ∀ i ∈ A, ‖v i‖ = 1 := by
    intro i hi
    have h1 := (Finset.mem_filter.1 hi).2
    rw [div_eq_iff (hd i).ne', norm_sub_rev] at h1
    simp only [hv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (mul_pos hT0 (hd i)), h1]
    exact inv_mul_cancel₀ (mul_pos hT0 (hd i)).ne'
  clear_value v
  clear hv
  have hAne : A.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' ⟨i0, hi0⟩ fun i => ‖C0 - f i‖ / d i
    exact ⟨i, Finset.mem_filter.2 ⟨hi, he.symm⟩⟩
  set K : Set ℂ := convexHull ℝ (v '' (A : Set ι)) with hK
  have h0K : (0 : ℂ) ∈ K := by
    by_contra h0
    have hKc : IsCompact K := (A.finite_toSet.image v).isCompact_convexHull ℝ
    have hKne : K.Nonempty := ((Finset.coe_nonempty.2 hAne).image v).convexHull
    obtain ⟨w, hwK, hwmin⟩ := hKc.exists_isMinOn hKne continuous_norm.continuousOn
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => h0 (e ▸ hwK)
    have hinf : ‖(0 : ℂ) - w‖ = ⨅ z : K, ‖(0 : ℂ) - z‖ := by
      have : Nonempty K := hKne.to_subtype
      simp only [zero_sub, norm_neg]
      refine le_antisymm (le_ciInf fun z => hwmin z.2) ?_
      exact ciInf_le (f := fun z : K => ‖(z : ℂ)‖)
        ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨w, hwK⟩
    have hsep := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hwK).1 hinf
    have hpos : ∀ i ∈ A, ‖w‖ ^ 2 ≤ ⟪v i, w⟫ := by
      intro i hi
      have := hsep (v i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm] at this
      linarith
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i ∈ s, ‖C0 + ε • w - f i‖ / d i < T := by
      rw [Filter.eventually_all_finset]
      intro i hi
      by_cases hiA : i ∈ A
      · have hlim : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 2 * T * d i :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by have := hd i; positivity))
        filter_upwards [hlim, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
        rw [div_lt_iff₀ (hd i)]
        have hTd : 0 < T * d i := mul_pos hT0 (hd i)
        have e : C0 + ε • w - f i = ε • w - (T * d i) • v i := by
          rw [← hfv i]; ring
        have hsq : ‖C0 + ε • w - f i‖ ^ 2 < (T * d i) ^ 2 := by
          rw [e, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
            real_inner_smul_right, hv1 i hiA, Real.norm_of_nonneg hε0.le,
            Real.norm_of_nonneg hTd.le, real_inner_comm]
          have h1 := mul_le_mul_of_nonneg_left (hpos i hiA) (mul_pos hε0 hTd).le
          have h2 : 0 < ε * ‖w‖ ^ 2 * (2 * T * d i - ε) := by
            have : 0 < 2 * T * d i - ε := by linarith
            positivity
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hTd.le hsq
      · have hlt : ‖C0 - f i‖ / d i < T :=
          lt_of_le_of_ne (hle i hi) fun e => hiA (Finset.mem_filter.2 ⟨hi, e⟩)
        have hc : Continuous fun ε : ℝ => ‖C0 + ε • w - f i‖ / d i := by fun_prop
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact nhdsWithin_le_nhds (this.eventually_lt_const hlt)
    obtain ⟨ε, hε⟩ := hev.exists
    have : Φ (C0 + ε • w) < T := (Finset.sup'_lt_iff _).2 hε
    exact absurd (hC0 (C0 + ε • w)) (not_le.2 this)
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h0K
  choose g hgA hgv using hz
  have hunit : ∀ k, ‖v (g k)‖ = 1 := fun k => hv1 _ (hgA k)
  have hpair : ∀ k l, T * ‖v (g k) - v (g l)‖ ≤ ‖u (g k) - u (g l)‖ := by
    intro k l
    set a := d (g k) with ha
    set b := d (g l) with hb
    have ha0 : 0 < a := hd _
    have hb0 : 0 < b := hd _
    have hf : f (g k) - f (g l) = T • (a • v (g k) - b • v (g l)) := by
      rw [smul_sub, smul_smul, smul_smul, ha, hb, ← hfv, ← hfv]
      ring
    have hgeo : (a + b) / 2 * ‖v (g k) - v (g l)‖ ≤ ‖a • v (g k) - b • v (g l)‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      have hc : |⟪v (g k), v (g l)⟫| ≤ 1 := by
        simpa [hunit] using abs_real_inner_le_norm (v (g k)) (v (g l))
      rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, hunit, hunit,
        Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hb0.le]
      have := (abs_le.1 hc).1
      nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ 1 + ⟪v (g k), v (g l)⟫)]
    have h1 : T * ((a + b) / 2 * ‖v (g k) - v (g l)‖) ≤ (a + b) / 2 * ‖u (g k) - u (g l)‖ := by
      refine le_trans ?_ (h (g k) (g l))
      rw [hf, norm_smul, Real.norm_of_nonneg hT0.le]
      exact mul_le_mul_of_nonneg_left hgeo hT0.le
    rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hzero : ∑ k, w k • v (g k) = 0 := by
    simpa only [hgv] using hsum
  have h1 := sum_sum_weight_norm_sub_sq w (fun k => v (g k)) hw1 hunit
  have h2 := sum_sum_weight_norm_sub_sq w (fun k => u (g k)) hw1 (fun k => hu _)
  rw [hzero, norm_zero] at h1
  have h3 : T ^ 2 * ∑ k, ∑ l, w k * w l * ‖v (g k) - v (g l)‖ ^ 2
      ≤ ∑ k, ∑ l, w k * w l * ‖u (g k) - u (g l)‖ ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    rw [mul_left_comm, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 _) (hw0 _))
    exact pow_le_pow_left₀ (by positivity) (hpair k l) 2
  rw [h1, h2] at h3
  nlinarith [sq_nonneg ‖∑ k, w k • u (g k)‖]

/-- **Common point lemma.**  Disks whose centres satisfy a chord condition against points of the
unit circle have a common point. -/
theorem exists_common_point {ι : Type*} (u f : ι → ℂ) (d : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ‖f i - f j‖ ≤ (d i + d j) / 2 * ‖u i - u j‖) :
    ∃ C : ℂ, ∀ i, ‖C - f i‖ ≤ d i := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i0⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have key : (Metric.closedBall (f i0) (d i0) ∩
      ⋂ i, Metric.closedBall (f i) (d i)).Nonempty := by
    refine (isCompact_closedBall _ _).inter_iInter_nonempty _
      (fun _ => Metric.isClosed_closedBall) fun s => ?_
    obtain ⟨C, hC⟩ := exists_common_point_finset u f d hu hd h (insert i0 s)
    refine ⟨C, ?_, Set.mem_iInter₂.2 fun i hi => ?_⟩
    · exact mem_closedBall_iff_norm.2 (hC _ (Finset.mem_insert_self _ _))
    · exact mem_closedBall_iff_norm.2 (hC _ (Finset.mem_insert_of_mem hi))
  obtain ⟨C, -, hC⟩ := key
  exact ⟨C, fun i => mem_closedBall_iff_norm.1 (Set.mem_iInter.1 hC i)⟩

/-! ## The disk case of the coincidence theorem (section 4) -/

/-- Value of a linear functional on a power of `1 + tX`, as a polynomial in `t`. -/
noncomputable def diag (L : ℂ[X] →ₗ[ℂ] ℂ) (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (L (X ^ k) * m.choose k) * X ^ k

lemma eval_diag (L : ℂ[X] →ₗ[ℂ] ℂ) (m : ℕ) (t : ℂ) :
    (diag L m).eval t = L ((1 + C t * X) ^ m) := by
  rw [add_comm (1 : ℂ[X]), add_pow, map_sum, diag, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (C t * X) ^ k * 1 ^ (m - k) * (m.choose k : ℂ[X])
      = (t ^ k * m.choose k : ℂ) • (X : ℂ[X]) ^ k := by
    rw [smul_eq_C_mul, mul_pow, one_pow, map_mul, map_pow, map_natCast]
    ring
  rw [this, map_smul, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
  ring

lemma natDegree_diag_le (L : ℂ[X] →ₗ[ℂ] ℂ) (m : ℕ) : (diag L m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

lemma eval_derivative_diag (L : ℂ[X] →ₗ[ℂ] ℂ) (m : ℕ) (t : ℂ) :
    (diag L (m + 1)).derivative.eval t = (m + 1) * L (X * (1 + C t * X) ^ m) := by
  have h1 : L (X * (1 + C t * X) ^ m) = (diag (L ∘ₗ LinearMap.mulLeft ℂ X) m).eval t := by
    rw [eval_diag]; rfl
  rw [h1, diag, diag, derivative_sum, Finset.sum_range_succ', eval_add, eval_finsetSum,
    eval_finsetSum, Finset.mul_sum]
  simp only [pow_zero, mul_one, derivative_C, eval_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : ((m + 1).choose (k + 1) : ℂ) * (k + 1) = (m + 1) * m.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, ← pow_succ',
    Nat.cast_add, Nat.cast_one]
  linear_combination (L (X ^ (k + 1)) * t ^ k) * hc

/-- One substitution preserves nonvanishing on the disk. -/
lemma substitution_ne_zero {r : ℝ} (g : ℂ[X]) (p : ℕ) (hp : g.natDegree ≤ p + 1)
    (hg : ∀ t : ℂ, ‖t‖ ≤ r → g.eval t ≠ 0) {t w : ℂ} (ht : ‖t‖ ≤ r) (hw : ‖w‖ ≤ r) :
    g.eval t + (w - t) * g.derivative.eval t / (p + 1) ≠ 0 := by
  intro h0
  have hgt := hg t ht
  have hp0 : (p + 1 : ℂ) ≠ 0 := by exact_mod_cast p.succ_ne_zero
  have htw : t ≠ w := by
    rintro rfl
    apply hgt
    simpa using h0
  have htw' : t - w ≠ 0 := sub_ne_zero.2 htw
  have hsplit : g.Splits := IsAlgClosed.splits g
  set m : Multiset ℂ := g.roots.map fun z => 1 / (t - z) with hm
  have hsum : (p + 1 : ℂ) * (1 / (t - w)) = m.sum := by
    rw [hm, ← hsplit.eval_derivative_div_eval_of_ne_zero hgt, mul_one_div,
      div_eq_div_iff htw' hgt]
    field_simp at h0
    linear_combination h0
  have hcard : m.card ≤ p + 1 := by
    rw [hm, Multiset.card_map]
    exact (card_roots' g).trans hp
  -- the concave function `Φ h = 1 - 2 Re (t h) - (r² - ‖t‖²) ‖h‖²`
  set c := r ^ 2 - ‖t‖ ^ 2 with hc
  have hc0 : 0 ≤ c := by
    have := pow_le_pow_left₀ (norm_nonneg t) ht 2
    linarith
  have hΦ : ∀ α : ℂ, t - α ≠ 0 →
      1 - 2 * (t * (1 / (t - α))).re - c * ‖1 / (t - α)‖ ^ 2
        = (‖α‖ ^ 2 - r ^ 2) / ‖t - α‖ ^ 2 := by
    intro α hα
    have hn : ‖t - α‖ ≠ 0 := norm_ne_zero_iff.2 hα
    have hre : (t * (1 / (t - α))).re = (t * conj (t - α)).re / ‖t - α‖ ^ 2 := by
      rw [one_div, inv_def, ← mul_assoc, re_mul_ofReal, normSq_eq_norm_sq, div_eq_mul_inv]
    have hexp : ‖α‖ ^ 2 = ‖t - α‖ ^ 2 - 2 * (t * conj (t - α)).re + ‖t‖ ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, mul_re, conj_re, conj_im, sub_re, sub_im]
      ring
    rw [hre, norm_div, norm_one, hexp, hc]
    field_simp
    ring
  have hroot : ∀ h ∈ m, 0 < 1 - 2 * (t * h).re - c * ‖h‖ ^ 2 := by
    intro h hh
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hh
    have hgα : g.eval α = 0 := isRoot_of_mem_roots hα
    have hαr : r < ‖α‖ := not_le.1 fun hle => hg α hle hgα
    have hne : t - α ≠ 0 := sub_ne_zero.2 fun e => hgt (e ▸ hgα)
    rw [hΦ α hne]
    have hr0 : 0 ≤ r := (norm_nonneg t).trans ht
    have := pow_lt_pow_left₀ hαr hr0 two_ne_zero
    have : 0 < ‖t - α‖ := norm_pos_iff.2 hne
    exact div_pos (by linarith) (by positivity)
  -- pad with zeros to `p + 1` points
  set m' := m + Multiset.replicate (p + 1 - m.card) 0 with hm'
  have hcard' : m'.card = p + 1 := by
    rw [hm', Multiset.card_add, Multiset.card_replicate]; omega
  have hsum' : m'.sum = (p + 1 : ℂ) * (1 / (t - w)) := by
    rw [hm', Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, hsum]
  have hpos' : ∀ h ∈ m', 0 < 1 - 2 * (t * h).re - c * ‖h‖ ^ 2 := by
    intro h hh
    rcases Multiset.mem_add.1 hh with hh | hh
    · exact hroot h hh
    · rw [Multiset.eq_of_mem_replicate hh]; simp
  have hlin : ∀ s : Multiset ℂ, (s.map fun h => 1 - 2 * (t * h).re - c * ‖h‖ ^ 2).sum
      = s.card - 2 * (t * s.sum).re - c * (s.map fun h => ‖h‖ ^ 2).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, mul_add,
        add_re, Nat.cast_add, Nat.cast_one]
      ring
  have hcs : ∀ s : Multiset ℂ, ‖s.sum‖ ^ 2 ≤ s.card * (s.map fun h => ‖h‖ ^ 2).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a s.sum) 2
      have h2 : 2 * ‖a‖ * ‖s.sum‖ ≤ s.card * ‖a‖ ^ 2 + (s.map fun h => ‖h‖ ^ 2).sum := by
        have hQ : 0 ≤ (s.map fun h => ‖h‖ ^ 2).sum :=
          Multiset.sum_nonneg fun y hy => by
            obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
            positivity
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        have := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 4 * ‖a‖ ^ 2)
        nlinarith [sq_nonneg (s.card * ‖a‖ ^ 2 - (s.map fun h => ‖h‖ ^ 2).sum)]
      nlinarith
  have htot : 0 < (m'.map fun h => 1 - 2 * (t * h).re - c * ‖h‖ ^ 2).sum := by
    have hne : m' ≠ 0 := by
      rw [← Multiset.card_pos, hcard']; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
    rw [hs, Multiset.map_cons, Multiset.sum_cons]
    refine add_pos_of_pos_of_nonneg (hpos' a ha) (Multiset.sum_nonneg fun y hy => ?_)
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact (hpos' z (hs ▸ Multiset.mem_cons_of_mem hz)).le
  have hQ := hcs m'
  rw [hlin, hcard'] at htot
  rw [hsum', hcard'] at hQ
  have h1p : (0 : ℝ) < p + 1 := by positivity
  have hnorm : ‖(p + 1 : ℂ)‖ = p + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  have hre : (t * ((p + 1 : ℂ) * (1 / (t - w)))).re = (p + 1) * (t * (1 / (t - w))).re := by
    rw [mul_left_comm, ← Nat.cast_add_one, ← ofReal_natCast, re_ofReal_mul, Nat.cast_add_one]
  rw [norm_mul, hnorm, mul_pow] at hQ
  rw [hsum', hre] at htot
  have hQ' : (p + 1) * ‖1 / (t - w)‖ ^ 2 ≤ (m'.map fun h => ‖h‖ ^ 2).sum := by
    refine le_of_mul_le_mul_left ?_ h1p
    push_cast at hQ
    linarith [show (p + 1 : ℝ) * ((p + 1) * ‖1 / (t - w)‖ ^ 2)
      = (p + 1) ^ 2 * ‖1 / (t - w)‖ ^ 2 by ring]
  have hw' := hΦ w htw'
  have hle0 : (‖w‖ ^ 2 - r ^ 2) / ‖t - w‖ ^ 2 ≤ 0 := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_left hQ' hc0
  have := mul_nonpos_of_nonneg_of_nonpos h1p.le (hw'.le.trans hle0)
  push_cast at htot
  nlinarith

/-- Coincidence theorem for a closed disk, for the symmetric multiaffine form
`(w₁, …, wₙ) ↦ L (∏ (1 + wⱼ X))`: nonvanishing on the diagonal implies nonvanishing. -/
theorem coincidence_ne_zero {r : ℝ} (hr : 0 ≤ r) (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ r)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (hL : ∀ t : ℂ, ‖t‖ ≤ r → L ((1 + C t * X) ^ s.card) ≠ 0) :
    L (s.map fun w => 1 + C w * X).prod ≠ 0 := by
  induction s using Multiset.induction_on generalizing L with
  | empty =>
    simpa using hL 0 (by simpa using hr)
  | cons w s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      (L ∘ₗ LinearMap.mulLeft ℂ (1 + C w * X)) fun t ht => ?_
    have hg : ∀ u : ℂ, ‖u‖ ≤ r → (diag L (s.card + 1)).eval u ≠ 0 := by
      intro u hu
      rw [eval_diag, ← Multiset.card_cons w]
      exact hL u hu
    have h := substitution_ne_zero _ _ (natDegree_diag_le L _) hg ht
      (hs w (Multiset.mem_cons_self _ _))
    have hp0 : (s.card + 1 : ℂ) ≠ 0 := by exact_mod_cast s.card.succ_ne_zero
    rw [eval_diag, eval_derivative_diag, mul_left_comm, mul_div_cancel_left₀ _ hp0,
      ← smul_eq_mul (w - t), ← map_smul, ← map_add] at h
    have e : (1 + C t * X) ^ (s.card + 1) + (w - t) • (X * (1 + C t * X) ^ s.card)
        = (1 + C w * X) * (1 + C t * X) ^ s.card := by
      rw [smul_eq_C_mul, map_sub]
      ring
    rwa [e] at h

/-- The normalized integral `S` of the written proof, equation (4). -/
noncomputable def S {n : ℕ} (w : Fin n → ℂ) : ℂ :=
  (n + 1) * ∫ t in (0 : ℝ)..1, ∏ j, ((t : ℂ) + (1 - t) * w j)

/-- The linear functional whose multiaffine form is `S`. -/
noncomputable def Sfun (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n + 1) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (n - k) * (1 - t) ^ k) • lcoeff ℂ k

lemma Sfun_apply (n : ℕ) (q : ℂ[X]) (hq : q.natDegree ≤ n) :
    Sfun n q = (n + 1) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * q.eval ((1 - (t : ℂ)) / t) := by
  have h1 : Sfun n q = (n + 1) * ∫ t in (0 : ℝ)..1,
      ∑ k ∈ Finset.range (n + 1), q.coeff k * ((t : ℂ) ^ (n - k) * (1 - t) ^ k) := by
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    simp only [Sfun, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : (t : ℂ) ^ n = t ^ (n - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [e, div_pow]
  field_simp

/-- Equation (5): the lower bound for `S` when all arguments lie in the disk of radius `r`. -/
theorem norm_S_ge {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (w : Fin n → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ r) : (1 - r ^ (n + 1)) / (1 + r) ≤ ‖S w‖ := by
  set s : Multiset ℂ := Finset.univ.val.map w with hs
  have hcard : s.card = n := by simp [hs]
  have hsr : ∀ z ∈ s, ‖z‖ ≤ r := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hw j
  set q := (s.map fun z => 1 + C z * X).prod with hq
  have hqprod : q = ∏ j, (1 + C (w j) * X) := by
    rw [hq, hs, Multiset.map_map]; rfl
  have hqdeg : q.natDegree ≤ n := by
    rw [hqprod]
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    compute_degree
  have hSq : Sfun n q = S w := by
    rw [Sfun_apply n q hqdeg, S]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have e : (t : ℂ) ^ n = ∏ _j : Fin n, (t : ℂ) := by simp
    rw [hqprod, eval_prod, e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
    field_simp
  -- coincidence: the value is attained on the diagonal
  obtain ⟨u, hu, huS⟩ : ∃ u : ℂ, ‖u‖ ≤ r ∧ Sfun n ((1 + C u * X) ^ n) = S w := by
    by_contra hne
    push Not at hne
    refine coincidence_ne_zero hr s hsr (Sfun n - S w • lcoeff ℂ 0) (fun t ht h0 => ?_) ?_
    · have h1 : ((1 + C t * X) ^ s.card).coeff 0 = 1 := by
        simp [coeff_zero_eq_eval_zero]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, lcoeff_apply, h1, smul_eq_mul, mul_one,
        sub_eq_zero, hcard] at h0
      exact hne t ht h0
    · have h1 : q.coeff 0 = 1 := by
        rw [coeff_zero_eq_eval_zero, hqprod, eval_prod]
        simp
      rw [← hq, LinearMap.sub_apply, LinearMap.smul_apply, lcoeff_apply, h1, smul_eq_mul,
        mul_one, hSq, sub_self]
  have hdeg : ((1 + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (1 + C u * X).natDegree ≤ 1 := by compute_degree
    simpa using Nat.mul_le_mul_left n this
  have hdiag : (1 - u) * S w = 1 - u ^ (n + 1) := by
    have h1 : Sfun n ((1 + C u * X) ^ n)
        = (n + 1) * ∫ t in (0 : ℝ)..1, ((t : ℂ) + (1 - t) * u) ^ n := by
      rw [Sfun_apply n _ hdeg]
      congr 1
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      rw [eval_pow, ← mul_pow]
      congr 1
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
      field_simp
    have h2 : ∫ t in (0 : ℝ)..1, (n + 1) * (1 - u) * ((t : ℂ) + (1 - t) * u) ^ n
        = 1 - u ^ (n + 1) := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((t : ℂ) + (1 - t) * u) ^ (n + 1))
          ((n + 1) * (1 - u) * ((t : ℂ) + (1 - t) * u) ^ n) t := by
        intro t
        have h0 : HasDerivAt (fun z : ℂ => z + (1 - z) * u) (1 - u) (t : ℂ) := by
          have := (hasDerivAt_id (t : ℂ)).add (((hasDerivAt_id (t : ℂ)).const_sub 1).mul_const u)
          exact this.congr_deriv (by ring)
        refine ((h0.pow (n + 1)).comp_ofReal).congr_deriv ?_
        rw [Nat.add_sub_cancel]
        push_cast
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    rw [← huS, h1, ← h2, intervalIntegral.integral_const_mul]
    ring
  have h1 : 1 - r ^ (n + 1) ≤ ‖1 - u ^ (n + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (u ^ (n + 1))
    rw [norm_one, norm_pow] at this
    have := pow_le_pow_left₀ (norm_nonneg u) hu (n + 1)
    linarith
  have h2 : ‖1 - u‖ ≤ 1 + r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith
  rw [div_le_iff₀ (by linarith)]
  rw [← hdiag, norm_mul, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-! ## Chords of the inner circle (section 3) and the numerical inequality (section 5) -/

/-- The radius `√3`. -/
noncomputable abbrev R : ℝ := Real.sqrt 3

/-- The inner radius `1/√3`. -/
noncomputable abbrev r : ℝ := R⁻¹

lemma R_sq : R ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma one_lt_R : 1 < R := by
  rw [R, Real.lt_sqrt zero_le_one]; norm_num

lemma R_pos : 0 < R := zero_lt_one.trans one_lt_R

lemma r_pos : 0 < r := inv_pos.2 R_pos

lemma r_lt_one : r < 1 := inv_lt_one_of_one_lt₀ one_lt_R

lemma r_sq : r ^ 2 = 1 / 3 := by rw [r, inv_pow, R_sq, one_div]

/-- The integral `M_n` of the written proof at `r² = 1/3`. -/
noncomputable def M (n : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, ((3 - s ^ 2) / 2) ^ (n / 2)

lemma base_ge_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ (3 - s ^ 2) / 2 := by
  have : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  linarith

/-- The chord inequality at a vertex, pointwise in `s`. -/
lemma vertex_pointwise (m l : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + r * s) ^ m * (1 - r * s) ^ m * ((1 + r * s) ^ l + (1 - r * s) ^ l) ≤
      ((3 - s ^ 2) / 2) ^ m *
        ((1 + r) ^ m * (1 - r) ^ m * ((1 + r) ^ l + (1 - r) ^ l)) := by
  have hr0 := r_pos
  have hr1 := r_lt_one
  have hp : (0 : ℝ) ≤ 1 + r := by linarith
  have hq : (0 : ℝ) ≤ 1 - r := by linarith
  have hrs : r * s ≤ r := mul_le_of_le_one_right hr0.le hs.2
  have hrs0 : 0 ≤ r * s := mul_nonneg hr0.le hs.1
  have e1 : (1 + r * s) ^ m * (1 - r * s) ^ m
      = ((3 - s ^ 2) / 2) ^ m * ((1 + r) ^ m * (1 - r) ^ m) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    linear_combination (((3 - s ^ 2) / 2) - s ^ 2) * r_sq
  have e2 : (1 + r * s) ^ l + (1 - r * s) ^ l ≤ (1 + r) ^ l + (1 - r) ^ l := by
    have hc := (convexOn_pow (𝕜 := ℝ) l).2
    have h1 := hc (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hq)
      (a := (1 + s) / 2) (b := (1 - s) / 2)
      (by linarith [hs.1]) (by linarith [hs.2]) (by ring)
    have h2 := hc (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hq)
      (a := (1 - s) / 2) (b := (1 + s) / 2)
      (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [show (1 + s) / 2 * (1 + r) + (1 - s) / 2 * (1 - r) = 1 + r * s by ring] at h1
    rw [show (1 - s) / 2 * (1 + r) + (1 + s) / 2 * (1 - r) = 1 - r * s by ring] at h2
    linarith
  rw [e1, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) ?_
  exact pow_nonneg (zero_le_one.trans (base_ge_one hs)) _

/-- The symmetrized vertex inequality. -/
lemma vertex_sym (k j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + r * s) ^ k * (1 - r * s) ^ j + (1 - r * s) ^ k * (1 + r * s) ^ j ≤
      ((3 - s ^ 2) / 2) ^ ((k + j) / 2) *
        ((1 + r) ^ k * (1 - r) ^ j + (1 - r) ^ k * (1 + r) ^ j) := by
  wlog hkj : k ≤ j generalizing k j
  · have := this j k (le_of_not_ge hkj)
    rw [add_comm j k] at this
    linear_combination this
  have hr0 := r_pos
  have hq : (0 : ℝ) ≤ 1 - r := by linarith [r_lt_one]
  have hpow : ((3 - s ^ 2) / 2) ^ k ≤ ((3 - s ^ 2) / 2) ^ ((k + j) / 2) :=
    pow_le_pow_right₀ (base_ge_one hs) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow (by positivity))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have := vertex_pointwise k l hs
  simp only [pow_add]
  linear_combination this

/-- The chord inequality at a vertex with `k` pairs of one type and `j` of the other. -/
lemma vertex (k j : ℕ) :
    2 * ∫ t in (0 : ℝ)..1, (1 + r * (1 - 2 * t)) ^ k * (1 - r * (1 - 2 * t)) ^ j ≤
      M (k + j) * ((1 + r) ^ k * (1 - r) ^ j + (1 - r) ^ k * (1 + r) ^ j) := by
  set h : ℝ → ℝ := fun s => (1 + r * s) ^ k * (1 - r * s) ^ j with hh
  have hcont : Continuous h := by rw [hh]; fun_prop
  have hneg : Continuous fun s => h (-s) := hcont.comp continuous_neg
  have e1 : 2 * ∫ t in (0 : ℝ)..1, h (1 - 2 * t) = ∫ s in (0 : ℝ)..1, (h s + h (-s)) := by
    rw [intervalIntegral.integral_comp_sub_mul h two_ne_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (two_ne_zero' ℝ), one_mul, intervalIntegral.integral_add
      (hcont.intervalIntegrable _ _) (hneg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg, add_comm, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    norm_num
  rw [e1, M, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hcont.add hneg).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  have := vertex_sym k j hs
  simpa only [hh, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add] using this

/-- Reduction to the vertices: each pair `(A, B)` lies in the cone spanned by `(p, q)` and
`(q, p)`, and the inequality is linear in each pair. -/
lemma chord_induction {ι : Type*} (s : Finset ι) {p q m : ℝ} (A B α β : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hβ : ∀ i ∈ s, 0 ≤ β i)
    (hA : ∀ i ∈ s, A i = α i * p + β i * q) (hB : ∀ i ∈ s, B i = α i * q + β i * p)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (cA cB : ℝ)
    (hv : ∀ k j, k + j = s.card →
      2 * (∫ t in (0 : ℝ)..1, φ t * (((1 - t) * p + t * q) ^ k * ((1 - t) * q + t * p) ^ j)) ≤
        m * (cA * (p ^ k * q ^ j) + cB * (q ^ k * p ^ j))) :
    2 * (∫ t in (0 : ℝ)..1, φ t * ∏ i ∈ s, ((1 - t) * A i + t * B i)) ≤
      m * (cA * ∏ i ∈ s, A i + cB * ∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on generalizing φ cA cB with
  | empty => simpa using hv 0 0 rfl
  | insert a s ha ih =>
    have hmem := Finset.mem_insert_self a s
    have sub : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have step : ∀ x y : ℝ, (x = p ∧ y = q) ∨ (x = q ∧ y = p) →
        2 * (∫ t in (0 : ℝ)..1, φ t * ((1 - t) * x + t * y) * ∏ i ∈ s, ((1 - t) * A i + t * B i))
          ≤ m * (cA * x * ∏ i ∈ s, A i + cB * y * ∏ i ∈ s, B i) := by
      intro x y hxy
      refine ih (fun i hi => hα i (sub i hi)) (fun i hi => hβ i (sub i hi))
        (fun i hi => hA i (sub i hi)) (fun i hi => hB i (sub i hi))
        (fun t => φ t * ((1 - t) * x + t * y)) (by fun_prop) (cA * x) (cB * y) fun k j hkj => ?_
      have hc : k + j + 1 = (insert a s).card := by
        rw [Finset.card_insert_of_notMem ha, hkj]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine le_of_eq_of_le ?_ ((hv (k + 1) j (by omega)).trans_eq (by ring))
        congr 1
        exact intervalIntegral.integral_congr fun t _ => by ring
      · refine le_of_eq_of_le ?_ ((hv k (j + 1) (by omega)).trans_eq (by ring))
        congr 1
        exact intervalIntegral.integral_congr fun t _ => by ring
    have h1 := mul_le_mul_of_nonneg_left (step p q (Or.inl ⟨rfl, rfl⟩)) (hα a hmem)
    have h2 := mul_le_mul_of_nonneg_left (step q p (Or.inr ⟨rfl, rfl⟩)) (hβ a hmem)
    simp only [Finset.prod_insert ha]
    have hi : ∀ x y : ℝ, IntervalIntegrable
        (fun t => φ t * ((1 - t) * x + t * y) * ∏ i ∈ s, ((1 - t) * A i + t * B i))
        MeasureTheory.volume 0 1 :=
      fun x y => Continuous.intervalIntegrable (by fun_prop) _ _
    have e : (∫ t in (0 : ℝ)..1,
          φ t * (((1 - t) * A a + t * B a) * ∏ i ∈ s, ((1 - t) * A i + t * B i)))
        = α a * (∫ t in (0 : ℝ)..1,
            φ t * ((1 - t) * p + t * q) * ∏ i ∈ s, ((1 - t) * A i + t * B i))
          + β a * ∫ t in (0 : ℝ)..1,
            φ t * ((1 - t) * q + t * p) * ∏ i ∈ s, ((1 - t) * A i + t * B i) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hi p q).const_mul _) ((hi q p).const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hA a hmem, hB a hmem]
      ring
    rw [e, hA a hmem, hB a hmem]
    linear_combination h1 + h2

/-- The scalar form of the chord estimate (2). -/
lemma chord_scalar {n : ℕ} (A B : Fin n → ℝ) (hA : ∀ i, A i ∈ Set.Icc (1 - r) (1 + r))
    (hB : ∀ i, B i ∈ Set.Icc (1 - r) (1 + r)) :
    2 * (∫ t in (0 : ℝ)..1, ∏ i, ((1 - t) * A i + t * B i)) ≤
      M n * (∏ i, A i + ∏ i, B i) := by
  have hr0 := r_pos
  have hr1 := r_lt_one
  set p := 1 + r with hp
  set q := 1 - r with hq
  have hq0 : 0 < q := by linarith
  have hD : 0 < p ^ 2 - q ^ 2 := by
    have : p ^ 2 - q ^ 2 = 4 * r := by rw [hp, hq]; ring
    linarith
  have hcone : ∀ x y : ℝ, x ∈ Set.Icc q p → y ∈ Set.Icc q p →
      0 ≤ (p * x - q * y) / (p ^ 2 - q ^ 2) := by
    intro x y hx hy
    have h1 := mul_le_mul_of_nonneg_left hx.1 (by linarith : 0 ≤ p)
    have h2 := mul_le_mul_of_nonneg_left hy.2 hq0.le
    exact div_nonneg (by linarith) hD.le
  have h := chord_induction Finset.univ (p := p) (q := q) (m := M n) A B
    (fun i => (p * A i - q * B i) / (p ^ 2 - q ^ 2))
    (fun i => (p * B i - q * A i) / (p ^ 2 - q ^ 2))
    (fun i _ => hcone _ _ (hA i) (hB i)) (fun i _ => hcone _ _ (hB i) (hA i))
    (fun i _ => by field_simp; ring) (fun i _ => by field_simp; ring)
    (fun _ => 1) continuous_const 1 1 (fun k j hkj => by
      rw [Finset.card_univ, Fintype.card_fin] at hkj
      subst hkj
      simp only [one_mul]
      refine le_of_eq_of_le ?_ (vertex k j)
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hp, hq]; ring)
  simpa using h

/-- `B_n` of section 5. -/
noncomputable def Bn (n : ℕ) : ℝ := (R - 1) * (R ^ (n + 1) - 1) / (n + 1)

lemma M_nonneg (n : ℕ) : 0 ≤ M n :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    pow_nonneg (zero_le_one.trans (base_ge_one hs)) _

lemma M_three : M 3 = 4 / 3 := by
  have e : (fun s : ℝ => ((3 - s ^ 2) / 2) ^ (3 / 2))
      = fun s => 3 / 2 - 1 / 2 * s ^ 2 := by
    funext s; norm_num; ring
  rw [M, e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

lemma M_four : M 4 = 9 / 5 := by
  have e : (fun s : ℝ => ((3 - s ^ 2) / 2) ^ (4 / 2))
      = fun s => 9 / 4 - 3 / 2 * s ^ 2 + 1 / 4 * s ^ 4 := by
    funext s; norm_num; ring
  rw [M, e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  norm_num

lemma M_add_two (n : ℕ) : M (n + 2) ≤ 3 / 2 * M n := by
  rw [M, M, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  rw [Nat.add_div_right _ two_pos, pow_succ']
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (base_ge_one hs)) _)
  nlinarith [sq_nonneg s]

lemma two_mul_Bn_le (n : ℕ) (hn : 3 ≤ n) : 2 * Bn n ≤ Bn (n + 2) := by
  have hR := one_lt_R
  have hy : 1 ≤ R ^ (n + 1) := one_le_pow₀ hR.le
  have e : R ^ (n + 2 + 1) = 3 * R ^ (n + 1) := by
    rw [show n + 2 + 1 = (n + 1) + 2 by ring, pow_add, R_sq, mul_comm]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Bn, Bn, e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : 2 * (R ^ (n + 1) - 1) * (n + 2 + 1) ≤ (3 * R ^ (n + 1) - 1) * (n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hy)]
  have := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hR.le)
  linear_combination this

theorem M_lt_Bn (n : ℕ) (hn : 3 ≤ n) : M n < Bn n := by
  have hR : R ^ 2 = 3 := R_sq
  have h1 : (173 : ℝ) / 100 < R := by
    rw [R, Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : R < 1733 / 1000 := by
    rw [R, Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : M 3 < Bn 3 := by
    have e : R ^ (3 + 1) = 9 := by
      rw [show 3 + 1 = 2 * 2 by rfl, pow_mul, hR]; norm_num
    rw [M_three, Bn, e]; push_cast; linarith
  have h4 : M 4 < Bn 4 := by
    have e : R ^ (4 + 1) = 9 * R := by
      rw [show 4 + 1 = 2 * 2 + 1 by rfl, pow_succ, pow_mul, hR]; norm_num
    rw [M_four, Bn, e]; push_cast; nlinarith
  have step : ∀ m, 3 ≤ m → M m < Bn m → M (m + 2) < Bn (m + 2) := by
    intro m hm h
    have := M_add_two m
    have := two_mul_Bn_le m hm
    have := M_nonneg m
    linarith
  have key : ∀ k, M (k + 3) < Bn (k + 3) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => exact h3
    | one => exact h4
    | more k ih _ => exact step (k + 3) (by omega) ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact key k

/-! ## The polynomials -/

variable {n : ℕ}

/-- The monic polynomial with the prescribed roots. -/
noncomputable def Q (x : Fin n → ℂ) : ℂ[X] := ∏ i, (X - C (x i))

/-- The primitive of `Q` vanishing at `0`. -/
noncomputable def F (x : Fin n → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Q x).coeff k / (k + 1)) * X ^ (k + 1)

lemma natDegree_Q (x : Fin n → ℂ) : (Q x).natDegree = n := by
  simp [Q, natDegree_finsetProd_X_sub_C_eq_card]

lemma monic_Q (x : Fin n → ℂ) : (Q x).Monic := monic_prod_X_sub_C _ _

lemma eval_Q (x : Fin n → ℂ) (z : ℂ) : (Q x).eval z = ∏ i, (z - x i) := by
  simp [Q, eval_prod]

lemma derivative_F (x : Fin n → ℂ) : (F x).derivative = Q x := by
  conv_rhs => rw [(Q x).as_sum_range_C_mul_X_pow, natDegree_Q]
  rw [F, derivative_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add_one, div_mul_cancel₀ _ hk]

lemma natDegree_F_le (x : Fin n → ℂ) : (F x).natDegree ≤ n + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have := Finset.mem_range.1 hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma coeff_F (x : Fin n → ℂ) : (F x).coeff (n + 1) = 1 / (n + 1) := by
  have h : (Q x).coeff n = 1 := by
    have := (monic_Q x).coeff_natDegree
    rwa [natDegree_Q] at this
  rw [F, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl, h]
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp

/-- Fundamental theorem of calculus along the segment from `a` to `b`. -/
lemma F_sub_F (x : Fin n → ℂ) (a b : ℂ) :
    (F x).eval b - (F x).eval a
      = (b - a) * ∫ t in (0 : ℝ)..1, ∏ i, ((a + t * (b - a)) - x i) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (F x).eval (a + t * (b - a)))
      ((b - a) * ∏ i, ((a + t * (b - a)) - x i)) t := by
    intro t
    have h0 : HasDerivAt (fun z : ℂ => a + z * (b - a)) (b - a) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a
    have := (((F x).hasDerivAt _).comp (t : ℂ) h0).comp_ofReal
    rw [derivative_F, eval_Q, mul_comm] at this
    exact this
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- `H(a) = ∏ |1 - conj xᵢ a|`. -/
noncomputable def H (x : Fin n → ℂ) (a : ℂ) : ℝ := ∏ i, ‖1 - conj (x i) * a‖

lemma factor_mem {x a : ℂ} (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = r) :
    ‖1 - conj x * a‖ ∈ Set.Icc (1 - r) (1 + r) := by
  have h : ‖conj x * a‖ ≤ r := by
    rw [norm_mul, RCLike.norm_conj, ha]
    exact mul_le_of_le_one_left r_pos.le hx
  constructor
  · have := norm_sub_norm_le 1 (conj x * a)
    rw [norm_one] at this; linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith

lemma norm_sub_le_factor {x a : ℂ} (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = r) :
    ‖a - x‖ ≤ ‖1 - conj x * a‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have e : ‖1 - conj x * a‖ ^ 2 - ‖a - x‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im, conj_re, conj_im, sub_re,
      sub_im, one_re, one_im]
    ring
  have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have h2 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ha ▸ r_lt_one.le)
  have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  linarith

/-- The chord estimate (2). -/
theorem chord (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) {a b : ℂ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) :
    ‖(F x).eval a - (F x).eval b‖ ≤ ‖a - b‖ / 2 * (H x a + H x b) * M n := by
  set A := fun i => ‖1 - conj (x i) * a‖ with hA
  set B := fun i => ‖1 - conj (x i) * b‖ with hB
  have h1 : ‖∫ t in (0 : ℝ)..1, ∏ i, ((a + t * (b - a)) - x i)‖
      ≤ ∫ t in (0 : ℝ)..1, ∏ i, ((1 - t) * A i + t * B i) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have e : a + t * (b - a) - x i = ((1 - t : ℝ) : ℂ) * (a - x i) + (t : ℂ) * (b - x i) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht1, Complex.norm_of_nonneg ht0]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le_factor (hx i) ha) ht1)
      (mul_le_mul_of_nonneg_left (norm_sub_le_factor (hx i) hb) ht0)
  have h2 := chord_scalar A B (fun i => factor_mem (hx i) ha) (fun i => factor_mem (hx i) hb)
  rw [norm_sub_rev, F_sub_F, norm_mul, norm_sub_rev b a]
  have e : ‖a - b‖ / 2 * (H x a + H x b) * M n = ‖a - b‖ * (M n * (H x a + H x b) / 2) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
  rw [H, H]
  linarith

/-- The single constant of equation (3). -/
theorem exists_constant (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ c : ℂ, ∀ a : ℂ, ‖a‖ = r → ‖(F x).eval a - c‖ ≤ r * M n * H x a := by
  have hM : 0 < M n := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_) zero_lt_one
    exact pow_pos (zero_lt_one.trans_le (base_ge_one ⟨hs.1.le, hs.2.le⟩)) _
  have hr := r_pos
  have hH : ∀ a : ℂ, ‖a‖ = r → 0 < H x a := fun a ha =>
    Finset.prod_pos fun i _ => (sub_pos.2 r_lt_one).trans_le (factor_mem (hx i) ha).1
  obtain ⟨c, hc⟩ := exists_common_point (ι := {a : ℂ // ‖a‖ = r})
    (fun a => a.1 / r) (fun a => (F x).eval a.1) (fun a => r * M n * H x a.1)
    (fun a => by rw [norm_div, Complex.norm_of_nonneg hr.le, a.2, div_self hr.ne'])
    (fun a => mul_pos (mul_pos hr hM) (hH _ a.2))
    (fun a b => by
      refine (chord x hx a.2 b.2).trans_eq ?_
      rw [← sub_div, norm_div, Complex.norm_of_nonneg hr.le]
      field_simp)
  exact ⟨c, fun a ha => by rw [norm_sub_rev]; exact hc ⟨a, ha⟩⟩

lemma G_eq (x : Fin n → ℂ) {z : ℂ} (hz : R ≤ ‖z‖) (hx : ∀ i, ‖x i‖ ≤ 1) :
    (F x).eval z - (F x).eval (z / 3)
      = (2 / 3) * z * (∏ i, (z - x i)) * S (fun i => (z / 3 - x i) / (z - x i)) / (n + 1) := by
  have hz1 : 1 < ‖z‖ := one_lt_R.trans_le hz
  have hne : ∀ i, z - x i ≠ 0 := fun i => sub_ne_zero.2 fun e => by
    have := hx i; rw [← e] at this; linarith
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [F_sub_F, S]
  have e : (∫ t in (0 : ℝ)..1, ∏ i, ((z / 3 + t * (z - z / 3)) - x i))
      = (∏ i, (z - x i)) * ∫ t in (0 : ℝ)..1,
          ∏ i, ((t : ℂ) + (1 - t) * ((z / 3 - x i) / (z - x i))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hne i
    field_simp
    ring
  rw [e]
  field_simp
  ring

lemma norm_w_le {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : R ≤ ‖z‖) : ‖(z / 3 - x) / (z - x)‖ ≤ r := by
  have hz1 : 1 < ‖z‖ := one_lt_R.trans_le hz
  have hne : z - x ≠ 0 := sub_ne_zero.2 fun e => by rw [← e] at hx; linarith
  have hpos : 0 < ‖z - x‖ := norm_pos_iff.2 hne
  rw [norm_div, div_le_iff₀ hpos]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg r_pos.le hpos.le) ?_
  have e : (1 / 3) * ‖z - x‖ ^ 2 - ‖z / 3 - x‖ ^ 2 = (2 / 3) * (‖z‖ ^ 2 / 3 - ‖x‖ ^ 2) := by
    have h3 : z / 3 = ((1 / 3 : ℝ) : ℂ) * z := by push_cast; ring
    rw [h3]
    simp only [← normSq_eq_norm_sq, normSq_apply, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
    ring
  have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have h2 : (3 : ℝ) ≤ ‖z‖ ^ 2 := R_sq ▸ pow_le_pow_left₀ R_pos.le hz 2
  rw [mul_pow, r_sq]
  linarith

lemma factor_boundary {x z : ℂ} (hz : ‖z‖ = R) : ‖z - x‖ = R * ‖1 - conj x * (z / 3)‖ := by
  have h : z * conj z = 3 := by
    rw [mul_conj, normSq_eq_norm_sq, hz, R_sq]; norm_num
  have e : z * conj (1 - conj x * (z / 3)) = z - x := by
    simp only [map_sub, map_one, map_mul, conj_conj, map_div₀, map_ofNat]
    linear_combination (-x / 3) * h
  rw [← e, norm_mul, RCLike.norm_conj, hz]

/-- Section 5 for `n ≥ 3`: some `F - c` has all its roots strictly inside `|z| < √3`. -/
theorem roots_lt_of_three_le (x : Fin n → ℂ) (hn : 3 ≤ n) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ c : ℂ, ∀ z : ℂ, (F x).eval z = c → ‖z‖ < R := by
  obtain ⟨c, hc⟩ := exists_constant x hx
  refine ⟨c, fun z hz => not_le.1 fun hzR => ?_⟩
  have hR := R_pos
  have hr := r_pos
  have hrR : r * R = 1 := inv_mul_cancel₀ hR.ne'
  set N := n + 1 with hN
  -- `G (w) = F w - F (w / 3)` and `E (w) = F (w / 3) - c`
  set F3 : ℂ[X] := (F x).comp (C (1 / 3) * X) with hF3
  set G : ℂ[X] := F x - F3 with hG
  set E : ℂ[X] := F3 - C c with hE
  have hF3eval : ∀ w, F3.eval w = (F x).eval (w / 3) := fun w => by
    rw [hF3, eval_comp, eval_mul, eval_C, eval_X, one_div_mul_eq_div]
  have hGeval : ∀ w, G.eval w = (F x).eval w - (F x).eval (w / 3) := fun w => by
    rw [hG, eval_sub, hF3eval]
  have hF3deg : F3.natDegree ≤ N := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (1 / 3 : ℂ) * X).natDegree ≤ 1 := by compute_degree
    simpa using Nat.mul_le_mul (natDegree_F_le x) h1
  have hGdeg : G.natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le (natDegree_F_le x) hF3deg)
  have hEdeg : E.natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le hF3deg (by simp))
  have hGlead : G.coeff N ≠ 0 := by
    have h3 : F3.coeff N = (F x).coeff N * (1 / 3) ^ N := by
      rw [hF3, comp_C_mul_X_coeff]
    rw [hG, coeff_sub, h3, coeff_F]
    have h1 : (1 : ℂ) / (n + 1) ≠ 0 := by
      refine one_div_ne_zero ?_
      exact_mod_cast n.succ_ne_zero
    have h2 : (1 - (1 / 3 : ℂ) ^ N) ≠ 0 := by
      refine sub_ne_zero.2 fun e => ?_
      have := congrArg norm e
      rw [norm_one, norm_pow] at this
      have h4 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      rw [h4] at this
      have := pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (show N ≠ 0 by omega)
      linarith
    have := mul_ne_zero h1 h2
    rwa [mul_sub, mul_one] at this
  -- the lower bound for `G` outside and on the circle
  have hSpos : 0 < (1 - r ^ N) / (1 + r) :=
    div_pos (sub_pos.2 (pow_lt_one₀ hr.le r_lt_one (Nat.succ_ne_zero n))) (by linarith)
  have hS : ∀ w : ℂ, R ≤ ‖w‖ →
      (1 - r ^ N) / (1 + r) ≤ ‖S (fun i => (w / 3 - x i) / (w - x i))‖ := fun w hw =>
    norm_S_ge hr.le _ fun i => norm_w_le (hx i) hw
  have hGne : ∀ w : ℂ, R ≤ ‖w‖ → G.eval w ≠ 0 := by
    intro w hw
    have hw1 : 1 < ‖w‖ := one_lt_R.trans_le hw
    have hprod : (∏ i, (w - x i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      sub_ne_zero.2 fun e => by have := hx i; rw [← e] at this; linarith
    rw [hGeval, G_eq x hw hx]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (norm_pos_iff.1 (zero_lt_one.trans hw1))) hprod) ?_) (by exact_mod_cast n.succ_ne_zero)
    exact norm_pos_iff.1 (hSpos.trans_le (hS w hw))
  -- on the circle `‖E‖ ≤ (M_n / B_n) ‖G‖`
  have hMB := M_lt_Bn n hn
  have hBpos : 0 < Bn n := (M_nonneg n).trans_lt hMB
  set θ := M n / Bn n with hθ
  have hθ1 : θ < 1 := (div_lt_one hBpos).2 hMB
  have hθ0 : 0 ≤ θ := div_nonneg (M_nonneg n) hBpos.le
  have hbd : ∀ w : ℂ, ‖w‖ = R → ‖E.eval w‖ ≤ θ * ‖G.eval w‖ := by
    intro w hw
    have ha : ‖w / 3‖ = r := by
      rw [norm_div, hw, show ‖(3 : ℂ)‖ = 3 by norm_num, r, ← R_sq]
      field_simp
    have hE1 : ‖E.eval w‖ ≤ r * M n * H x (w / 3) := by
      rw [hE, eval_sub, eval_C, hF3eval]
      exact hc _ ha
    have hHpos : 0 ≤ H x (w / 3) := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hQ : ‖∏ i, (w - x i)‖ = R ^ n * H x (w / 3) := by
      rw [norm_prod, H]
      simp only [factor_boundary hw]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hG1 : r * Bn n * H x (w / 3) ≤ ‖G.eval w‖ := by
      have h1 := hS w hw.ge
      have hn1 : ‖(n + 1 : ℂ)‖ = n + 1 := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      rw [hGeval, G_eq x hw.ge hx, norm_div, norm_mul, norm_mul, norm_mul, hQ, hn1, hw,
        show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
      have e : r * Bn n * H x (w / 3)
          = 2 / 3 * R * (R ^ n * H x (w / 3)) * ((1 - r ^ N) / (1 + r)) / (n + 1) := by
        have hrR' : r = R⁻¹ := rfl
        have hN' : r ^ N = (R ^ N)⁻¹ := by rw [hrR', inv_pow]
        have hRN : R ^ n * R = R ^ N := by rw [hN, pow_succ]
        have hR1 : R + 1 ≠ 0 := by linarith
        have hRN0 : R ^ N ≠ 0 := pow_ne_zero _ hR.ne'
        rw [Bn, ← hN, hN', hrR']
        rw [show 2 / 3 * R * (R ^ n * H x (w / 3)) = 2 / 3 * R ^ N * H x (w / 3) by
          rw [← hRN]; ring]
        field_simp
        linear_combination (H x (w / 3) * (R ^ N - 1)) * R_sq
      rw [e]
      gcongr
    have h2 : θ * (r * Bn n * H x (w / 3)) = r * M n * H x (w / 3) := by
      rw [hθ]; field_simp
    exact hE1.trans (h2 ▸ mul_le_mul_of_nonneg_left hG1 hθ0)
  -- maximum modulus for the quotient of the reversed polynomials
  set G' := reflect N G with hG'
  set E' := reflect N E with hE'
  have hrev : ∀ (p : ℂ[X]), p.natDegree ≤ N → ∀ u : ℂ, u ≠ 0 →
      (reflect N p).eval u = u ^ N * p.eval u⁻¹ := by
    intro p hp u hu
    let := invertibleOfNonzero (inv_ne_zero hu)
    have h := eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ N p hp
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
    rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  have hinv : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ r → R ≤ ‖u⁻¹‖ := by
    intro u hu hur
    rw [norm_inv]
    have := inv_anti₀ (norm_pos_iff.2 hu) hur
    rwa [r, inv_inv] at this
  have hG'ne : ∀ u : ℂ, ‖u‖ ≤ r → G'.eval u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [hG', ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
      exact hGlead
    · rw [hG', hrev G hGdeg u hu0]
      exact mul_ne_zero (pow_ne_zero _ hu0) (hGne _ (hinv u hu0 hu))
  set f : ℂ → ℂ := fun u => E'.eval u / G'.eval u with hf
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun u hu => ?_
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff] at hu
    exact ((E'.differentiableAt).div G'.differentiableAt (hG'ne u hu)).differentiableWithinAt
  have hfr : ∀ u ∈ frontier (Metric.ball (0 : ℂ) r), ‖f u‖ ≤ θ := by
    intro u hu
    rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ hr)
    have hui : ‖u⁻¹‖ = R := by rw [norm_inv, hu, r, inv_inv]
    rw [hf]
    simp only []
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hG'ne u hu.le)), hG', hE', hrev G hGdeg u hu0,
      hrev E hEdeg u hu0, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hbd _ hui) (norm_nonneg _)
  -- conclude at `u = 1 / z`
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hzR)
  have hu : ‖z⁻¹‖ ≤ r := by
    rw [norm_inv]; exact inv_anti₀ hR hzR
  have hmax : ‖f z⁻¹‖ ≤ θ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfr ?_
    rwa [closure_ball _ hr.ne', mem_closedBall_zero_iff]
  have hsum : G.eval z + E.eval z = 0 := by
    rw [hG, hE, eval_sub, eval_sub, eval_C, hz]; ring
  have hfz : f z⁻¹ = -1 := by
    have hz0' : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have h1 := hG'ne _ hu
    rw [hf]
    simp only []
    rw [div_eq_iff h1, hG', hE', hrev G hGdeg _ hz0', hrev E hEdeg _ hz0', inv_inv]
    linear_combination (z⁻¹ ^ N) * hsum
  rw [hfz, norm_neg, norm_one] at hmax
  linarith

/-! ## Degrees one and two (section 1) and the theorem -/

/-- The list consists of two antipodal points of the unit circle. -/
def IsAntipodalPair (x : Fin n → ℂ) : Prop :=
  n = 2 ∧ (∀ i, ‖x i‖ = 1) ∧ ∑ i, x i = 0

/-- Section 1: the quadratic and cubic cases. -/
lemma small_degree (x : Fin n → ℂ) (hn : 1 ≤ n) (hn2 : n ≤ 2) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ P : ℂ[X], P.natDegree = n + 1 ∧ P.derivative = Q x ∧
      (∀ z, P.IsRoot z → ‖z‖ ≤ R) ∧ (¬ IsAntipodalPair x → ∀ z, P.IsRoot z → ‖z‖ < R) := by
  have hR := one_lt_R
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · have key : ∀ z, (C (1 / 2 : ℂ) * (X - C (x 0)) ^ 2).IsRoot z → ‖z‖ < R := by
      intro z hz
      rw [IsRoot.def, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C] at hz
      have : z = x 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · norm_num at h
        · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      rw [this]
      exact (hx 0).trans_lt hR
    refine ⟨C (1 / 2 : ℂ) * (X - C (x 0)) ^ 2, ?_, ?_, fun z hz => (key z hz).le, fun _ => key⟩
    · rw [natDegree_C_mul (by norm_num), natDegree_pow, natDegree_X_sub_C]
    · rw [Q, Fin.prod_univ_one, derivative_C_mul, derivative_X_sub_C_sq, ← mul_assoc, ← C_mul]
      norm_num
  · set b := (x 0 + x 1) / 2 with hb
    set d := (x 0 - x 1) / 2 with hd
    set P : ℂ[X] := C (1 / 3 : ℂ) * (X - C b) ^ 3 - C (d ^ 2) * (X - C b) with hP
    have h0 : x 0 = b + d := by rw [hb, hd]; ring
    have h1 : x 1 = b - d := by rw [hb, hd]; ring
    have hdeg : P.natDegree = 2 + 1 := by
      rw [hP, natDegree_sub_eq_left_of_natDegree_lt]
      · rw [natDegree_C_mul (by norm_num), natDegree_pow, natDegree_X_sub_C]
      · refine (natDegree_C_mul_le _ _).trans_lt ?_
        rw [natDegree_X_sub_C, natDegree_C_mul (by norm_num), natDegree_pow, natDegree_X_sub_C]
        norm_num
    have hder : P.derivative = Q x := by
      have h3 : C (1 / 3 : ℂ) * C 3 = 1 := by rw [← C_mul]; norm_num
      have e : P.derivative = (X - C b) ^ 2 - C (d ^ 2) := by
        rw [hP, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_X_sub_C_pow,
          derivative_X_sub_C, mul_one, ← mul_assoc]
        rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, h3, one_mul]
      rw [e, Q, Fin.prod_univ_two, h0, h1, map_add, map_sub, map_pow]
      ring
    -- the two outer roots
    set α := (1 + R) / 2 with hα
    set β := (R - 1) / 2 with hβ
    have hα0 : 0 < α := by rw [hα]; linarith
    have hβ0 : 0 < β := by rw [hβ]; linarith
    have hαβ : α + β = R := by rw [hα, hβ]; ring
    have pair : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ‖(α : ℂ) * u - β * v‖ ≤ R ∧
        (¬ (‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = 0) → ‖(α : ℂ) * u - β * v‖ < R) := by
      intro u v hu hv
      have e1 : ‖(α : ℂ) * u‖ = α * ‖u‖ := by rw [norm_mul, Complex.norm_of_nonneg hα0.le]
      have e2 : ‖(β : ℂ) * v‖ = β * ‖v‖ := by rw [norm_mul, Complex.norm_of_nonneg hβ0.le]
      have tri : ‖(α : ℂ) * u - β * v‖ ≤ α * ‖u‖ + β * ‖v‖ := e1 ▸ e2 ▸ norm_sub_le _ _
      have hu' := mul_le_mul_of_nonneg_left hu hα0.le
      have hv' := mul_le_mul_of_nonneg_left hv hβ0.le
      refine ⟨by linarith, fun hne => ?_⟩
      rcases hu.lt_or_eq with hu1 | hu1
      · have := mul_lt_mul_of_pos_left hu1 hα0; linarith
      rcases hv.lt_or_eq with hv1 | hv1
      · have := mul_lt_mul_of_pos_left hv1 hβ0; linarith
      have huv : u + v ≠ 0 := fun h => hne ⟨hu1, hv1, h⟩
      have hc : 0 < ‖u + v‖ ^ 2 := pow_pos (norm_pos_iff.2 huv) 2
      rw [norm_add_sq_real, hu1, hv1] at hc
      refine lt_of_pow_lt_pow_left₀ 2 R_pos.le ?_
      have e3 : (α : ℂ) * u = α • u := (real_smul).symm
      have e4 : (β : ℂ) * v = β • v := (real_smul).symm
      rw [norm_sub_sq_real, e1, e2, e3, e4, real_inner_smul_left, real_inner_smul_right,
        hu1, hv1, ← hαβ]
      nlinarith [mul_pos hα0 hβ0]
    have roots : ∀ z, P.IsRoot z → z = b ∨ z = α * x 0 - β * x 1 ∨ z = α * x 1 - β * x 0 := by
      intro z hz
      have hRc : (R : ℂ) ^ 2 = 3 := by exact_mod_cast R_sq
      have hz' : (z - b) * (z - (α * x 0 - β * x 1)) * (z - (α * x 1 - β * x 0)) = 0 := by
        rw [IsRoot.def, hP] at hz
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hz
        have e1 : (α : ℂ) * x 0 - β * x 1 = b + R * d := by
          rw [h0, h1, hα, hβ]; push_cast; ring
        have e2 : (α : ℂ) * x 1 - β * x 0 = b - R * d := by
          rw [h0, h1, hα, hβ]; push_cast; ring
        rw [e1, e2]
        linear_combination 3 * hz - (z - b) * d ^ 2 * hRc
      rcases mul_eq_zero.1 hz' with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl (sub_eq_zero.1 h)
        · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h))
    have hbR : ‖b‖ < R := by
      refine lt_of_le_of_lt ?_ hR
      rw [hb, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := norm_add_le (x 0) (x 1)
      linarith [hx 0, hx 1]
    refine ⟨P, hdeg, hder, fun z hz => ?_, fun hanti z hz => ?_⟩
    · rcases roots z hz with rfl | rfl | rfl
      exacts [hbR.le, (pair _ _ (hx 0) (hx 1)).1, (pair _ _ (hx 1) (hx 0)).1]
    · have hno : ¬ (‖x 0‖ = 1 ∧ ‖x 1‖ = 1 ∧ x 0 + x 1 = 0) := by
        rintro ⟨a, b', c⟩
        exact hanti ⟨rfl, Fin.forall_fin_two.2 ⟨a, b'⟩, by rwa [Fin.sum_univ_two]⟩
      rcases roots z hz with rfl | rfl | rfl
      · exact hbR
      · exact (pair _ _ (hx 0) (hx 1)).2 hno
      · refine (pair _ _ (hx 1) (hx 0)).2 fun ⟨a, b', c⟩ => hno ⟨b', a, by rwa [add_comm]⟩

/-- **Theorem (upper bound).**  Every list of `n ≥ 1` points of the closed unit disk is the list of
critical points, with multiplicity, of a polynomial of degree `n + 1` with all roots of modulus at
most `√3`; the roots can be kept strictly inside unless the list is an antipodal unit pair. -/
theorem exists_polynomial_roots_le_sqrt_three (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ P : ℂ[X], P.natDegree = n + 1 ∧ P.derivative = ∏ i, (X - C (x i)) ∧
      (∀ z, P.IsRoot z → ‖z‖ ≤ Real.sqrt 3) ∧
      (¬ IsAntipodalPair x → ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3) := by
  by_cases hn2 : n ≤ 2
  · exact small_degree x hn hn2 hx
  obtain ⟨c, hc⟩ := roots_lt_of_three_le x (by omega) hx
  have key : ∀ z, (F x - C c).IsRoot z → ‖z‖ < R := fun z hz =>
    hc z (sub_eq_zero.1 (by simpa using hz))
  refine ⟨F x - C c, ?_, ?_, fun z hz => (key z hz).le, fun _ => key⟩
  · rw [natDegree_sub_C]
    refine le_antisymm (natDegree_F_le x) (le_natDegree_of_ne_zero ?_)
    rw [coeff_F]
    exact one_div_ne_zero (by exact_mod_cast n.succ_ne_zero)
  · rw [derivative_sub, derivative_C, sub_zero, derivative_F, Q]

/-- **Theorem (sharpness).**  For an antipodal pair `a, -a` of the unit circle, every cubic with
these critical points has a root of modulus at least `√3`. -/
theorem exists_root_norm_ge_sqrt_three (a : ℂ) (ha : ‖a‖ = 1) (P : ℂ[X])
    (hP : P.natDegree = 3) (h1 : P.derivative.eval a = 0) (h2 : P.derivative.eval (-a) = 0) :
    ∃ z, P.IsRoot z ∧ Real.sqrt 3 ≤ ‖z‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
  -- `P' = k (X² - a²)`
  have hder : P.derivative = C (P.derivative.coeff 2) * (X ^ 2 - C (a ^ 2)) := by
    have hle : P.derivative.natDegree ≤ 2 := (natDegree_derivative_le P).trans (by omega)
    set k := P.derivative.coeff 2 with hk
    have e := P.derivative.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, ← hk] at e
    rw [e] at h1 h2
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h1 h2
    have hc1 : P.derivative.coeff 1 = 0 := by
      have : P.derivative.coeff 1 * (2 * a) = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero two_ne_zero ha0)
    have hc0 : P.derivative.coeff 0 = -(k * a ^ 2) := by
      linear_combination h1 - a * hc1
    rw [e, hc1, hc0]
    simp only [map_zero, zero_mul, add_zero, map_neg, map_mul]
    ring
  set k := P.derivative.coeff 2 with hk
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hder
    have := derivative_eq_zero.1 hder
    omega
  have hform : P = C (k / 3) * (X ^ 3 - C (3 * a ^ 2) * X) + C (P.coeff 0) := by
    have h3 : C (k / 3) * C 3 = C k := by rw [← C_mul]; congr 1; ring
    have hd : (P - C (k / 3) * (X ^ 3 - C (3 * a ^ 2) * X)).derivative = 0 := by
      rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_X_pow, derivative_C_mul,
        derivative_X, hder]
      rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, show 3 - 1 = 2 by rfl, map_mul]
      linear_combination (-(X ^ 2 - C (a ^ 2))) * h3
    have h := eq_C_of_derivative_eq_zero hd
    have h0 : (P - C (k / 3) * (X ^ 3 - C (3 * a ^ 2) * X)).coeff 0 = P.coeff 0 := by
      simp [coeff_zero_eq_eval_zero]
    rw [h0, sub_eq_iff_eq_add] at h
    rw [add_comm]; exact h
  set c := 3 * P.coeff 0 / (k * a ^ 3) with hc
  have hroot : ∀ v : ℂ, v ^ 3 - 3 * v + c = 0 → P.IsRoot (a * v) := by
    intro v hv
    have e : P.eval (a * v) = k * a ^ 3 / 3 * (v ^ 3 - 3 * v + c) := by
      conv_lhs => rw [hform]
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X]
      rw [hc]
      field_simp
    rw [IsRoot.def, e, hv, mul_zero]
  -- the three roots of `v³ - 3v + c`
  obtain ⟨v1, hv1⟩ : ∃ v : ℂ, v ^ 3 - 3 * v + c = 0 := by
    have hdeg : (X ^ 3 - C 3 * X + C c : ℂ[X]).degree = 3 := by compute_degree!
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (X ^ 3 - C 3 * X + C c : ℂ[X])
      (by rw [hdeg]; decide)
    exact ⟨v, by simpa using hv⟩
  obtain ⟨v2, hv2⟩ : ∃ v : ℂ, v ^ 2 + v1 * v + (v1 ^ 2 - 3) = 0 := by
    have hdeg : (X ^ 2 + C v1 * X + C (v1 ^ 2 - 3) : ℂ[X]).degree = 2 := by compute_degree!
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (X ^ 2 + C v1 * X + C (v1 ^ 2 - 3) : ℂ[X])
      (by rw [hdeg]; decide)
    exact ⟨v, by simpa using hv⟩
  set v3 := -v1 - v2 with hv3def
  have hv2' : v2 ^ 3 - 3 * v2 + c = 0 := by linear_combination hv1 + (v2 - v1) * hv2
  have hv3' : v3 ^ 3 - 3 * v3 + c = 0 := by
    rw [hv3def]; linear_combination hv1 + (-v1 - v2 - v1) * hv2
  have hsq : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 6 := by
    rw [hv3def]; linear_combination 2 * hv2
  by_contra hcon
  push Not at hcon
  have small : ∀ v : ℂ, v ^ 3 - 3 * v + c = 0 → v.re ^ 2 < 3 := by
    intro v hv
    have h := hcon _ (hroot v hv)
    rw [norm_mul, ha, one_mul] at h
    have h' := pow_lt_pow_left₀ h (norm_nonneg v) two_ne_zero
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← normSq_eq_norm_sq, normSq_apply] at h'
    nlinarith [mul_self_nonneg v.im]
  have s1 := small v1 hv1
  have s2 := small v2 hv2'
  have s3 := small v3 hv3'
  have hsum : v3.re = -v1.re - v2.re := by simp [hv3def]
  have hre : 6 ≤ v1.re ^ 2 + v2.re ^ 2 + v3.re ^ 2 := by
    have h := congrArg Complex.re hsq
    simp only [add_re, pow_two, mul_re] at h
    rw [show (6 : ℂ).re = 6 by norm_num] at h
    nlinarith [mul_self_nonneg v1.im, mul_self_nonneg v2.im, mul_self_nonneg v3.im]
  rw [hsum] at hre s3
  rcases le_total 0 (v1.re * v2.re) with h | h
  · nlinarith
  rcases le_total 0 (v2.re * (-v1.re - v2.re)) with h' | h'
  · nlinarith
  rcases le_total 0 (v1.re * (-v1.re - v2.re)) with h'' | h''
  · nlinarith
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h' h'', mul_nonpos_of_nonpos_of_nonneg h
    (sq_nonneg (-v1.re - v2.re))]

/-- Strict inclusion of the roots in `|z| < √3` is achievable exactly when the list is not an
antipodal pair of unit points, even under the pointwise conditions `P'(xᵢ) = 0`. -/
theorem exists_strict_iff (hn : 1 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    (∃ P : ℂ[X], P.natDegree = n + 1 ∧ (∀ i, P.derivative.eval (x i) = 0) ∧
      ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3) ↔ ¬ IsAntipodalPair x := by
  constructor
  · rintro ⟨P, hdeg, hcrit, hroot⟩ ⟨rfl, h1, h0⟩
    rw [Fin.sum_univ_two] at h0
    have h01 : x 1 = -x 0 := by linear_combination h0
    obtain ⟨z, hz, hzn⟩ := exists_root_norm_ge_sqrt_three (x 0) (h1 0) P hdeg (hcrit 0)
      (h01 ▸ hcrit 1)
    exact absurd (hroot z hz) (not_lt.2 hzn)
  · intro h
    obtain ⟨P, hdeg, hder, -, hstrict⟩ := exists_polynomial_roots_le_sqrt_three hn x hx
    refine ⟨P, hdeg, fun i => ?_, hstrict h⟩
    rw [hder, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The property of the radius asked for in the question (pointwise critical point conditions). -/
def IsUniformRadius (R : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ∃ P : Polynomial ℂ, P.natDegree = n + 1 ∧
      (∀ w : ℂ, P.IsRoot w → ‖w‖ ≤ R) ∧
      ∀ i, P.derivative.eval (z i) = 0

/-- **The sharp radius is `√3`.** -/
theorem sharp_uniform_radius : IsLeast {R : ℝ | IsUniformRadius R} (Real.sqrt 3) := by
  constructor
  · intro n hn z hz
    obtain ⟨P, hdeg, hder, hroot, -⟩ := exists_polynomial_roots_le_sqrt_three hn z hz
    refine ⟨P, hdeg, hroot, fun i => ?_⟩
    rw [hder, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · intro ρ hρ
    obtain ⟨P, hdeg, hroot, hcrit⟩ := hρ 2 one_le_two ![1, -1] (by
      intro i; fin_cases i <;> simp)
    obtain ⟨z, hz, hzn⟩ := exists_root_norm_ge_sqrt_three 1 norm_one P hdeg
      (by simpa using hcrit 0) (by simpa using hcrit 1)
    exact hzn.trans (hroot z hz)

end ErdosPrescribedCriticalPoints
