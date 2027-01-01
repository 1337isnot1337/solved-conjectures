import Conjectures.ErdosReddyRational.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Newman–Gonchar estimate and the degree needed to follow an increase

`gonchar_estimate` is (7): for a nonzero rational function `P/Q` of degree at most `n` and
every real `c`, `∫₀^∞ |log‖r(c+t)‖ - log‖r(c-t)‖| dt/t ≤ π² n`.
`obstruction` is (8).
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped ENNReal Real

namespace ErdosReddyRational

lemma hasSum_inv_odd_sq : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have := h.mul_left (1 / 4 : ℝ)
    rw [show (1 / 4 : ℝ) * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at this
    refine this.congr_fun fun k => ?_
    push_cast
    ring
  have ho : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    h.summable.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
      simpa using hab
  have := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho.hasSum).unique h
  have e : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  exact e ▸ ho.hasSum

/-- `∫₀¹ log((1+v)/(1-v)) dv/v ≤ π²/4`. -/
lemma lintegral_log_ratio_le :
    ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (1 + v) - Real.log (1 - v)) / v)
      ≤ ENNReal.ofReal (π ^ 2 / 4) := by
  have hser : ∀ v ∈ Ioo (0 : ℝ) 1, HasSum (fun k : ℕ => 2 / (2 * k + 1) * v ^ (2 * k))
      ((Real.log (1 + v) - Real.log (1 - v)) / v) := by
    intro v hv
    have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := v)
      (by rw [abs_of_pos hv.1]; exact hv.2)).div_const v
    refine h.congr_fun fun k => ?_
    have := hv.1.ne'
    rw [pow_succ]
    field_simp
  have h1 : ∀ v ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((Real.log (1 + v) - Real.log (1 - v)) / v)
        = ∑' k : ℕ, ENNReal.ofReal (2 / (2 * k + 1) * v ^ (2 * k)) := by
    intro v hv
    have h0 : ∀ k : ℕ, 0 ≤ 2 / (2 * (k : ℝ) + 1) * v ^ (2 * k) := fun k => by
      have := hv.1.le
      positivity
    rw [← (hser v hv).tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 (hser v hv).summable]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lintegral_tsum fun k => (by fun_prop)]
  have h2 : ∀ k : ℕ, ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / (2 * k + 1) * v ^ (2 * k))
      = ENNReal.ofReal (2 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, integral_pow]
      congr 1
      rw [one_pow, zero_pow (Nat.succ_ne_zero _)]
      push_cast
      field_simp
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
      have := hv.1.le
      positivity
  simp only [h2]
  have h3 := hasSum_inv_odd_sq.mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h3.summable, h3.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The kernel `log ((s+t)/|s-t|) / t`. -/
noncomputable def zeroKernel (s t : ℝ) : ℝ := (Real.log (s + t) - Real.log |s - t|) / t

/-- Each zero or pole contributes at most `π²/2`. -/
lemma lintegral_zeroKernel_le {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (zeroKernel s t) ≤ ENNReal.ofReal (π ^ 2 / 2) := by
  rcases hs.eq_or_lt with rfl | hs
  · have h0 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (zeroKernel 0 t) = 0 := by
      intro t ht
      simp [zeroKernel, abs_of_pos (show (0 : ℝ) < t from ht)]
    rw [setLIntegral_congr_fun measurableSet_Ioi h0]
    simp
  set F : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal ((Real.log (1 + v) - Real.log |1 - v|) / v) with hF
  -- scaling
  have hscale : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (zeroKernel s t)
      = ∫⁻ v in Ioi (0 : ℝ), F v := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (f := fun v => s * v) (f' := fun _ => s)
      (fun v _ => by simpa using ((hasDerivAt_id v).const_mul s).hasDerivWithinAt)
      (fun a _ b _ hab => mul_left_cancel₀ hs.ne' hab)
      (fun t => ENNReal.ofReal (zeroKernel s t))
    rw [image_mul_left_Ioi hs, mul_zero] at h
    rw [h]
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1))]
      with v hv1 hv
    have hv : (0 : ℝ) < v := hv
    have h1 : (1 : ℝ) - v ≠ 0 := sub_ne_zero.2 (Ne.symm (by simpa using hv1))
    rw [hF]
    simp only
    rw [abs_of_pos hs, ← ENNReal.ofReal_mul hs.le]
    congr 1
    unfold zeroKernel
    rw [show s + s * v = s * (1 + v) by ring, show s - s * v = s * (1 - v) by ring,
      abs_mul, abs_of_pos hs, Real.log_mul hs.ne' (by positivity),
      Real.log_mul hs.ne' (abs_ne_zero.2 h1)]
    field_simp
    ring
  rw [hscale]
  have hsplit : Ioi (0 : ℝ) = (Ioo 0 1 ∪ {1}) ∪ Ioi 1 := by
    rw [union_singleton, Ioo_insert_right zero_lt_one, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit, lintegral_union measurableSet_Ioi (by
      rw [disjoint_left]
      rintro x (hx | hx) h
      · exact lt_asymm hx.2 h
      · rw [mem_singleton_iff] at hx; subst hx; exact lt_irrefl (1 : ℝ) h),
    lintegral_union (measurableSet_singleton _) (by simp), lintegral_singleton,
    Real.volume_singleton, mul_zero, add_zero]
  -- inversion
  have hinv : ∫⁻ v in Ioi (1 : ℝ), F v = ∫⁻ v in Ioo (0 : ℝ) 1, F v := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := fun v => v⁻¹) (f' := fun v => -(v ^ 2)⁻¹)
      (fun v hv => (hasDerivAt_inv hv.1.ne').hasDerivWithinAt)
      (fun a _ b _ hab => inv_injective hab) F
    have himg : (fun v : ℝ => v⁻¹) '' Ioo 0 1 = Ioi 1 := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (one_lt_inv₀ hv.1).2 hv.2
      · intro hy
        have hy : (1 : ℝ) < y := hy
        exact ⟨y⁻¹, ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
    rw [himg] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hv0 := hv.1
    have h1 : (0 : ℝ) < 1 - v := sub_pos.2 hv.2
    rw [hF]
    simp only
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos (by positivity)]
    congr 1
    have e1 : 1 + v⁻¹ = (1 + v) / v := by field_simp; ring
    have e2 : |1 - v⁻¹| = (1 - v) / v := by
      have : 1 - v⁻¹ = -((1 - v) / v) := by field_simp; ring
      rw [this, abs_neg, abs_of_pos (div_pos h1 hv0)]
    rw [e1, e2, Real.log_div (by positivity) hv0.ne', Real.log_div h1.ne' hv0.ne',
      abs_of_pos h1]
    field_simp
    ring
  rw [hinv]
  have h01 : ∫⁻ v in Ioo (0 : ℝ) 1, F v ≤ ENNReal.ofReal (π ^ 2 / 4) := by
    refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_)
      lintegral_log_ratio_le
    rw [hF]
    simp only
    rw [abs_of_pos (sub_pos.2 hv.2)]
  refine (add_le_add h01 h01).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The contribution of one linear factor. -/
lemma abs_log_norm_sub_le (z : ℂ) (c t : ℝ) (ht : 0 < t) (_ : ((c + t : ℝ) : ℂ) - z ≠ 0)
    (h2 : ((c - t : ℝ) : ℂ) - z ≠ 0) (h3 : t ≠ ‖z - c‖) :
    |Real.log ‖((c + t : ℝ) : ℂ) - z‖ - Real.log ‖((c - t : ℝ) : ℂ) - z‖| / t
      ≤ zeroKernel ‖z - c‖ t := by
  set w : ℂ := z - c with hw
  have e1 : ((c + t : ℝ) : ℂ) - z = (t : ℂ) - w := by rw [hw]; push_cast; ring
  have e2 : ((c - t : ℝ) : ℂ) - z = -((t : ℂ) + w) := by rw [hw]; push_cast; ring
  rw [e1]
  rw [e2] at h2 ⊢
  rw [norm_neg] at *
  have h2' : (t : ℂ) + w ≠ 0 := neg_ne_zero.1 h2
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hs : 0 < |‖w‖ - t| := abs_pos.2 (sub_ne_zero.2 h3.symm)
  have lo1 : |‖w‖ - t| ≤ ‖(t : ℂ) - w‖ := by
    have := abs_norm_sub_norm_le w (t : ℂ)
    rwa [htn, norm_sub_rev w] at this
  have lo2 : |‖w‖ - t| ≤ ‖(t : ℂ) + w‖ := by
    have := abs_norm_sub_norm_le w (-(t : ℂ))
    rwa [norm_neg, htn, sub_neg_eq_add, add_comm w] at this
  have hi1 : ‖(t : ℂ) - w‖ ≤ ‖w‖ + t := by
    have := norm_sub_le (t : ℂ) w
    linarith
  have hi2 : ‖(t : ℂ) + w‖ ≤ ‖w‖ + t := by
    have := norm_add_le (t : ℂ) w
    linarith
  have L := fun (x : ℝ) (lo : |‖w‖ - t| ≤ x) (hi : x ≤ ‖w‖ + t) =>
    (⟨Real.log_le_log hs lo, Real.log_le_log (hs.trans_le lo) hi⟩ :
      Real.log |‖w‖ - t| ≤ Real.log x ∧ Real.log x ≤ Real.log (‖w‖ + t))
  obtain ⟨a1, b1⟩ := L _ lo1 hi1
  obtain ⟨a2, b2⟩ := L _ lo2 hi2
  unfold zeroKernel
  gcongr
  rw [abs_sub_le_iff]
  constructor <;> linarith

lemma log_norm_eval (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    Real.log ‖P.eval x‖
      = Real.log ‖P.leadingCoeff‖ + (P.roots.map fun z => Real.log ‖x - z‖).sum := by
  have hP : P ≠ 0 := fun h => hx (by simp [h])
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hev : P.eval x = P.leadingCoeff * (P.roots.map fun z => x - z).prod := by
    conv_lhs => rw [hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have h0 : ∀ z ∈ P.roots, x - z ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    exact hx (h ▸ isRoot_of_mem_roots hz)
  have key : ∀ m : Multiset ℂ, (∀ z ∈ m, x - z ≠ 0) →
      (m.map fun z => x - z).prod ≠ 0 ∧
      Real.log ‖(m.map fun z => x - z).prod‖ = (m.map fun z => Real.log ‖x - z‖).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
      have ha := h a (Multiset.mem_cons_self _ _)
      refine ⟨by rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_ne_zero ha i1, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 i1), i2,
        Multiset.map_cons, Multiset.sum_cons]
  obtain ⟨k1, k2⟩ := key P.roots h0
  rw [hev, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (leadingCoeff_ne_zero.2 hP))
    (norm_ne_zero_iff.2 k1), k2]

lemma finite_bad (A : ℂ[X]) (hA : A ≠ 0) (c s : ℝ) (hs : s ≠ 0) :
    {t : ℝ | A.eval ((c + s * t : ℝ) : ℂ) = 0}.Finite := by
  have hinj : Function.Injective fun t : ℝ => ((c + s * t : ℝ) : ℂ) := by
    intro a b hab
    have := Complex.ofReal_injective hab
    exact mul_left_cancel₀ hs (add_left_cancel this)
  exact (A.roots.toFinset.finite_toSet.preimage hinj.injOn).subset fun t ht => by
    simpa [hA] using ht

/-- The Newman–Gonchar logarithmic estimate (7). -/
theorem gonchar_estimate {n : ℕ} {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPn : P.natDegree ≤ n) (hQn : Q.natDegree ≤ n) (c : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      (|Real.log ‖P.eval ((c + t : ℝ) : ℂ) / Q.eval ((c + t : ℝ) : ℂ)‖
        - Real.log ‖P.eval ((c - t : ℝ) : ℂ) / Q.eval ((c - t : ℝ) : ℂ)‖| / t)
      ≤ ENNReal.ofReal (π ^ 2 * n) := by
  set m : Multiset ℂ := P.roots + Q.roots with hm
  have hbad : ∀ᵐ t : ℝ, P.eval ((c + t : ℝ) : ℂ) ≠ 0 ∧ P.eval ((c - t : ℝ) : ℂ) ≠ 0 ∧
      Q.eval ((c + t : ℝ) : ℂ) ≠ 0 ∧ Q.eval ((c - t : ℝ) : ℂ) ≠ 0 ∧ ∀ z ∈ m, t ≠ ‖z - c‖ := by
    have hz : ∀ A : ℂ[X], A ≠ 0 → (∀ᵐ t : ℝ, A.eval ((c + t : ℝ) : ℂ) ≠ 0) ∧
        ∀ᵐ t : ℝ, A.eval ((c - t : ℝ) : ℂ) ≠ 0 := by
      intro A hA
      have h1 := (finite_bad A hA c 1 one_ne_zero).measure_zero volume
      have h2 := (finite_bad A hA c (-1) (by norm_num)).measure_zero volume
      simp only [one_mul] at h1
      simp only [neg_one_mul, ← sub_eq_add_neg] at h2
      exact ⟨measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2⟩
    have hm' : ∀ᵐ t : ℝ, ∀ z ∈ m, t ≠ ‖z - c‖ := by
      have : (((m.toFinset.image fun z => ‖z - (c : ℂ)‖) : Finset ℝ) : Set ℝ).Finite :=
        Finset.finite_toSet _
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (this.measure_zero volume)] with t ht z hz h
      exact ht (Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2 hz, h.symm⟩))
    filter_upwards [(hz P hP).1, (hz P hP).2, (hz Q hQ).1, (hz Q hQ).2, hm'] with t a b d e f
    exact ⟨a, b, d, e, f⟩
  have hmeas : ∀ s : ℝ, Measurable fun t => ENNReal.ofReal (zeroKernel s t) := by
    intro s
    unfold zeroKernel
    fun_prop
  have hle : ∀ᵐ t : ℝ, t ∈ Ioi (0 : ℝ) → ENNReal.ofReal
      (|Real.log ‖P.eval ((c + t : ℝ) : ℂ) / Q.eval ((c + t : ℝ) : ℂ)‖
        - Real.log ‖P.eval ((c - t : ℝ) : ℂ) / Q.eval ((c - t : ℝ) : ℂ)‖| / t)
      ≤ (m.map fun z : ℂ => ENNReal.ofReal (zeroKernel ‖z - c‖ t)).sum := by
    filter_upwards [hbad] with t ⟨a, b, d, e, f⟩ ht
    have ht : (0 : ℝ) < t := ht
    set δ : ℂ → ℝ := fun z =>
      Real.log ‖((c + t : ℝ) : ℂ) - z‖ - Real.log ‖((c - t : ℝ) : ℂ) - z‖ with hδ
    have hA : ∀ A : ℂ[X], A.eval ((c + t : ℝ) : ℂ) ≠ 0 → A.eval ((c - t : ℝ) : ℂ) ≠ 0 →
        |Real.log ‖A.eval ((c + t : ℝ) : ℂ)‖ - Real.log ‖A.eval ((c - t : ℝ) : ℂ)‖|
          ≤ (A.roots.map fun z => |δ z|).sum := by
      intro A h1 h2
      rw [log_norm_eval A _ h1, log_norm_eval A _ h2, add_sub_add_left_eq_sub,
        ← Multiset.sum_map_sub]
      have := norm_multiset_sum_le (A.roots.map δ)
      rw [show (A.roots.map fun i => Real.log ‖((c + t : ℝ) : ℂ) - i‖
          - Real.log ‖((c - t : ℝ) : ℂ) - i‖) = A.roots.map δ from rfl]
      simpa [Multiset.map_map, Function.comp_def, Real.norm_eq_abs] using this
    have hsum : |Real.log ‖P.eval ((c + t : ℝ) : ℂ) / Q.eval ((c + t : ℝ) : ℂ)‖
        - Real.log ‖P.eval ((c - t : ℝ) : ℂ) / Q.eval ((c - t : ℝ) : ℂ)‖|
        ≤ (m.map fun z : ℂ => |δ z|).sum := by
      rw [norm_div, norm_div, Real.log_div (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 d),
        Real.log_div (norm_ne_zero_iff.2 b) (norm_ne_zero_iff.2 e), hm, Multiset.map_add,
        Multiset.sum_add]
      have h1 := hA P a b
      have h2 := hA Q d e
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hfac : ∀ z ∈ m, |δ z| / t ≤ zeroKernel ‖z - c‖ t := by
      intro z hz
      refine abs_log_norm_sub_le z c t ht ?_ ?_ (f z hz)
      all_goals
        intro h0
        rw [sub_eq_zero] at h0
        rcases Multiset.mem_add.1 (hm ▸ hz) with h | h
      · exact a (h0 ▸ isRoot_of_mem_roots h)
      · exact d (h0 ▸ isRoot_of_mem_roots h)
      · exact b (h0 ▸ isRoot_of_mem_roots h)
      · exact e (h0 ▸ isRoot_of_mem_roots h)
    refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsum ht.le)).trans ?_
    have key : ∀ l : Multiset ℂ, (∀ z ∈ l, |δ z| / t ≤ zeroKernel ‖z - c‖ t) →
        ENNReal.ofReal ((l.map fun z : ℂ => |δ z|).sum / t)
          ≤ (l.map fun z : ℂ => ENNReal.ofReal (zeroKernel ‖z - c‖ t)).sum := by
      intro l
      induction l using Multiset.induction_on with
      | empty => simp
      | cons x l ih =>
        intro h
        simp only [Multiset.map_cons, Multiset.sum_cons, add_div]
        exact ENNReal.ofReal_add_le.trans (add_le_add
          (ENNReal.ofReal_le_ofReal (h x (Multiset.mem_cons_self _ _)))
          (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)))
    exact key m hfac
  refine (setLIntegral_mono_ae' measurableSet_Ioi hle).trans ?_
  have key : ∀ l : Multiset ℂ,
      ∫⁻ t in Ioi (0 : ℝ), (l.map fun z : ℂ => ENNReal.ofReal (zeroKernel ‖z - c‖ t)).sum
        ≤ l.card • ENNReal.ofReal (π ^ 2 / 2) := by
    intro l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
      rw [lintegral_add_left (hmeas _)]
      exact add_le_add (lintegral_zeroKernel_le (norm_nonneg _)) ih
  refine (key m).trans ?_
  have hcard : m.card ≤ 2 * n := by
    rw [hm, Multiset.card_add]
    have := (card_roots' P).trans hPn
    have := (card_roots' Q).trans hQn
    omega
  refine (nsmul_le_nsmul_left zero_le hcard).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- The degree needed to follow an increase of size `d/4` across the interval
`[(a-1)², (a+1)²]` is at least `d log (a/2) / (24 π²)`. This is (8). -/
theorem obstruction {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0) ∨ AntitoneOn h (Ici 0))
    (hrange : ∀ x, 0 ≤ x → h x ∈ Icc (1 / 2 : ℝ) 2) {a d : ℝ} (ha : 2 < a) (hd : 0 < d)
    (hd1 : d ≤ 1) (hinc : d / 4 ≤ |h ((a + 1) ^ 2) - h ((a - 1) ^ 2)|) {n : ℕ}
    (hR : R n h < ENNReal.ofReal (d / 16)) :
    d / 24 * Real.log (a / 2) ≤ π ^ 2 * n := by
  obtain ⟨P, Q, ⟨hP, hQ, hQ0⟩, hlt⟩ := exists_of_R_lt hR
  set c : ℝ := a ^ 2 + 1 with hc
  set r : ℝ → ℝ := fun x => ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ with hr
  have hclose : ∀ x, 0 ≤ x → |r x - h x| < d / 16 := by
    intro x hx
    have h1 := abs_norm_sub_norm_le (P.eval (x : ℂ) / Q.eval (x : ℂ)) (h x : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg
      (le_trans (by norm_num) (hrange x hx).1), norm_sub_rev] at h1
    exact h1.trans_lt (hlt x hx)
  have hrpos : ∀ x, 0 ≤ x → 0 < r x ∧ r x < 3 := by
    intro x hx
    have := abs_lt.1 (hclose x hx)
    have := hrange x hx
    constructor <;> linarith [this.1, this.2]
  have hP0 : P ≠ 0 := by
    intro h0
    have := (hrpos 0 le_rfl).1
    simp [hr, h0] at this
  have hQne : Q ≠ 0 := fun h0 => hQ0 0 le_rfl (by simp [h0])
  have hac : 2 * a ≤ c := by rw [hc]; nlinarith [sq_nonneg (a - 1)]
  have hlog : Real.log (a / 2) ≤ Real.log (c / (2 * a)) := by
    refine Real.log_le_log (by linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by linarith), hc]
    nlinarith
  have hkey : ∀ t ∈ Icc (2 * a) c,
      d / 24 ≤ |Real.log (r (c + t)) - Real.log (r (c - t))| := by
    intro t ht
    have h1 : 0 ≤ c - t := by linarith [ht.2]
    have h2 : 0 ≤ c + t := by linarith [ht.1]
    have hlo : (a - 1) ^ 2 = c - 2 * a := by rw [hc]; ring
    have hhi : (a + 1) ^ 2 = c + 2 * a := by rw [hc]; ring
    have hmem : ∀ x : ℝ, 0 ≤ x → x ∈ Ici (0 : ℝ) := fun _ h => h
    have hm1 : (0 : ℝ) ≤ c - 2 * a := by linarith
    have hm2 : (0 : ℝ) ≤ c + 2 * a := by linarith
    have hh : d / 4 ≤ |h (c + t) - h (c - t)| := by
      rw [hhi, hlo] at hinc
      refine hinc.trans ?_
      rcases hmono with hm | hm
      · have e1 := hm (hmem _ h1) (hmem _ hm1) (by linarith [ht.1])
        have e2 := hm (hmem _ hm2) (hmem _ h2) (by linarith [ht.1])
        have e3 := hm (hmem _ hm1) (hmem _ hm2) (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have e1 := hm (hmem _ h1) (hmem _ hm1) (by linarith [ht.1])
        have e2 := hm (hmem _ hm2) (hmem _ h2) (by linarith [ht.1])
        have e3 := hm (hmem _ hm1) (hmem _ hm2) (by linarith)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hrr : d / 8 ≤ |r (c + t) - r (c - t)| := by
      have c1 := abs_lt.1 (hclose _ h1)
      have c2 := abs_lt.1 (hclose _ h2)
      rcases le_total (h (c - t)) (h (c + t)) with h3 | h3
      · rw [abs_of_nonneg (by linarith)] at hh
        exact le_trans (by linarith [c1.2, c2.1]) (le_abs_self _)
      · rw [abs_of_nonpos (by linarith)] at hh
        exact le_trans (by linarith [c1.1, c2.2]) (neg_le_abs _)
    have hlip : ∀ x y : ℝ, 0 < x → x ≤ y → y < 3 → (y - x) / 3 ≤ Real.log y - Real.log x := by
      intro x y hx hxy hy
      have hy0 : 0 < y := hx.trans_le hxy
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hx)
      rw [Real.log_div hy0.ne' hx.ne', inv_div] at this
      refine le_trans ?_ this
      rw [one_sub_div hy0.ne']
      exact div_le_div_of_nonneg_left (by linarith) hy0 hy.le
    obtain ⟨p1, q1⟩ := hrpos _ h1
    obtain ⟨p2, q2⟩ := hrpos _ h2
    rcases le_total (r (c - t)) (r (c + t)) with h3 | h3
    · rw [abs_of_nonneg (by linarith)] at hrr
      exact le_trans (by linarith [hlip _ _ p1 h3 q2]) (le_abs_self _)
    · rw [abs_of_nonpos (by linarith)] at hrr
      exact le_trans (by linarith [hlip _ _ p2 h3 q1]) (neg_le_abs _)
  have hg := gonchar_estimate hP0 hQne hP hQ c
  have h2a : (0 : ℝ) < 2 * a := by linarith
  have hlow : ENNReal.ofReal (d / 24 * Real.log (c / (2 * a)))
      ≤ ENNReal.ofReal (π ^ 2 * n) := by
    refine le_trans ?_ hg
    have hint : ∫ t in Icc (2 * a) c, d / 24 * t⁻¹ = d / 24 * Real.log (c / (2 * a)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac,
        intervalIntegral.integral_const_mul, integral_inv_of_pos h2a (h2a.trans_le hac)]
    rw [← hint, ofReal_integral_eq_lintegral_ofReal]
    · refine le_trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
        (lintegral_mono_set (show Icc (2 * a) c ⊆ Ioi 0 from fun t ht => h2a.trans_le ht.1))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hkey t ht) (h2a.le.trans ht.1)
    · refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul
        (continuousOn_inv₀.mono fun t ht => ?_))
      exact (h2a.trans_le ht.1).ne'
    · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
      have : 0 ≤ t := h2a.le.trans ht.1
      positivity
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlow
  exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) hlow

end ErdosReddyRational
