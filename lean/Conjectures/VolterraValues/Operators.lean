import Conjectures.VolterraValues.Entire
import Conjectures.VolterraValues.Shift
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# From functions to operators

(a) ⇒ (b) of Theorem 1. For `F` holomorphic on `D × ℂ` with `F (z, 0) = 1` there is a compact
weighted shift `S` and a holomorphic `T` with `T z - S` of rank at most one such that the nonzero
spectrum of `T z` consists of the reciprocals of the zeros of `F (z, ·)`.
-/

open Set Metric Filter Topology

namespace VolterraValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}

/-- The coefficient of `u ^ l` in the Taylor series of `F (z, ·)` at `0`. -/
noncomputable def coef (F : E × ℂ → ℂ) (l : ℕ) (z : E) : ℂ :=
  (l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun u => F (z, u)) 0

lemma hasSum_coef {F : E × ℂ → ℂ} (hD : IsOpen D) (hF : DifferentiableOn ℂ F (D ×ˢ univ)) {z : E}
    (hz : z ∈ D) (u : ℂ) : HasSum (fun l => coef F l z * u ^ l) (F (z, u)) := by
  have h := Complex.hasSum_taylorSeries_of_entire (slice_differentiable hD hF hz) 0 u
  refine h.congr_fun fun l => ?_
  simp only [coef, sub_zero, smul_eq_mul]; ring

lemma norm_coef_le {F : E × ℂ → ℂ} (hD : IsOpen D) (hF : DifferentiableOn ℂ F (D ×ˢ univ)) {z : E}
    (hz : z ∈ D) {ρ M : ℝ} (hρ : 0 < ρ) (hM : ∀ u, ‖u‖ ≤ ρ → ‖F (z, u)‖ ≤ M) (l : ℕ) :
    ‖coef F l z‖ ≤ M / ρ ^ l := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ
    (slice_differentiable hD hF hz).diffContOnCl (C := M) (c := 0)
    fun u hu => hM u (by simpa using (mem_sphere_zero_iff_norm.1 hu).le)
  have hl : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [coef, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hl, ← mul_div_assoc]
  exact h

lemma exists_bound_near {F : E × ℂ → ℂ} [FiniteDimensional ℂ E]
    (hF : DifferentiableOn ℂ F (D ×ˢ univ)) {K : Set E} (hK : IsCompact K) (hKD : K ⊆ D) (ρ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ z ∈ K, ∀ u, ‖u‖ ≤ ρ → ‖F (z, u)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) ρ)).exists_bound_of_continuousOn
    (hF.continuousOn.mono fun p hp => ⟨hKD hp.1, trivial⟩)
  exact ⟨|M|, abs_nonneg _, fun z hz u hu =>
    (hM (z, u) ⟨hz, mem_closedBall_zero_iff.2 hu⟩).trans (le_abs_self _)⟩

/-- The coefficients are holomorphic in the parameter. -/
lemma differentiableOn_coef [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (l : ℕ) : DifferentiableOn ℂ (coef F l) D := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    let w : ℕ → ℂ := fun n => ((1 / 2 : ℝ) ^ (n + 1) : ℝ)
    have hw0 : ∀ n, w n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (by positivity)
    have hwn : ∀ n, ‖w n‖ = (1 / 2) ^ (n + 1) := fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine differentiableOn_of_rate hD
      (f := fun n z => (F (z, w n) - ∑ j ∈ Finset.range l, coef F j z * w n ^ j) / w n ^ l)
      (fun n => ?_) fun x hx => ?_
    · have h1 : DifferentiableOn ℂ
          (fun z => F (z, w n) - ∑ j ∈ Finset.range l, coef F j z * w n ^ j) D := by
        refine DifferentiableOn.fun_sub ?_ ?_
        · exact hF.comp (by fun_prop) fun z hz => ⟨hz, trivial⟩
        · exact DifferentiableOn.fun_sum fun j hj => (ih j (Finset.mem_range.1 hj)).mul_const _
      simp only [div_eq_mul_inv]
      exact h1.mul_const _
    · obtain ⟨m, hm⟩ := exists_exh_mem_nhds hD hx
      obtain ⟨M, hM0, hM⟩ := exists_bound_near hF (isCompact_exh D m) (exh_subset D m) 1
      refine ⟨_, hm, M, fun n z hz => ?_⟩
      have hzD := exh_subset D m hz
      have hc : ∀ j, ‖coef F j z‖ ≤ M := fun j => by
        simpa using norm_coef_le hD hF hzD one_pos (hM z hz) j
      have h1 := (hasSum_nat_add_iff' (l + 1)).2 (hasSum_coef hD hF hzD (w n))
      have h2 : (F (z, w n) - ∑ j ∈ Finset.range l, coef F j z * w n ^ j) / w n ^ l - coef F l z
          = (F (z, w n) - ∑ j ∈ Finset.range (l + 1), coef F j z * w n ^ j) / w n ^ l := by
        rw [Finset.sum_range_succ]; field_simp [hw0 n]; ring
      rw [h2, norm_div, norm_pow, hwn, div_le_iff₀ (by positivity), ← h1.tsum_eq]
      have hgeo : HasSum (fun k : ℕ => M * ((1 / 2 : ℝ) ^ (n + 1)) ^ (l + 1) * (1 / 2) ^ k)
          (M * ((1 / 2 : ℝ) ^ (n + 1)) ^ (l + 1) * 2) := hasSum_geometric_two.mul_left _
      refine (tsum_of_norm_bounded hgeo fun k => ?_).trans (le_of_eq ?_)
      · rw [norm_mul, norm_pow, hwn, mul_assoc]
        refine mul_le_mul (hc _) ?_ (by positivity) hM0
        rw [pow_add, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      · rw [pow_succ _ l, pow_succ _ n]; ring

/-- One sequence that dominates countably many null sequences. -/
lemma exists_dominating {A : ℕ → ℕ → ℝ} (hA0 : ∀ m l, 0 ≤ A m l)
    (hA : ∀ m, Tendsto (A m) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ l, 0 < g l) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ m, ∀ᶠ l in atTop, A m l ≤ g l := by
  set s : ℕ → ℝ := fun l => ∑' m, min (A m l) ((1 / 2) ^ m) with hs
  have hgeo : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnn : ∀ m l, 0 ≤ min (A m l) ((1 / 2 : ℝ) ^ m) := fun m l =>
    le_min (hA0 m l) (by positivity)
  have hsum : ∀ l, Summable fun m => min (A m l) ((1 / 2 : ℝ) ^ m) := fun l =>
    Summable.of_nonneg_of_le (fun m => hnn m l) (fun m => min_le_right _ _) hgeo
  have hs0 : ∀ l, 0 ≤ s l := fun l => tsum_nonneg fun m => hnn m l
  have hst : Tendsto s atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun l m => min (A m l) ((1 / 2 : ℝ) ^ m))
      (g := fun _ => (0 : ℝ)) (𝓕 := atTop) hgeo (fun m => by
        have := (hA m).min (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ m))
        rwa [min_eq_left (by positivity)] at this)
      (Eventually.of_forall fun l m => by
        rw [Real.norm_of_nonneg (hnn m l)]; exact min_le_right _ _)
    rwa [tsum_zero] at h
  obtain ⟨B, hB⟩ := hst.bddAbove_range
  have hbdd : ∀ l, BddAbove (range fun k => s (l + k)) := fun l =>
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB ⟨_, rfl⟩⟩
  refine ⟨fun l => (⨆ k, s (l + k)) + 1 / ((l : ℝ) + 1), ?_, fun l => ?_, ?_, fun m => ?_⟩
  · intro l l' hll
    refine add_le_add (ciSup_le fun k => ?_) (one_div_le_one_div_of_le (by positivity)
      (by have : (l : ℝ) ≤ l' := by exact_mod_cast hll
          linarith))
    have := le_ciSup (hbdd l) (l' - l + k)
    rwa [show l + (l' - l + k) = l' + k by omega] at this
  · have := (hs0 (l + 0)).trans (le_ciSup (hbdd l) 0)
    positivity
  · rw [← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Metric.tendsto_atTop] at hst ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hst (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ⨆ k, s (n + k) ≤ ε / 2 := ciSup_le fun k => by
      have := hN (n + k) (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans this.le
    have h2 := (hs0 (n + 0)).trans (le_ciSup (hbdd n) 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
    linarith
  · filter_upwards [(hA m).eventually_le_const (by positivity : (0 : ℝ) < (1 / 2) ^ m)] with l hl
    have h1 : A m l ≤ s l := by
      have := (hsum l).le_tsum m fun j _ => hnn j l
      rwa [min_eq_left hl] at this
    have h2 := le_ciSup (hbdd l) 0
    have h3 : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    simp only [add_zero] at h2
    linarith

/-- The weights: a decreasing null sequence `a` such that the coefficients are small compared with
the products of the weights, locally uniformly in the parameter. -/
lemma exists_weights [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F (D ×ˢ univ)) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ m, ∀ᶠ k in atTop, ∀ z ∈ exh D m, ‖coef F (k + 1) z‖ ≤ a k * wprod a k * (1 / 2) ^ k := by
  set A : ℕ → ℕ → ℝ := fun m l =>
    (sSup ((fun z => ‖coef F l z‖) '' exh D m)) ^ ((l : ℝ)⁻¹) with hA
  have hsup0 : ∀ m l, 0 ≤ sSup ((fun z => ‖coef F l z‖) '' exh D m) := fun m l =>
    Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)
  have hA0 : ∀ m l, 0 ≤ A m l := fun m l => Real.rpow_nonneg (hsup0 m l) _
  have hle : ∀ m l, l ≠ 0 → ∀ z ∈ exh D m, ‖coef F l z‖ ≤ A m l ^ l := by
    intro m l hl z hz
    simp only [hA]
    rw [Real.rpow_inv_natCast_pow (hsup0 m l) hl]
    exact le_csSup ((isCompact_exh D m).bddAbove_image
      (((differentiableOn_coef hD hF l).continuousOn.mono (exh_subset D m)).norm)) ⟨z, hz, rfl⟩
  have hAt : ∀ m, Tendsto (A m) atTop (𝓝 0) := by
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := exists_bound_near hF (isCompact_exh D m) (exh_subset D m) (4 / ε)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
    refine ⟨N + 1, fun l hl => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA0 m l)]
    have hl0 : l ≠ 0 := by omega
    have h1 : sSup ((fun z => ‖coef F l z‖) '' exh D m) ≤ (ε / 2) ^ l := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨z, hz, rfl⟩
      refine (norm_coef_le hD hF (exh_subset D m hz) (by positivity) (hM z hz) l).trans ?_
      rw [div_le_iff₀ (by positivity), ← mul_pow, show ε / 2 * (4 / ε) = 2 by field_simp; norm_num]
      exact hN.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    calc A m l ≤ ((ε / 2) ^ l) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hsup0 m l) h1 (by positivity)
      _ = ε / 2 := Real.pow_rpow_inv_natCast (by positivity) hl0
      _ < ε := half_lt_self hε
  obtain ⟨g, hganti, hg0, hgt, hgA⟩ := exists_dominating hA0 hAt
  refine ⟨fun k => 2 * g k, fun k => by have := hg0 k; positivity, fun i j hij => by
    have := hganti hij; simpa using this, by simpa using hgt.const_mul 2, fun m => ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hgA m)] with k hk z hz
  have h1 : (2 * g (k + 1)) ^ k ≤ wprod (fun k => 2 * g k) k := by
    have h := Finset.prod_le_prod₀ (s := Finset.range k) (f := fun _ => 2 * g (k + 1))
      (g := fun i => 2 * g i) (fun i _ => by have := hg0 (k + 1); positivity) fun i hi => by
        have := hganti (by have := Finset.mem_range.1 hi; omega : i ≤ k + 1)
        linarith
    simpa [wprod] using h
  have h2 : g (k + 1) ≤ 2 * g k := by
    have := hganti (Nat.le_succ k); have := hg0 k; linarith
  calc ‖coef F (k + 1) z‖ ≤ A m (k + 1) ^ (k + 1) := hle m _ (Nat.succ_ne_zero k) z hz
    _ ≤ g (k + 1) ^ (k + 1) := pow_le_pow_left₀ (hA0 _ _) hk _
    _ = g (k + 1) * (2 * g (k + 1)) ^ k * (1 / 2) ^ k := by
        rw [mul_assoc, ← mul_pow, pow_succ']; congr 2; ring
    _ ≤ _ := by
        have := hg0 (k + 1)
        have := hg0 k
        gcongr

/-- **(a) ⇒ (b) of Theorem 1, with formula (1).** The shift has positive weights that decrease
to `0`. -/
theorem exists_operator [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} (hD : IsOpen D)
    (hF : EntFam D F) :
    ∃ (a : ℕ → ℝ) (ha : ∃ C, ∀ k, |a k| ≤ C) (T : E → Ell2 →L[ℂ] Ell2),
      (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ IsHolCompact T D ∧
      (∀ z, ∃ φ : Ell2 →L[ℂ] ℂ, T z - wshift a ha = φ.smulRight (basisVec 0)) ∧
      ∀ z ∈ D, spectrum ℂ (T z) = {0} ∪ {w | ∃ u, F (z, u) = 0 ∧ w = u⁻¹} := by
  obtain ⟨a, ha0, hanti, hat, hw⟩ := exists_weights hD hF.1
  have ha : ∃ C, ∀ k, |a k| ≤ C := ⟨a 0, fun k => by
    rw [abs_of_pos (ha0 k)]; exact hanti (Nat.zero_le k)⟩
  have hp : ∀ k, 0 < wprod a k := fun k => Finset.prod_pos fun i _ => ha0 i
  set b : ℕ → E → ℂ := fun k z => -coef F (k + 1) z / wprod a k with hb
  have hbd : ∀ k, DifferentiableOn ℂ (b k) D := fun k => by
    simp only [hb, div_eq_mul_inv]
    exact ((differentiableOn_coef hD hF.1 (k + 1)).fun_neg).mul_const _
  have hbb : ∀ m, ∀ᶠ k in atTop, ∀ z ∈ exh D m, ‖b k z‖ ≤ a 0 * (1 / 2) ^ k := fun m => by
    filter_upwards [hw m] with k hk z hz
    simp only [hb]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hp k).le, div_le_iff₀ (hp k)]
    refine (hk z hz).trans ?_
    have h1 := hanti (Nat.zero_le k)
    have h2 := hp k
    calc _ ≤ a 0 * wprod a k * (1 / 2) ^ k := by gcongr
      _ = _ := by ring
  have hser := differentiableOn_tsum_of_bound hD (g := fun k z => b k z • coord k)
    (fun k => (hbd k).smul_const (coord k))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable fun k : ℕ => (1 / 2 : ℝ) ^ k).mul_left (a 0)) fun x hx => by
        obtain ⟨m, hm⟩ := exists_exh_mem_nhds hD hx
        obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hbb m)
        refine ⟨_, hm, k₀, fun k hk z hz => ?_⟩
        rw [norm_smul]
        have := mul_le_mul (hk₀ k hk z hz) (norm_coord_le k) (norm_nonneg _)
          (by have := ha0 0; positivity)
        rwa [mul_one] at this
  set φ : E → Ell2 →L[ℂ] ℂ := fun z => ∑' k, b k z • coord k with hφ
  let R : (Ell2 →L[ℂ] ℂ) →L[ℂ] (Ell2 →L[ℂ] Ell2) :=
    (ContinuousLinearMap.smulRightL ℂ Ell2 Ell2).flip (basisVec 0)
  have hR : ∀ f, R f = f.smulRight (basisVec 0) := fun f => rfl
  refine ⟨a, ha, fun z => wshift a ha + (φ z).smulRight (basisVec 0), ha0, hat, ⟨?_, fun z _ =>
    (isCompactOperator_wshift ha hat).add (isCompactOperator_smulRight _ _)⟩,
    fun z => ⟨φ z, add_sub_cancel_left _ _⟩, fun z hz => ?_⟩
  · refine (differentiableOn_const _).add ?_
    exact R.differentiable.comp_differentiableOn hser.1
  · have hφa : ∀ x : Ell2, HasSum (fun k => b k z * x k) (φ z x) := fun x => by
      have h := (hser.2 z hz).hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ x)
      simpa using h
    have hc0 : coef F 0 z = 1 := by simp [coef, hF.2 z hz]
    ext w
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨fun _ => Or.inl rfl, fun _ => zero_mem_spectrum
        ((isCompactOperator_wshift ha hat).add (isCompactOperator_smulRight _ _))⟩
    rw [mem_spectrum_iff ha hat (φ z) hw0]
    have hcalc : ∀ h : Summable fun k => ‖(wprod a k : ℂ) * w⁻¹ ^ k‖ ^ 2,
        φ z (mkEll2 _ h) = w * (1 - F (z, w⁻¹)) := by
      intro h
      have h1 := hφa (mkEll2 _ h)
      have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_coef hD hF.1 hz w⁻¹)
      simp only [Finset.sum_range_one, hc0, pow_zero, mul_one] at h2
      have h3 := h2.mul_left (-w)
      rw [show w * (1 - F (z, w⁻¹)) = -w * (F (z, w⁻¹) - 1) by ring]
      refine h1.unique (h3.congr_fun fun k => ?_)
      have := (hp k).ne'
      have h4 : (wprod a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this
      have h5 := mul_inv_cancel₀ hw0
      simp only [hb, mkEll2_apply]
      generalize w⁻¹ = v at h5 ⊢
      rw [pow_succ]
      field_simp
      linear_combination coef F (k + 1) z * v ^ k * h5
    have hsq : Summable fun k => ‖(wprod a k : ℂ) * w⁻¹ ^ k‖ ^ 2 := by
      -- the ratios tend to zero
      have hr : Tendsto (fun k => (a k * ‖w⁻¹‖) ^ 2) atTop (𝓝 0) := by
        simpa using (hat.mul_const ‖w⁻¹‖).pow 2
      refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
      filter_upwards [hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have : ‖(wprod a (k + 1) : ℂ) * w⁻¹ ^ (k + 1)‖ ^ 2 =
          (a k * ‖w⁻¹‖) ^ 2 * ‖(wprod a k : ℂ) * w⁻¹ ^ k‖ ^ 2 := by
        rw [← mul_pow, wprod, wprod, Finset.prod_range_succ, pow_succ w⁻¹ k]
        congr 1
        push_cast
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha0 k).le]
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    constructor
    · rintro ⟨h, h1⟩
      rw [hcalc h] at h1
      have h2 : F (z, w⁻¹) = 0 := by
        have : w * F (z, w⁻¹) = 0 := by linear_combination -h1
        exact (mul_eq_zero.1 this).resolve_left hw0
      exact Or.inr ⟨w⁻¹, h2, (inv_inv w).symm⟩
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact absurd h hw0
      · refine ⟨hsq, ?_⟩
        rw [hcalc hsq, inv_inv, hu]; ring

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The operator `T z` is a Volterra operator if and only if `F (z, ·)` has no zeros. -/
lemma spectrum_eq_singleton_iff {F : E × ℂ → ℂ} {z : E} (h0 : F (z, 0) = 1) :
    ({0} ∪ {w | ∃ u, F (z, u) = 0 ∧ w = u⁻¹} : Set ℂ) = {0} ↔ ∀ u, F (z, u) ≠ 0 := by
  constructor
  · intro h u hu
    have h1 : u⁻¹ ∈ ({0} : Set ℂ) := h ▸ Or.inr ⟨u, hu, rfl⟩
    rw [inv_eq_zero.1 (mem_singleton_iff.1 h1), h0] at hu
    exact one_ne_zero hu
  · intro h
    refine union_eq_self_of_subset_right ?_
    rintro _ ⟨u, hu, -⟩
    exact absurd hu (h u)

end VolterraValues
