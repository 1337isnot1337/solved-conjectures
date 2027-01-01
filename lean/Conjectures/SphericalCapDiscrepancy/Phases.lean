import Conjectures.SphericalCapDiscrepancy.Basic
import Conjectures.SphericalCapDiscrepancy.Cap
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The dictionary between tuples and polynomials, and random phases

`Jt n Z t` is the mean of `log |Z_*(t, φ)|` over the longitude.  Every non-zero
polynomial of degree at most `n` is, up to a constant, the zero polynomial of a tuple
of `n` points.  Phases of added terms can be chosen so that the integral of `Jt` is at
least that of a given lower bound for the average over independent uniform phases.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

/-- The mean of `log |Z_*|` over the latitude circle at area fraction `t`. -/
noncomputable def Jt (n : ℕ) (Z : ℂ[X]) (t : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..2 * π, log ‖ws n Z t φ‖) / (2 * π)

lemma Jt_nonpos {Z : ℂ[X]} {t : ℝ} (h : ∀ φ, ‖ws n Z t φ‖ ≤ 1) : Jt n Z t ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have : 0 ≤ ∫ φ in (0 : ℝ)..2 * π, -log ‖ws n Z t φ‖ :=
    integral_nonneg (by positivity) fun φ _ =>
      neg_nonneg.2 (log_nonpos (norm_nonneg _) (h φ))
  rw [intervalIntegral.integral_neg] at this
  linarith

lemma countable_exp_eq (z : ℂ) : {φ : ℝ | Complex.exp (φ * Complex.I) = z}.Countable := by
  rcases eq_empty_or_nonempty {φ : ℝ | Complex.exp (φ * Complex.I) = z} with h | ⟨a, ha⟩
  · rw [h]; exact countable_empty
  refine (countable_range fun m : ℤ => a + m * (2 * π)).mono fun b hb => ?_
  have h : Complex.exp (b * Complex.I) = Complex.exp (a * Complex.I) := hb.trans ha.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  exact this.symm

lemma ae_ne_lin {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ φ : ℝ, lin a b t φ ≠ 0 := by
  have st : (√t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos.2 ht.1).ne'
  have st' : (√(1 - t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_pos.2 (by linarith [ht.2])).ne'
  have c : {φ : ℝ | lin a b t φ = 0}.Countable := by
    rcases eq_or_ne b 0 with hb | hb
    · have ha : a ≠ 0 := h.resolve_right (not_not.2 hb)
      have : {φ : ℝ | lin a b t φ = 0} = ∅ := by
        ext φ
        simp [lin, hb, ha, st']
      rw [this]; exact countable_empty
    refine (countable_exp_eq (a * (√(1 - t) : ℂ) / (b * (√t : ℂ)))).mono fun φ hφ => ?_
    have hφ' : lin a b t φ = 0 := hφ
    unfold lin at hφ'
    show Complex.exp (φ * Complex.I) = _
    rw [eq_div_iff (mul_ne_zero hb st)]
    linear_combination hφ'
  filter_upwards [c.ae_notMem volume] with φ hφ using hφ

lemma intervalIntegrable_log_lin (a b : ℂ) (t : ℝ) :
    IntervalIntegrable (fun φ => log ‖lin a b t φ‖) volume 0 (2 * π) := by
  have h : MeromorphicOn (fun z : ℂ => b * z - a * (√(1 - t) : ℂ))
      (Metric.sphere 0 |√t|) := fun z _ =>
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).meromorphicAt
  have := h.circleIntegrable_log_norm
  unfold CircleIntegrable at this
  refine this.congr fun φ _ => ?_
  simp [lin, circleMap]

lemma spinor_ne_zero {τ ψ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : spinA τ ψ ≠ 0 ∨ spinB τ ≠ 0 := by
  rcases lt_or_eq_of_le h.2 with h' | h'
  · right
    rw [← norm_ne_zero_iff, norm_spinB, Ne, sqrt_eq_zero']
    linarith
  · left
    rw [← norm_ne_zero_iff, norm_spinA, h', sqrt_one]
    exact one_ne_zero

/-- The mean of the logarithm of the weighted modulus of a tuple polynomial. -/
lemma integral_log_ws_tuple {τ ψ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) {κ : ℂ}
    (hκ : κ ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Jt n (C κ * tuplePoly τ ψ) t = log ‖κ‖ + ∑ i, chordMean t (τ i) := by
  have ws_eq : ∀ φ, ws n (C κ * tuplePoly τ ψ) t φ
      = κ * ∏ i, lin (spinA (τ i) (ψ i)) (spinB (τ i)) t φ := by
    intro φ
    unfold tuplePoly
    rw [← ws_prod _ _ ht.2.le]
    unfold ws
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul]; ring
  have e : ∫ φ in (0 : ℝ)..2 * π, log ‖ws n (C κ * tuplePoly τ ψ) t φ‖
      = ∫ φ in (0 : ℝ)..2 * π, (log ‖κ‖
        + ∑ i, log ‖lin (spinA (τ i) (ψ i)) (spinB (τ i)) t φ‖) := by
    refine integral_congr_ae ?_
    have : ∀ᵐ φ : ℝ, ∀ i, lin (spinA (τ i) (ψ i)) (spinB (τ i)) t φ ≠ 0 :=
      ae_all_iff.2 fun i => ae_ne_lin ht (spinor_ne_zero (hτ i))
    filter_upwards [this] with φ hφ _
    rw [ws_eq, norm_mul, norm_prod,
      log_mul (norm_ne_zero_iff.2 hκ) (Finset.prod_ne_zero_iff.2 fun i _ =>
        norm_ne_zero_iff.2 (hφ i)),
      log_prod fun i _ => norm_ne_zero_iff.2 (hφ i)]
  have int : ∀ i ∈ Finset.univ, IntervalIntegrable
      (fun φ => log ‖lin (spinA (τ i) (ψ i)) (spinB (τ i)) t φ‖) volume 0 (2 * π) :=
    fun i _ => intervalIntegrable_log_lin _ _ _
  have int' : IntervalIntegrable
      (fun φ => ∑ i, log ‖lin (spinA (τ i) (ψ i)) (spinB (τ i)) t φ‖) volume 0 (2 * π) := by
    refine (IntervalIntegrable.sum (μ := volume) Finset.univ int).congr fun φ _ => ?_
    simp [Finset.sum_apply]
  unfold Jt
  rw [e, intervalIntegral.integral_add intervalIntegrable_const int',
    intervalIntegral.integral_finsetSum int,
    Finset.sum_congr rfl fun i _ => mean_log_lin ht (hτ i), ← Finset.mul_sum]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have := pi_pos.ne'
  field_simp

lemma tuplePoly_ne_zero {τ ψ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) :
    tuplePoly τ ψ ≠ 0 := by
  unfold tuplePoly
  refine Finset.prod_ne_zero_iff.2 fun i _ h => ?_
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  simp [coeff_C, coeff_X] at h0 h1
  rcases spinor_ne_zero (ψ := ψ i) (hτ i) with a | b
  · exact a h0
  · exact b h1

/-- The normalised polynomial of a tuple, and the mean of its logarithm. -/
lemma exists_poly_of_tuple (X : Fin n → S2) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ p ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        Jt n p t = -Hf (fun i => height south (X i)) (log (Pmax X) - n * log 2) t := by
  obtain ⟨τ, ψ, hτ, hX⟩ := exists_spinors X
  have P0 := Pmax_pos X
  set κ : ℂ := (((2 : ℝ) ^ n / Pmax X : ℝ) : ℂ) with hκ
  have κ0 : κ ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos (by positivity) P0).ne'
  have nκ : ‖κ‖ = 2 ^ n / Pmax X := by
    rw [hκ, Complex.norm_real, Real.norm_of_nonneg (div_pos (by positivity) P0).le]
  refine ⟨C κ * tuplePoly τ ψ, ?_, mul_ne_zero (C_ne_zero.2 κ0) (tuplePoly_ne_zero hτ), ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_prod_linear_le _ _)
  · intro t ht φ
    have e : ws n (C κ * tuplePoly τ ψ) t φ = κ * ws n (tuplePoly τ ψ) t φ := by
      unfold ws
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul]; ring
    have h := prodDist_le_Pmax X (pt t φ)
    have e2 : prodDist X (pt t φ) = 2 ^ n * ‖ws n (tuplePoly τ ψ) t φ‖ := by
      rw [← prodDist_eq_ws hτ ht.1 ht.2]
      congr 1
      exact funext hX
    rw [e, norm_mul, nκ, div_mul_eq_mul_div, ← e2, div_le_one P0]
    exact h
  · intro t ht
    have eτ : (fun i => height south (X i)) = τ := funext fun i => by
      rw [hX i, height_south_pt (hτ i).1 (hτ i).2]
    rw [integral_log_ws_tuple hτ κ0 ht, eτ, nκ, log_div (by positivity) P0.ne', log_pow, Hf]
    ring

/-- The spinor of a root. -/
noncomputable def rootSpinor (a : ℂ) : ℂ × ℂ :=
  (a / (√(1 + ‖a‖ ^ 2) : ℂ), 1 / (√(1 + ‖a‖ ^ 2) : ℂ))

/-- A unit spinor with non-negative second coordinate is that of a point of the sphere. -/
lemma exists_point_of_spinor (v : ℂ × ℂ) (b : ℝ) (hb : 0 ≤ b) (e : v.2 = b)
    (h : ‖v.1‖ ^ 2 + b ^ 2 = 1) :
    ∃ τ ψ : ℝ, τ ∈ Icc (0 : ℝ) 1 ∧ τ = ‖v.1‖ ^ 2 ∧ spinA τ ψ = v.1 ∧ spinB τ = v.2 := by
  refine ⟨‖v.1‖ ^ 2, v.1.arg, ⟨sq_nonneg _, by nlinarith⟩, rfl, ?_, ?_⟩
  · rw [spinA, sqrt_sq (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I]
  · rw [spinB, e, show 1 - ‖v.1‖ ^ 2 = b ^ 2 by linarith, sqrt_sq hb]

/-- Every non-zero polynomial of degree at most `n` comes from a tuple; roots in a disc
are points in the corresponding cap. -/
lemma exists_tuple_of_poly {Z : ℂ[X]} (hZ : Z ≠ 0) (hdeg : Z.natDegree ≤ n) :
    ∃ X : Fin n → S2, ∃ κ : ℝ, 0 < κ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, prodDist X (pt t φ) = κ * ‖ws n Z t φ‖) ∧
      (∀ r : ℝ, 0 ≤ r → (Z.roots.filter fun a => ‖a‖ < r).card
        ≤ capCount X south (r ^ 2 / (1 + r ^ 2))) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        Jt n Z t = n * log 2 + ∑ i, chordMean t (height south (X i)) - log κ := by
  classical
  have card : Z.roots.card = Z.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set L : List (ℂ × ℂ) := Z.roots.toList.map rootSpinor
    ++ List.replicate (n - Z.natDegree) (-1, 0) with hL
  have len : L.length = n := by
    simp [hL, card]
    omega
  set v : Fin n → ℂ × ℂ := fun i => L.get (Fin.cast len.symm i) with hv
  have mapv : (Finset.univ : Finset (Fin n)).val.map v = (L : Multiset (ℂ × ℂ)) := by
    have : List.ofFn v = L := by
      apply List.ext_get
      · simp [len]
      · intro i h1 h2
        simp [hv]
    rw [Fin.univ_val_map, this]
  have pos : ∀ a : ℂ, 0 < √(1 + ‖a‖ ^ 2) := fun a => sqrt_pos.2 (by positivity)
  have unit : ∀ i, ∃ τ ψ : ℝ, τ ∈ Icc (0 : ℝ) 1 ∧ τ = ‖(v i).1‖ ^ 2 ∧
      spinA τ ψ = (v i).1 ∧ spinB τ = (v i).2 := by
    intro i
    have mem : v i ∈ L := List.get_mem _ _
    rcases List.mem_append.1 mem with h | h
    · obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      refine exists_point_of_spinor _ (1 / √(1 + ‖a‖ ^ 2)) (by positivity) ?_ ?_
      · rw [← ha]; simp [rootSpinor]
      · rw [← ha]
        simp only [rootSpinor]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pos a).le, div_pow, div_pow,
          sq_sqrt (by positivity)]
        field_simp
        ring
    · have := List.eq_of_mem_replicate h
      refine exists_point_of_spinor _ 0 le_rfl ?_ ?_
      · rw [this]; simp
      · rw [this]; simp
  choose τ ψ hτ hτv hA hB using unit
  set D : ℂ := (Z.roots.map fun a => (√(1 + ‖a‖ ^ 2) : ℂ)).prod with hD
  have D0 : D ≠ 0 := by
    rw [hD]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
    exact (pos a).ne' (Complex.ofReal_eq_zero.1 ha)
  set κ' : ℂ := Z.leadingCoeff * D with hκ'
  have κ0 : κ' ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.2 hZ) D0
  have tp : tuplePoly τ ψ = C D⁻¹ * (Z.roots.map fun a => X - C a).prod := by
    have e1 : tuplePoly τ ψ
        = ((L : Multiset (ℂ × ℂ)).map fun w => C w.2 * X - C w.1).prod := by
      rw [← mapv, Multiset.map_map, tuplePoly]
      change (Multiset.map (fun i => C (spinB (τ i)) * X - C (spinA (τ i) (ψ i))) _).prod = _
      congr 1
      refine Multiset.map_congr rfl fun i _ => ?_
      simp [hA, hB]
    have e2 : ((L : Multiset (ℂ × ℂ)).map fun w => C w.2 * X - C w.1)
        = (Z.roots.map fun a => C ((√(1 + ‖a‖ ^ 2) : ℂ)⁻¹) * (X - C a))
          + Multiset.replicate (n - Z.natDegree) 1 := by
      rw [hL, ← Multiset.coe_add, Multiset.map_add]
      congr 1
      · rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
        refine Multiset.map_congr rfl fun a _ => ?_
        simp only [Function.comp, rootSpinor, one_div]
        rw [mul_sub, ← C_mul, div_eq_inv_mul]
      · rw [Multiset.coe_replicate, Multiset.map_replicate]
        simp
    rw [e1, e2, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one,
      Multiset.prod_map_mul]
    congr 1
    rw [hD, ← Multiset.prod_map_inv, map_multiset_prod C, Multiset.map_map]
    rfl
  have Zeq : Z = C κ' * tuplePoly τ ψ := by
    rw [tp, ← mul_assoc, ← C_mul, hκ', mul_assoc, mul_inv_cancel₀ D0, mul_one]
    exact (C_leadingCoeff_mul_prod_multiset_X_sub_C card).symm
  set Y : Fin n → S2 := fun i => pt (τ i) (ψ i) with hY
  have hh : ∀ i, height south (Y i) = τ i := fun i => height_south_pt (hτ i).1 (hτ i).2
  have nκ : 0 < ‖κ'‖ := norm_pos_iff.2 κ0
  refine ⟨Y, 2 ^ n / ‖κ'‖, div_pos (by positivity) nκ, ?_, ?_, ?_⟩
  · intro t ht φ
    have e : ws n Z t φ = κ' * ws n (tuplePoly τ ψ) t φ := by
      conv_lhs => rw [Zeq]
      unfold ws
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul]; ring
    rw [e, norm_mul, hY, prodDist_eq_ws hτ ht.1 ht.2]
    have : ‖Z.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.2 (leadingCoeff_ne_zero.2 hZ)
    field_simp
    rw [norm_mul, hκ', norm_mul]
    ring
  · intro r hr
    have cnt : capCount Y south (r ^ 2 / (1 + r ^ 2))
        = (L : Multiset (ℂ × ℂ)).countP fun w => ‖w.1‖ ^ 2 ≤ r ^ 2 / (1 + r ^ 2) := by
      rw [capCount_eq, ← mapv, Multiset.countP_map, Finset.card_def, Finset.filter_val]
      refine congrArg Multiset.card (Multiset.filter_congr fun i _ => ?_)
      rw [hh, hτv]
    rw [cnt, hL, ← Multiset.coe_add, Multiset.countP_add, ← Multiset.map_coe,
      Multiset.coe_toList, Multiset.countP_map]
    refine le_trans (Multiset.card_le_card ?_) (Nat.le_add_right _ _)
    refine Multiset.monotone_filter_right _ fun a ha => ?_
    simp only [rootSpinor]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pos a).le, div_pow,
      sq_sqrt (by positivity), add_comm (1 : ℝ), add_comm (1 : ℝ),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg a) ha.le 2
    nlinarith
  · intro t ht
    have h := integral_log_ws_tuple (ψ := ψ) hτ κ0 ht
    rw [← Zeq] at h
    rw [h, log_div (by positivity) nκ.ne', log_pow]
    simp only [hh]
    ring

lemma intervalIntegrable_Jt {Z : ℂ[X]} (hZ : Z ≠ 0) (hdeg : Z.natDegree ≤ n) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (Jt n Z) volume a b := by
  obtain ⟨X, κ, -, -, -, h⟩ := exists_tuple_of_poly hZ hdeg
  have hτ : ∀ i, height south (X i) ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨height_nonneg _ _, height_le_one _ _⟩
  have i := (intervalIntegrable_Hf hτ (log κ - n * log 2) ha hb).neg
  refine i.congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 1 := by
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht using ht
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [this] with t t1 htm
  have hm : t ∈ Ioo (0 : ℝ) 1 := by
    have h1 : min a b < t := htm.1
    have h2 : t ≤ max a b := htm.2
    exact ⟨lt_of_le_of_lt (le_min ha.1 hb.1) h1, lt_of_le_of_ne (h2.trans (max_le ha.2 hb.2)) t1⟩
  rw [h t hm, Pi.neg_apply, Hf]
  ring

/-- A tuple for `Z` of weighted maximum at most one has `log P ≤ n (log 2 - 1/2) - J(Z)`. -/
lemma exists_tuple_log_le {Z : ℂ[X]} (hZ : Z ≠ 0) (hdeg : Z.natDegree ≤ n)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n Z t φ‖ ≤ 1) :
    ∃ X : Fin n → S2,
      log (Pmax X) ≤ n * (log 2 - 1 / 2) - ∫ t in (0 : ℝ)..1, Jt n Z t ∧
      (∀ r : ℝ, 0 ≤ r → (Z.roots.filter fun a => ‖a‖ < r).card
        ≤ capCount X south (r ^ 2 / (1 + r ^ 2))) := by
  obtain ⟨X, κ, κ0, hp, hc, h⟩ := exists_tuple_of_poly hZ hdeg
  refine ⟨X, ?_, hc⟩
  have P : Pmax X ≤ κ := Pmax_le fun y => by
    obtain ⟨t, ht, φ, rfl⟩ := exists_pt y
    rw [hp t ht φ]
    exact mul_le_of_le_one_right κ0.le (h1 t ht φ)
  have hτ : ∀ i, height south (X i) ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨height_nonneg _ _, height_le_one _ _⟩
  have J : ∫ t in (0 : ℝ)..1, Jt n Z t = n * (log 2 - 1 / 2) - log κ := by
    have e : ∫ t in (0 : ℝ)..1, Jt n Z t
        = ∫ t in (0 : ℝ)..1, -Hf (fun i => height south (X i)) (log κ - n * log 2) t := by
      refine integral_congr_ae ?_
      filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t t1 htm
      rw [uIoc_of_le zero_le_one] at htm
      rw [h t ⟨htm.1, lt_of_le_of_ne htm.2 t1⟩, Hf]
      ring
    rw [e, intervalIntegral.integral_neg, integral_Hf hτ]
    ring
  rw [J]
  have := log_le_log (Pmax_pos X) P
  linarith

/-- Fubini for a continuous function on a rectangle. -/
lemma swap_of_continuous {F : ℝ → ℝ → ℝ} (h : Continuous F.uncurry) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-! ## Random phases -/

/-- The average of `(1/2) log (|v + ∑ z_c c|² + ε)` over independent uniform phases `z_c`. -/
noncomputable def Phi (ε : ℝ) : List ℂ → ℂ → ℝ
  | [], v => log (‖v‖ ^ 2 + ε) / 2
  | c :: cs, v => circleAverage (fun z => Phi ε cs (v + z)) 0 ‖c‖

lemma continuous_Phi {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ {Y : Type} [TopologicalSpace Y] (cs : Y → List ℂ) (v : Y → ℂ),
      (∀ y, (cs y).length = k) → (∀ i : ℕ, Continuous fun y => (cs y).getD i 0) →
      Continuous v → Continuous fun y => Phi ε (cs y) (v y) := by
  induction k with
  | zero =>
    intro Y _ cs v hl _ hv
    have e : ∀ y, Phi ε (cs y) (v y) = log (‖v y‖ ^ 2 + ε) / 2 := by
      intro y
      rw [List.length_eq_zero_iff.1 (hl y), Phi]
    simp only [e]
    refine Continuous.div_const (Continuous.log (by fun_prop) fun y => ne_of_gt ?_) 2
    positivity
  | succ k ih =>
    intro Y _ cs v hl hc hv
    have e : ∀ y, Phi ε (cs y) (v y) = circleAverage
        (fun z => Phi ε (cs y).tail (v y + z)) 0 ‖(cs y).getD 0 0‖ := by
      intro y
      obtain ⟨c, l, h⟩ := List.exists_cons_of_length_eq_add_one (hl y)
      rw [h, Phi]
      rfl
    simp only [e, circleAverage_def, smul_eq_mul]
    refine (continuous_const (y := ((2 * π)⁻¹ : ℝ))).mul ?_
    refine continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have hc0 := hc 0
    refine ih (Y := Y × ℝ) (fun q => (cs q.1).tail)
      (fun q => v q.1 + circleMap 0 ‖(cs q.1).getD 0 0‖ q.2)
          (fun q => by simp [hl]) (fun i => ?_) ?_
    · have : ∀ y, (cs y).tail.getD i 0 = (cs y).getD (i + 1) 0 := by
        intro y
        cases cs y <;> simp
      simp only [this]
      exact (hc (i + 1)).comp continuous_fst
    · have h0 : Continuous fun q : Y × ℝ => ‖(cs q.1).getD 0 0‖ := (hc0.comp continuous_fst).norm
      refine (hv.comp continuous_fst).add ?_
      unfold circleMap
      exact continuous_const.add ((Complex.continuous_ofReal.comp h0).mul (by fun_prop))

lemma circleAverage_log_norm_add {v c : ℂ} (_h : v ≠ 0 ∨ c ≠ 0) :
    circleAverage (fun z => log ‖v + z‖) 0 ‖c‖ = log (max ‖v‖ ‖c‖) := by
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  have h' := circleAverage_log_norm_mul_sub (r := ‖c‖) (norm_ne_zero_iff.2 hc) 1 (-v)
    (Or.inl one_ne_zero)
  simp only [one_mul, sub_neg_eq_add, norm_one, abs_norm, norm_neg] at h'
  rw [max_comm, ← h']
  congr 1
  ext z
  rw [add_comm]

lemma circleIntegrable_log_norm_add (v : ℂ) (r : ℝ) :
    CircleIntegrable (fun z => log ‖v + z‖) 0 r := by
  have h := circleIntegrable_log_norm_sub_const (a := -v) (c := 0) r
  refine (show (fun z : ℂ => log ‖v + z‖) = (log ‖· - -v‖) from ?_) ▸ h
  ext z
  rw [sub_neg_eq_add, add_comm]

lemma log_le_circleAverage {f : ℂ → ℝ} (hf : Continuous f) {R a : ℝ} (h : ∀ z, a ≤ f z) :
    a ≤ circleAverage f 0 R := by
  have h1 : circleAverage (fun _ => a) 0 R ≤ circleAverage f 0 R :=
    circleAverage_mono (circleIntegrable_const _ _ _)
      (hf.continuousOn.circleIntegrable') fun z _ => h z
  rwa [circleAverage_const] at h1

lemma continuous_Phi_right {ε : ℝ} (hε : 0 < ε) (cs : List ℂ) : Continuous (Phi ε cs) :=
  continuous_Phi hε cs.length (Y := ℂ) (fun _ => cs) id (fun _ => rfl)
    (fun _ => continuous_const) continuous_id

/-- The average over the phases dominates the logarithm of each of the summands. -/
lemma le_Phi {ε : ℝ} (hε : 0 < ε) (cs : List ℂ) :
    ∀ v : ℂ, (v ≠ 0 → log ‖v‖ ≤ Phi ε cs v) ∧
      ∀ c ∈ cs, c ≠ 0 → log ‖c‖ ≤ Phi ε cs v := by
  induction cs with
  | nil =>
    intro v
    refine ⟨fun hv => ?_, by simp⟩
    have h : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [Phi]
    have := log_le_log (pow_pos h 2) (show ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + ε by linarith)
    rw [log_pow] at this
    push_cast at this
    linarith
  | cons c cs ih =>
    intro v
    have cont : Continuous fun z => Phi ε cs (v + z) :=
      (continuous_Phi_right hε cs).comp (continuous_const.add continuous_id)
    have main : (v ≠ 0 ∨ c ≠ 0) → log (max ‖v‖ ‖c‖) ≤ Phi ε (c :: cs) v := by
      intro h
      rw [← circleAverage_log_norm_add h, Phi]
      rcases eq_or_ne c 0 with hc | hc
      · have hv : v ≠ 0 := h.resolve_right (not_not.2 hc)
        simp only [hc, norm_zero, circleAverage_zero, add_zero]
        exact (ih v).1 hv
      have R0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      unfold circleAverage
      refine smul_le_smul_of_nonneg_left ?_ (by positivity)
      have i1 := circleIntegrable_log_norm_add v ‖c‖
      have i2 : CircleIntegrable (fun z => Phi ε cs (v + z)) 0 ‖c‖ :=
        cont.continuousOn.circleIntegrable'
      unfold CircleIntegrable at i1 i2
      refine integral_mono_ae (by positivity) i1 i2 ?_
      have : ∀ᵐ θ : ℝ, v + circleMap 0 ‖c‖ θ ≠ 0 := by
        have h1 : {θ : ℝ | v + circleMap 0 ‖c‖ θ = 0}.Countable := by
          refine (countable_exp_eq (-v / (‖c‖ : ℂ))).mono fun θ hθ => ?_
          have hθ' : v + circleMap 0 ‖c‖ θ = 0 := hθ
          show Complex.exp (θ * Complex.I) = _
          rw [eq_div_iff (Complex.ofReal_ne_zero.2 R0)]
          simp only [circleMap, zero_add] at hθ'
          linear_combination hθ'
        filter_upwards [h1.ae_notMem volume] with θ hθ using hθ
      filter_upwards [this] with θ hθ
      exact (ih _).1 hθ
    refine ⟨fun hv => ?_, fun d hd hd0 => ?_⟩
    · exact le_trans (log_le_log (norm_pos_iff.2 hv) (le_max_left _ _)) (main (Or.inl hv))
    rcases List.mem_cons.1 hd with rfl | hd
    · exact le_trans (log_le_log (norm_pos_iff.2 hd0) (le_max_right _ _)) (main (Or.inr hd0))
    rw [Phi]
    exact log_le_circleAverage cont fun z => (ih _).2 d hd hd0

/-! ### Choosing the phases -/

/-- The regularised integral of `log |Z_*|` over `[0, 1] × [0, 2π]`. -/
noncomputable def Leps (n : ℕ) (ε : ℝ) (Z : ℂ[X]) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..2 * π, log (‖ws n Z t φ‖ ^ 2 + ε) / 2

variable {ι : Type}

/-- The average of the regularised integral over the phases of the terms `l`. -/
noncomputable def Lavg (n : ℕ) (ε : ℝ) (P : ι → ℂ[X]) (l : List ι) (Q : ℂ[X]) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..2 * π,
    Phi ε (l.map fun i => ws n (P i) t φ) (ws n Q t φ)

lemma ws_add (p q : ℂ[X]) (t φ : ℝ) : ws n (p + q) t φ = ws n p t φ + ws n q t φ := by
  unfold ws
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_add]; ring

lemma ws_C_mul (z : ℂ) (p : ℂ[X]) (t φ : ℝ) : ws n (C z * p) t φ = z * ws n p t φ := by
  unfold ws
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul]; ring

lemma continuous_ws_comp (p : ℂ[X]) {Y : Type} [TopologicalSpace Y] {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => ws n p (f y) (g y) := by
  unfold ws
  fun_prop

lemma continuous_Phi_ws {ε : ℝ} (hε : 0 < ε) (P : ι → ℂ[X]) (l : List ι) (Q : ℂ[X])
    {Y : Type} [TopologicalSpace Y] {f g : Y → ℝ} {h : Y → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y =>
      Phi ε (l.map fun i => ws n (P i) (f y) (g y)) (ws n Q (f y) (g y) + h y) := by
  refine continuous_Phi hε l.length _ _ (fun _ => List.length_map _) (fun i => ?_)
    ((continuous_ws_comp Q hf hg).add hh)
  by_cases hi : i < l.length
  · have : ∀ y, (l.map fun i => ws n (P i) (f y) (g y)).getD i 0
        = ws n (P l[i]) (f y) (g y) := by
      intro y
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [this]
    exact continuous_ws_comp _ hf hg
  · have : ∀ y, (l.map fun i => ws n (P i) (f y) (g y)).getD i 0 = 0 := by
      intro y
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
    simp only [this]
    exact continuous_const

lemma exists_phase {ε : ℝ} (hε : 0 < ε) (P : ι → ℂ[X]) (l : List ι) (hl : l.Nodup) (Q : ℂ[X]) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧
      Lavg n ε P l Q ≤ Leps n ε (Q + (l.map fun i => C (z i) * P i).sum) := by
  classical
  induction l generalizing Q with
  | nil =>
    refine ⟨fun _ => 1, fun _ => norm_one, le_of_eq ?_⟩
    simp [Lavg, Leps, Phi]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have step : ∃ z0 : ℂ, ‖z0‖ = 1 ∧ Lavg n ε P (i :: l) Q ≤ Lavg n ε P l (Q + C z0 * P i) := by
      set F : ℝ → ℝ → ℝ → ℝ := fun θ t φ => Phi ε (l.map fun j => ws n (P j) t φ)
        (ws n Q t φ + circleMap 0 1 θ * ws n (P i) t φ) with hF
      have cF : Continuous fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2 := by
        refine continuous_Phi_ws hε P l Q (f := fun q : ℝ × ℝ × ℝ => q.2.1)
          (g := fun q => q.2.2) (by fun_prop) (by fun_prop) ?_
        refine Continuous.mul ((continuous_circleMap 0 1).comp continuous_fst) ?_
        exact continuous_ws_comp _ (by fun_prop) (by fun_prop)
      have key : ∀ t φ, Phi ε ((i :: l).map fun j => ws n (P j) t φ) (ws n Q t φ)
          = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F θ t φ := by
        intro t φ
        rw [List.map_cons, Phi]
        set c := ws n (P i) t φ with hc
        have rot : circleAverage (fun z => Phi ε (l.map fun j => ws n (P j) t φ)
              (ws n Q t φ + z)) 0 ‖c‖
            = circleAverage (fun z => Phi ε (l.map fun j => ws n (P j) t φ)
              (ws n Q t φ + z * c)) 0 1 := by
          rw [circleAverage_def, circleAverage_def]
          congr 1
          set g : ℝ → ℝ := fun θ => Phi ε (l.map fun j => ws n (P j) t φ)
            (ws n Q t φ + circleMap 0 ‖c‖ θ) with hg
          have per : Function.Periodic g (2 * π) := fun θ => by
            simp only [hg, periodic_circleMap 0 ‖c‖ θ]
          have e : ∀ θ, Phi ε (l.map fun j => ws n (P j) t φ)
              (ws n Q t φ + circleMap 0 1 θ * c) = g (θ + c.arg) := by
            intro θ
            have : circleMap 0 1 θ * c = circleMap 0 ‖c‖ (θ + c.arg) := by
              simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
              conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
              push_cast
              rw [add_mul, Complex.exp_add]
              ring
            simp only [hg, this]
          rw [integral_congr fun θ _ => e θ, integral_comp_add_right g, zero_add, add_comm (2 * π)]
          have := per.intervalIntegral_add_eq c.arg 0
          rw [zero_add] at this
          exact this.symm
        rw [rot, circleAverage_def, smul_eq_mul]
      have swap : Lavg n ε P (i :: l) Q = (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, Lavg n ε P l (Q + C (circleMap 0 1 θ) * P i) := by
        have e1 : ∀ θ, Lavg n ε P l (Q + C (circleMap 0 1 θ) * P i)
            = ∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..2 * π, F θ t φ := by
          intro θ
          unfold Lavg
          simp only [ws_add, ws_C_mul, hF]
        have c1 : Continuous fun q : ℝ × ℝ => ∫ φ in (0 : ℝ)..2 * π, F q.1 q.2 φ := by
          refine continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (q : ℝ × ℝ) φ => F q.1 q.2 φ) ?_ _ _
          exact cF.comp (g := fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)
            (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2)) (by fun_prop)
        have c2 : ∀ t, Continuous fun q : ℝ × ℝ => F q.1 t q.2 := fun t =>
          cF.comp (f := fun q : ℝ × ℝ => (q.1, t, q.2)) (by fun_prop)
        simp only [e1]
        rw [swap_of_continuous (F := fun θ t => ∫ φ in (0 : ℝ)..2 * π, F θ t φ) c1]
        unfold Lavg
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ => ?_
        simp only [key]
        rw [intervalIntegral.integral_const_mul,
          swap_of_continuous (F := fun θ φ => F θ t φ) (c2 t)]
      have cont : Continuous fun θ => Lavg n ε P l (Q + C (circleMap 0 1 θ) * P i) := by
        unfold Lavg
        simp only [ws_add, ws_C_mul]
        refine continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
        refine continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : ℝ × ℝ) φ => F q.1 q.2 φ) ?_ _ _
        exact cF.comp (g := fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)
          (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2)) (by fun_prop)
      obtain ⟨θ0, -, hθ⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * π)) cont.continuousOn
      refine ⟨circleMap 0 1 θ0, by simp, ?_⟩
      rw [swap, inv_mul_le_iff₀ (by positivity)]
      have := integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * π)
        (cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ' => hθ hθ'
      simpa using this
    obtain ⟨z0, hz0, h0⟩ := step
    obtain ⟨z, hz, h⟩ := ih hl.2 (Q + C z0 * P i)
    refine ⟨Function.update z i z0, fun j => ?_, h0.trans (h.trans_eq ?_)⟩
    · rcases eq_or_ne j i with e | e
      · rw [e, Function.update_self]; exact hz0
      · rw [Function.update_of_ne e]; exact hz j
    · have e : (l.map fun j => C (Function.update z i z0 j) * P j)
          = l.map fun j => C (z j) * P j :=
        List.map_congr_left fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hl.1)]
      rw [List.map_cons, List.sum_cons, Function.update_self, e, add_assoc]

end SphericalCapDiscrepancy
