import Conjectures.PartialCubeProfiles.Local

/-! # Concentration for a path cut into pieces

A path is cut into consecutive pieces of `ℓ` steps. Pieces that start far from the observed region are
controlled by the probability of a visit, and centred functionals of the pieces satisfy an exponential
bound in which each piece costs the probability that it visits the region. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- A visit during the first `ℓ` steps to the ball of radius `R r`, for the walk from `x`. -/
def Hit (r R : ℝ) (ℓ : ℕ) (x : Site d) : Set (Steps d) :=
  {ω | ∃ t < ℓ, sq (x + pos ω t) ≤ (R * r) ^ 2}

omit [NeZero d] in
lemma dep_Hit (r R : ℝ) (ℓ : ℕ) (x : Site d) : Dep ℓ (· ∈ Hit r R ℓ x) := fun ω ω' H => by
  refine propext (exists_congr fun t => and_congr_right fun ht => ?_)
  rw [show pos ω t = pos ω' t from dep_pos ht.le ω ω' H]

lemma integral_sq_pos (n : ℕ) : ∫ ω, sq (pos (d := d) ω n) ∂(W d) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_pos_succ sq n]
    have : ∀ ω : Steps d, avg (fun e => sq (pos ω n + vec e)) = sq (pos ω n) + 1 := fun ω => by
      simp only [sq_add_vec, add_assoc]
      rw [avg_add, avg_const, avg_lin_vec]
    simp only [this]
    rw [integral_add (integrable_pos sq n) (integrable_const _), ih]; simp

omit [NeZero d] in
lemma sq_add_le (x y : Site d) : sq (x + y) ≤ 2 * sq x + 2 * sq y := by
  simp only [sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  push_cast [Pi.add_apply]; nlinarith [_root_.sq_nonneg ((x i : ℝ) - y i)]

/-- The expected occupation weight of a piece dominates the weight of its starting point. -/
lemma V_ge {r : ℝ} (hr : 0 < r) {ℓ : ℕ} (hℓ : (ℓ : ℝ) ≤ r ^ 2) (x : Site d) :
    ℓ * U r x ≤ 20 * V r ℓ x := by
  have key : ∀ i ∈ Finset.range ℓ, U r x / 20 ≤ ∫ ω, U r (x + pos ω i) ∂(W d) := by
    intro i hi
    have hir : (i : ℝ) ≤ r ^ 2 := le_trans (by exact_mod_cast (Finset.mem_range.1 hi).le) hℓ
    have h1 : ∀ ω : Steps d, U r x / 10 * (1 - sq (pos ω i) / (2 * r ^ 2)) ≤ U r (x + pos ω i) := by
      intro ω
      have hU := U_pos r x
      by_cases h : 2 * r ^ 2 ≤ sq (pos ω i)
      · refine le_trans ?_ (U_pos r _).le
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        rw [sub_nonpos, one_le_div (by positivity)]; exact h
      · push Not at h
        have h2 : 1 + sq (x + pos ω i) / r ^ 2 ≤ 5 * (1 + sq x / r ^ 2) := by
          have h3 := sq_add_le x (pos ω i)
          have h4 : sq (x + pos ω i) / r ^ 2 ≤ (2 * sq x + 4 * r ^ 2) / r ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h5 : (2 * sq x + 4 * r ^ 2) / r ^ 2 = 2 * (sq x / r ^ 2) + 4 := by field_simp
          have h6 : 0 ≤ sq x / r ^ 2 := div_nonneg (sq_nonneg' x) (by positivity)
          linarith
        have h3 := U_anti h2
        rw [Real.mul_rpow (by norm_num) (zero_le_one.trans (one_le_base r x))] at h3
        have h4 : (1 : ℝ) / 10 ≤ (5 : ℝ) ^ (-(5 / 4) : ℝ) := by
          rw [Real.rpow_neg (by norm_num), ← one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h5 : ((5 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) ≤ 10 ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
        have h5 : sq (pos ω i) / (2 * r ^ 2) ≥ 0 := div_nonneg (sq_nonneg' _) (by positivity)
        have h6 : U r x = (1 + sq x / r ^ 2) ^ (-(5 / 4) : ℝ) := rfl
        rw [← h6] at h3
        nlinarith
    have h2 : ∫ ω, U r x / 10 * (1 - sq (pos ω i) / (2 * r ^ 2)) ∂(W d) =
        U r x / 10 * (1 - i / (2 * r ^ 2)) := by
      rw [integral_const_mul, integral_sub (integrable_const _)
        ((integrable_pos sq i).div_const _), integral_div, integral_sq_pos]; simp
    have h3 := integral_mono (integrable_pos (fun y => U r x / 10 * (1 - sq y / (2 * r ^ 2))) i)
      (integrable_pos (fun y => U r (x + y)) i) h1
    rw [h2] at h3
    have h4 : (i : ℝ) / (2 * r ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have := U_pos r x
    nlinarith
  have := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [V]; linarith

/-- Pieces starting far away rarely visit the region. -/
lemma hit_far {r R ε : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : (ℓ : ℝ) ≤ ε * r ^ 2) {x : Site d} (hx : (2 * (R + 1) * r) ^ 2 ≤ sq x) :
    Pr (Hit r R ℓ x) ≤ 1024 * d ^ 3 * ε ^ 2 * U r x := by
  have hd := d_pos (d := d)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  set a := √(sq x) with ha
  have ha2 : a ^ 2 = sq x := Real.sq_sqrt (sq_nonneg' x)
  have har : 2 * (R + 1) * r ≤ a := Real.le_sqrt_of_sq_le hx
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) har
  have hra : r ≤ a := by nlinarith [mul_nonneg hR hr.le]
  have hsub : Hit r R ℓ x ⊆ {ω | ∃ n ≤ ℓ, (a / 2) ^ 2 ≤ sq (pos ω n)} := by
    rintro ω ⟨t, ht, h⟩
    refine ⟨t, ht.le, ?_⟩
    have h1 := sq_add_le (x + pos ω t) (-(pos ω t))
    -- triangle inequality through the Euclidean norm
    have h2 : a ≤ R * r + √(sq (pos ω t)) := by
      have e : ∀ y : Site d, √(sq y) = ‖(WithLp.toLp 2 fun i => (y i : ℝ) : EuclideanSpace ℝ (Fin d))‖ :=
        fun y => by simp [EuclideanSpace.norm_eq, sq]
      have h3 : (WithLp.toLp 2 fun i => (x i : ℝ) : EuclideanSpace ℝ (Fin d)) =
          (WithLp.toLp 2 fun i => ((x + pos ω t) i : ℝ)) - WithLp.toLp 2 fun i => (pos ω t i : ℝ) := by
        ext i; simp
      have h4 : √(sq (x + pos ω t)) ≤ R * r := by
        rw [Real.sqrt_le_left (by positivity)]; exact h
      rw [ha, e, h3]
      refine (norm_sub_le _ _).trans ?_
      rw [← e, ← e]; linarith
    have h3 : a / 2 ≤ √(sq (pos ω t)) := by nlinarith
    calc (a / 2) ^ 2 ≤ √(sq (pos ω t)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := Real.sq_sqrt (sq_nonneg' _)
  refine (Pr_mono hsub).trans ((max_disp hℓ1 (by positivity)).trans ?_)
  set y := (a / 2) ^ 2 / (2 * d * ℓ) with hy
  have hy0 : 0 < y := by positivity
  have h1 : Real.exp (-y) ≤ 2 / y ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have := Real.quadratic_le_exp_of_nonneg hy0.le
    nlinarith
  have h2 : a ^ 2 / (8 * d * ε * r ^ 2) ≤ y := by
    rw [hy, div_pow, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have h3 : 2 / y ^ 2 ≤ 2 * (8 * d * ε * r ^ 2 / a ^ 2) ^ 2 := by
    have h4 : 0 < a ^ 2 / (8 * d * ε * r ^ 2) := by positivity
    calc 2 / y ^ 2 ≤ 2 / (a ^ 2 / (8 * d * ε * r ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h4.le h2 2)
      _ = _ := by field_simp
  have h4 : (r ^ 2 / a ^ 2) ^ 2 ≤ 4 * U r x := by
    have h5 : 1 + sq x / r ^ 2 ≤ 2 * (a ^ 2 / r ^ 2) := by
      rw [← ha2]
      have : 1 ≤ a ^ 2 / r ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hr.le hra 2
      linarith
    have h6 := U_anti h5
    have h7 : 1 ≤ 2 * (a ^ 2 / r ^ 2) := (one_le_base r x).trans h5
    have h8 : (2 * (a ^ 2 / r ^ 2)) ^ (-2 : ℝ) ≤ (2 * (a ^ 2 / r ^ 2)) ^ (-(5 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h7 (by norm_num)
    have h9 : (2 * (a ^ 2 / r ^ 2)) ^ (-2 : ℝ) = (r ^ 2 / a ^ 2) ^ 2 / 4 := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp; norm_num
    rw [h9] at h8; linarith
  have e : (8 * d * ε * r ^ 2 / a ^ 2) ^ 2 = 64 * d ^ 2 * ε ^ 2 * (r ^ 2 / a ^ 2) ^ 2 := by
    field_simp; norm_num
  calc _ ≤ 2 * d * (2 * (64 * d ^ 2 * ε ^ 2 * (4 * U r x))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (h3.trans ?_)) (by positivity)
        rw [e]; gcongr
    _ = _ := by ring

omit [NeZero d] in
/-- Near the region the weight is bounded below. -/
lemma U_near {r R : ℝ} (hr : 0 < r) {x : Site d} (hx : sq x ≤ (2 * (R + 1) * r) ^ 2) :
    (1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ) ≤ U r x := by
  refine U_anti ?_
  have : sq x / r ^ 2 ≤ (2 * (R + 1)) ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The constant comparing visit probabilities with the weight of the starting point. -/
noncomputable def hitC (d : ℕ) (R : ℝ) : ℝ :=
  1024 * d ^ 3 + ((1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ))⁻¹

lemma hitC_pos (R : ℝ) : 0 < hitC d R := by
  have := d_pos (d := d); unfold hitC; positivity

lemma hit_le {r R ε : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : (ℓ : ℝ) ≤ ε * r ^ 2) (x : Site d) : Pr (Hit r R ℓ x) ≤ hitC d R * U r x := by
  have hd := d_pos (d := d)
  have hU := U_pos r x
  have hc : 0 < (1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ) := by positivity
  rcases le_total (sq x) ((2 * (R + 1) * r) ^ 2) with h | h
  · have h1 := U_near hr h
    have h2 : 1 ≤ ((1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ))⁻¹ * U r x := by
      rw [inv_mul_eq_div, one_le_div hc]; exact h1
    refine (Pr_le_one _).trans (h2.trans ?_)
    unfold hitC
    have : 0 ≤ 1024 * (d : ℝ) ^ 3 * U r x := by positivity
    linarith
  · refine (hit_far hr hR hε hℓ1 hℓ h).trans ?_
    unfold hitC
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h2 : 0 ≤ ((1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ))⁻¹ * U r x := by positivity
    have h3 : 1024 * (d : ℝ) ^ 3 * ε ^ 2 * U r x ≤ 1024 * d ^ 3 * 1 * U r x := by gcongr
    linarith

/-- Exponential bound for centred functionals of the pieces. -/
theorem noise {ℓ : ℕ} {F : ℕ → Steps d → Steps d → ℝ} {H : Site d → Set (Steps d)} {b τ : ℝ}
    (hH : ∀ y, Dep ℓ (· ∈ H y)) (hF1 : ∀ j ω', Dep (j * ℓ) fun ω => F j ω ω')
    (hF2 : ∀ j ω, Dep ℓ (F j ω)) (hτ : 0 ≤ τ) (hτb : 2 * τ * b ≤ 1) (x : Site d)
    (hF : ∀ j ω ω', |F j ω ω'| ≤ b ∧ (ω' ∉ H (x + pos ω (j * ℓ)) → F j ω ω' = 0)) (t : ℝ) :
    Pr {ω | ∃ M : ℕ, t ≤ τ * (∑ j ∈ Finset.range M, (F j ω (shift (j * ℓ) ω) -
      ∫ ω', F j ω ω' ∂(W d))) - τ ^ 2 * b ^ 2 * ∑ j ∈ Finset.range M, Pr (H (x + pos ω (j * ℓ)))} ≤
      Real.exp (-t) := by
  let D : ℕ → Steps d → ℝ := fun j ω => F j ω (shift (j * ℓ) ω) - ∫ ω', F j ω ω' ∂(W d)
  have hD : ∀ j, Dep (j * ℓ + ℓ) (D j) := fun j ω ω' h => by
    have h1 : ∀ ω'', F j ω ω'' = F j ω' ω'' := fun ω'' => hF1 j ω'' ω ω' fun i hi => h i (by omega)
    have h2 : F j ω' (shift (j * ℓ) ω) = F j ω' (shift (j * ℓ) ω') :=
      hF2 j ω' _ _ fun i hi => h _ (by omega)
    simp only [D, h1, h2]
  let Y : ℕ → Steps d → ℝ := fun M ω => τ * (∑ j ∈ Finset.range M, D j ω) -
    τ ^ 2 * b ^ 2 * ∑ j ∈ Finset.range M, Pr (H (x + pos ω (j * ℓ)))
  have hY : ∀ M, Dep (M * ℓ) (Y M) := fun M => by
    refine (Dep.sum (f := D) fun j hj => ?_).comp2
      (Dep.sum (f := fun j ω => Pr (H (x + pos ω (j * ℓ)))) fun j hj => ?_)
      fun a c => τ * a - τ ^ 2 * b ^ 2 * c
    · exact (hD j).mono (by have := Finset.mem_range.1 hj; nlinarith)
    · exact (dep_pos (Nat.mul_le_mul_right ℓ (Finset.mem_range.1 hj).le)).comp fun y => Pr (H (x + y))
  have hv := ville (d := d) (t := fun k => k * ℓ) (ℓ := fun _ => ℓ) (by simp) (fun k => by ring)
    (Z := fun M ω => Real.exp (Y M ω - t)) (c := Real.exp (-t)) ?_ ?_ ?_ ?_
  · refine (Pr_mono ?_).trans hv
    rintro ω ⟨M, hM⟩
    exact ⟨M, Real.one_le_exp (sub_nonneg.2 hM)⟩
  · exact fun M => (hY M).comp fun a => Real.exp (a - t)
  · intro M ω; positivity
  · intro M ω
    set y := x + pos ω (M * ℓ) with hy
    set I := ∫ ω', F M ω ω' ∂(W d) with hI
    have hFi : Integrable (F M ω) (W d) := (hF2 M ω).integrable
    have e : ∀ ω', Real.exp (Y (M + 1) (splice (M * ℓ) ω ω') - t) =
        Real.exp (Y M ω - t) * Real.exp (-(τ ^ 2 * b ^ 2 * Pr (H y))) *
          Real.exp (τ * (F M ω ω' - I)) := fun ω' => by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have e1 : Y (M + 1) (splice (M * ℓ) ω ω') = Y M (splice (M * ℓ) ω ω') +
          τ * D M (splice (M * ℓ) ω ω') -
          τ ^ 2 * b ^ 2 * Pr (H (x + pos (splice (M * ℓ) ω ω') (M * ℓ))) := by
        simp only [Y, Finset.sum_range_succ]; ring
      have e2 : D M (splice (M * ℓ) ω ω') = F M ω ω' - I := by
        have h1 : ∀ ω'', F M (splice (M * ℓ) ω ω') ω'' = F M ω ω'' := fun ω'' => (hF1 M ω'').splice ω ω'
        simp only [D, h1, shift_splice, hI]
      rw [e1, (hY M).splice, e2, pos_splice_le le_rfl, ← hy]; ring
    simp only [e]
    rw [integral_const_mul]
    have hIb : |I| ≤ b := (abs_integral_le_integral_abs).trans ((integral_mono hFi.abs
      (integrable_const b) fun ω' => (hF M ω ω').1).trans (by simp))
    have hsq : ∫ ω', F M ω ω' ^ 2 ∂(W d) ≤ b ^ 2 * Pr (H y) := by
      have hm : MeasurableSet (H y) := (hH y).measurableSet
      rw [Pr_eq_integral hm, ← integral_const_mul]
      refine integral_mono (((hF2 M ω).comp (· ^ 2)).integrable)
        (((integrable_const (1 : ℝ)).indicator hm).const_mul _) fun ω' => ?_
      beta_reduce
      by_cases h : ω' ∈ H y
      · rw [indicator_of_mem h, mul_one]
        have := (hF M ω ω').1
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · rw [indicator_of_notMem h, (hF M ω ω').2 h]; simp
    have hexp : ∫ ω', Real.exp (τ * (F M ω ω' - I)) ∂(W d) ≤ 1 + τ ^ 2 * (b ^ 2 * Pr (H y)) := by
      have h1 : ∀ ω', Real.exp (τ * (F M ω ω' - I)) ≤
          1 + τ * (F M ω ω' - I) + τ ^ 2 * (F M ω ω' ^ 2 - 2 * I * F M ω ω' + I ^ 2) := fun ω' => by
        have h2 : |τ * (F M ω ω' - I)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hτ]
          have : |F M ω ω' - I| ≤ 2 * b := (abs_sub _ _).trans (by linarith [(hF M ω ω').1])
          nlinarith
        have h3 := Real.abs_exp_sub_one_sub_id_le h2
        have h4 := (abs_le.1 h3).2
        nlinarith
      have hi2 : Integrable (fun ω' => F M ω ω' ^ 2) (W d) := ((hF2 M ω).comp (· ^ 2)).integrable
      refine (integral_mono (((hF2 M ω).comp fun a => Real.exp (τ * (a - I))).integrable)
        (((hF2 M ω).comp fun a => 1 + τ * (a - I) + τ ^ 2 * (a ^ 2 - 2 * I * a + I ^ 2)).integrable)
        h1).trans ?_
      have h5 : ∫ ω', (1 + τ * (F M ω ω' - I) + τ ^ 2 * (F M ω ω' ^ 2 - 2 * I * F M ω ω' + I ^ 2)) ∂(W d)
          = 1 + τ ^ 2 * ((∫ ω', F M ω ω' ^ 2 ∂(W d)) - I ^ 2) := by
        have e3 : ∀ ω', 1 + τ * (F M ω ω' - I) + τ ^ 2 * (F M ω ω' ^ 2 - 2 * I * F M ω ω' + I ^ 2) =
            (1 - τ * I + τ ^ 2 * I ^ 2) + ((τ - 2 * τ ^ 2 * I) * F M ω ω' + τ ^ 2 * F M ω ω' ^ 2) :=
          fun ω' => by ring
        simp only [e3]
        have hmix : Integrable (fun ω' => (τ - 2 * τ ^ 2 * I) * F M ω ω' + τ ^ 2 * F M ω ω' ^ 2) (W d) :=
          ((hF2 M ω).comp fun a => (τ - 2 * τ ^ 2 * I) * a + τ ^ 2 * a ^ 2).integrable
        rw [integral_add (integrable_const _) hmix, integral_add (hFi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, ← hI]
        simp; ring
      rw [h5]
      have : 0 ≤ I ^ 2 := by positivity
      have h6 : 0 ≤ τ ^ 2 := by positivity
      nlinarith
    have h1 := Real.add_one_le_exp (τ ^ 2 * b ^ 2 * Pr (H y))
    have h2 : Real.exp (-(τ ^ 2 * b ^ 2 * Pr (H y))) * Real.exp (τ ^ 2 * b ^ 2 * Pr (H y)) = 1 := by
      rw [← Real.exp_add]; simp
    calc _ ≤ Real.exp (Y M ω - t) * Real.exp (-(τ ^ 2 * b ^ 2 * Pr (H y))) *
          Real.exp (τ ^ 2 * b ^ 2 * Pr (H y)) :=
          mul_le_mul_of_nonneg_left (hexp.trans (by linarith)) (by positivity)
      _ = _ := by rw [mul_assoc, h2, mul_one]
  · intro ω; simp [Y]

end PartialCubeProfiles
