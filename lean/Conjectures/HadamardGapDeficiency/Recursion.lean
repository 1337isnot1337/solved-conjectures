import Conjectures.HadamardGapDeficiency.Scale

/-!
# The four lemmas at a record

This file defines the records of a finite lacunary sum `F` and turns `F`, seen from a record, into
the normalized data of `Interval`. It then states Lemmas 1, 2, 3 and 4 of the written proof for
`F` itself. The constants depend only on the ratio `q` and on the parameters of the lemma.
-/

open MeasureTheory Real Complex Filter Topology Finset
open scoped ENNReal

namespace HadamardGapDeficiency

/-- Hadamard gaps with ratio `q`. -/
structure Gap (q : ℝ) (n : ℕ → ℕ) : Prop where
  one_lt : 1 < q
  pos : 1 ≤ n 0
  gap : ∀ k, q * n k ≤ n (k + 1)

namespace Gap
variable {q : ℝ} {n : ℕ → ℕ}

lemma lac (H : Gap q n) : Lac q fun k => (n k : ℝ) :=
  ⟨H.one_lt, by exact_mod_cast H.pos, H.gap⟩

lemma cpos (H : Gap q n) (k : ℕ) : (0 : ℝ) < n k := H.lac.pos k

lemma strictMono (H : Gap q n) : StrictMono n := strictMono_nat_of_lt_succ fun k => by
  have h1 := H.gap k
  have h2 := H.cpos k
  have : (n k : ℝ) < n (k + 1) := by nlinarith [H.one_lt]
  exact_mod_cast this

end Gap

/-- The tail energy `T_k`. -/
noncomputable def T (c : ℕ → ℂ) (N k : ℕ) : ℝ := ∑ j ∈ Ico k N, ‖c j‖ ^ 2

/-- The records of the written proof. -/
def Rec (c : ℕ → ℂ) (n : ℕ → ℕ) (N m : ℕ) : Prop := ∀ k ≤ m, T c N k * n k ≤ T c N m * n m

/-- The polynomial `A + ∑ c_k X^{n_k}`. -/
noncomputable def poly (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) : Polynomial ℂ :=
  Polynomial.C A + ∑ k ∈ range N, Polynomial.C (c k) * Polynomial.X ^ n k

/-- The value of `F` at `u + iη`. -/
noncomputable def Fv (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (η u : ℝ) : ℂ :=
  (poly A c n N).eval (pt u η)

lemma bd_eq_pt (u y x : ℝ) : bd u y x = pt (u + y * x) 0 := by simp [bd, pt]

lemma continuous_Fv (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (η : ℝ) :
    Continuous (Fv A c n N η) := by
  unfold Fv
  refine (Polynomial.continuous _).comp ?_
  unfold pt; fun_prop

/-- The coefficients of the sum seen from `u + iη`. -/
noncomputable def co (c : ℕ → ℂ) (n : ℕ → ℕ) (u η : ℝ) (k : ℕ) : ℂ :=
  c k * pt u η ^ n k

lemma norm_co (c : ℕ → ℂ) (n : ℕ → ℕ) (u η : ℝ) (k : ℕ) :
    ‖co c n u η k‖ = ‖c k‖ * rexp (-(n k * η)) := by
  rw [co, norm_mul, norm_pow, norm_pt, ← Real.exp_nat_mul]; congr 2; ring

lemma pt_add (u η v : ℝ) : pt (u + v) η = pt u η * cexp (v * I) := by
  rw [pt, pt, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

lemma pt_height (u a b : ℝ) : pt u (a + b) = pt u a * (rexp (-b) : ℂ) := by
  rw [pt, pt, neg_add, Real.exp_add]; push_cast; ring

/-- The sum on the horizontal line of height `η` in the units of the record. -/
lemma Fv_eq_G (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (u η : ℝ) {y : ℝ} (t : ℝ) :
    Fv A c n N η (u + y * t) = G A (co c n u η) (fun k => n k * y) N t := by
  simp only [Fv, poly, G, S, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [pt_add, mul_pow, co, mul_assoc, ex, ← Complex.exp_nat_mul]
  congr 3; push_cast; ring

section
variable {q : ℝ} {n : ℕ → ℕ} {c : ℕ → ℂ} {N : ℕ}

lemma T_nonneg (c : ℕ → ℂ) (N k : ℕ) : 0 ≤ T c N k := sum_nonneg fun _ _ => by positivity

lemma T_anti (c : ℕ → ℂ) (N : ℕ) : Antitone (T c N) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun _ _ _ => by positivity

lemma T_eq_zero {k : ℕ} (h : N ≤ k) : T c N k = 0 := by simp [T, Ico_eq_empty_of_le h]

lemma norm_sq_le_T (hc : ∀ k ≥ N, c k = 0) (k : ℕ) : ‖c k‖ ^ 2 ≤ T c N k := by
  rcases lt_or_ge k N with h | h
  · exact single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun _ _ => by positivity)
      (mem_Ico.2 ⟨le_rfl, h⟩)
  · rw [hc k h, T_eq_zero h]; simp

lemma T_sub {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    T c N a = ∑ k ∈ Ico a b, ‖c k‖ ^ 2 + T c N b :=
  (sum_Ico_consecutive _ hab hb).symm

/-- A record gives normalized data, at every height. -/
lemma dat (H : Gap q n) (hc : ∀ k ≥ N, c k = 0) {m : ℕ} (hm : Rec c n N m) (u : ℝ) {η : ℝ}
    (hη : 0 ≤ η) :
    Dat q √(T c N m) m (fun k => n k * (n m : ℝ)⁻¹) (co c n u η) := by
  have hm0 := H.cpos m
  have hle : ∀ k, ‖co c n u η k‖ ≤ ‖c k‖ := fun k => by
    rw [norm_co]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  refine ⟨H.one_lt, Real.sqrt_nonneg _, fun k => ?_, fun k => ?_, ?_, fun k hk => ?_,
    fun k hk => ?_, fun N' => ?_⟩
  · exact mul_pos (H.cpos k) (inv_pos.2 hm0)
  · rw [← mul_assoc]; gcongr; exact H.gap k
  · exact mul_inv_cancel₀ hm0.ne'
  · refine (hle k).trans ?_
    have hk0 := H.cpos k
    have h1 := hm k hk.le
    have h2 := norm_sq_le_T hc k
    have h3 : ‖c k‖ ^ 2 ≤ T c N m * (n k * (n m : ℝ)⁻¹)⁻¹ := by
      refine h2.trans ?_
      rw [mul_inv, inv_inv, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hk0]
      exact h1
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (T_nonneg _ _ _)]
    exact Real.le_sqrt_of_sq_le h3
  · refine (hle k).trans (Real.le_sqrt_of_sq_le ((norm_sq_le_T hc k).trans (T_anti c N hk)))
  · rw [Real.sq_sqrt (T_nonneg _ _ _)]
    calc _ ≤ ∑ i ∈ range N', ‖c (m + i)‖ ^ 2 := by
          gcongr with i; exact hle _
      _ = ∑ k ∈ Ico m (m + N'), ‖c k‖ ^ 2 := by rw [sum_Ico_eq_sum_range]; simp
      _ ≤ T c N m := by
          rw [T, ← sum_subset (s₁ := (Ico m (m + N')).filter (· < N)) (filter_subset _ _)]
          · refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
            have := mem_filter.1 hk
            exact mem_Ico.2 ⟨(mem_Ico.1 this.1).1, this.2⟩
          · intro k hk hk2
            rw [hc k (not_lt.1 fun h => hk2 (mem_filter.2 ⟨hk, h⟩))]; simp

/-- The mean value that is bounded in the recursion. -/
noncomputable def W (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (s y u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (log⁺ (s * ‖Fv A c n N 0 (u + y * x)‖⁻¹)) ∂P

lemma measurable_logF (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (s : ℝ) :
    Measurable fun u => ENNReal.ofReal (log⁺ (s * ‖Fv A c n N 0 u‖⁻¹)) := by
  have := (continuous_Fv A c n N 0).measurable
  exact (Real.continuous_posLog.measurable.comp (by fun_prop)).ennreal_ofReal

lemma poly_ne_zero {A : ℂ} {u η : ℝ} (h : Fv A c n N η u ≠ 0) : poly A c n N ≠ 0 := by
  intro h0; apply h; rw [Fv, h0, Polynomial.eval_zero]

/-- Lemma 1 of the written proof. -/
lemma lemma_one (hq : 1 < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ) (m : ℕ)
    (u : ℝ), Gap q n → (∀ k ≥ N, c k = 0) → Rec c n N m → 0 < T c N m →
    ∫ x, ‖Fv A c n N 0 (u + (n m : ℝ)⁻¹ * x) - Fv A c n N (n m : ℝ)⁻¹ u‖ ∂P
      ≤ C * √(T c N m) := by
  obtain ⟨C, hC, h⟩ := mean_oscillation hq
  refine ⟨C, hC, fun n c N A m u H hc hm hT => ?_⟩
  have hmN : m ≤ N := by
    by_contra hcon; rw [T_eq_zero (by omega)] at hT; exact lt_irrefl _ hT
  have h1 := h _ m _ _ A (N - m) (dat H hc hm u le_rfl) (Real.sqrt_pos.2 hT)
  rw [Nat.add_sub_cancel' hmN] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ext x
  rw [Fv_eq_G]
  congr 2
  simp only [Fv, poly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [co, mul_assoc]
  congr 1
  have : pt u (n m : ℝ)⁻¹ = pt u 0 * (rexp (-(n m : ℝ)⁻¹) : ℂ) := by
    rw [← pt_height, zero_add]
  rw [this, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 3; ring

/-- Lemma 2 of the written proof. -/
lemma lemma_two (hq : 1 < q) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ) (m : ℕ) (u t₁ : ℝ), Gap q n → (∀ k ≥ N, c k = 0) →
    Rec c n N m → 0 < T c N m → |t₁| ≤ Λ →
    δ * √(T c N m) ≤ ‖Fv A c n N (n m : ℝ)⁻¹ (u + (n m : ℝ)⁻¹ * t₁)‖ →
    W A c n N √(T c N m) (n m : ℝ)⁻¹ u ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := lemma_one hq
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  refine ⟨(2 + 2 * Λ ^ 2) * (Real.log (1 / δ) + C / δ), by positivity, ?_⟩
  intro n c N A m u t₁ H hc hm hT ht hF
  set s := √(T c N m)
  have hs : 0 < s := Real.sqrt_pos.2 hT
  set y := (n m : ℝ)⁻¹
  have hy : 0 < y := inv_pos.2 (H.cpos m)
  set u₁ := u + y * t₁
  set M := ‖Fv A c n N y u₁‖
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hF
  have hF0 : Fv A c n N y u₁ ≠ 0 := norm_pos_iff.1 hM
  have hp := poly_ne_zero hF0
  have h1 := h n c N A m u₁ H hc hm hT
  have hbd : ∀ x, Fv A c n N 0 (u₁ + y * x) = (poly A c n N).eval (bd u₁ y x) := fun x => by
    rw [Fv, bd_eq_pt]
  obtain ⟨hi, hle⟩ := log_poly u₁ hy hp
  have hle := hle hF0
  have hcF : Continuous fun x => Fv A c n N 0 (u₁ + y * x) :=
    (continuous_Fv A c n N 0).comp (by fun_prop)
  -- the difference is bounded, hence integrable
  have hbF : ∃ K, ∀ x, ‖Fv A c n N 0 (u₁ + y * x)‖ ≤ K := by
    refine ⟨‖A‖ + ∑ k ∈ range N, ‖co c n u₁ 0 k‖, fun x => ?_⟩
    rw [Fv_eq_G, G, S]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le_of_le _ fun k _ => ?_))
    rw [norm_mul, norm_ex, mul_one]
  obtain ⟨K, hK⟩ := hbF
  have hdi : Integrable (fun x => ‖Fv A c n N 0 (u₁ + y * x) - Fv A c n N y u₁‖) P :=
    ((integrable_of_bdd hcF hK).sub (integrable_const _)).norm
  let g : ℝ → ℝ := fun x => log⁺ (M * ‖Fv A c n N 0 (u₁ + y * x)‖⁻¹)
  let g' : ℝ → ℝ := fun x => log⁺ (‖Fv A c n N 0 (u₁ + y * x)‖ / M)
  have hg' : ∀ x, g' x ≤ ‖Fv A c n N 0 (u₁ + y * x) - Fv A c n N y u₁‖ / M := by
    intro x
    have t1 : ‖Fv A c n N 0 (u₁ + y * x)‖ ≤ ‖Fv A c n N 0 (u₁ + y * x) - Fv A c n N y u₁‖ + M := by
      have := norm_add_le (Fv A c n N 0 (u₁ + y * x) - Fv A c n N y u₁) (Fv A c n N y u₁)
      rwa [sub_add_cancel] at this
    simp only [g', Real.posLog_def]
    refine max_le (by positivity) ?_
    rcases (norm_nonneg (Fv A c n N 0 (u₁ + y * x))).eq_or_lt with h0 | h0
    · rw [← h0, zero_div]
      refine Real.log_zero.le.trans ?_
      positivity
    · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add, div_add_one hM.ne']
      gcongr
  have ig' : Integrable g' P := by
    refine (hdi.div_const M).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_posLog.measurable.comp (by have := hcF.measurable; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]; exact hg' x
  have hgg : g =ᵐ[P] fun x => g' x + Real.log M - Real.log ‖(poly A c n N).eval (bd u₁ y x)‖ := by
    filter_upwards [ae_eval_ne_zero u₁ hy hp] with x hx
    have hx' : 0 < ‖(poly A c n N).eval (bd u₁ y x)‖ := norm_pos_iff.2 hx
    have e := Real.posLog_sub_posLog_inv (x := ‖(poly A c n N).eval (bd u₁ y x)‖ / M)
    rw [Real.log_div hx'.ne' hM.ne', inv_div, div_eq_mul_inv M] at e
    simp only [g, g', hbd]
    linarith
  have i3 : Integrable (fun x => g' x + Real.log M) P := ig'.add (integrable_const _)
  have ig : Integrable g P := (integrable_congr hgg).2 (i3.sub hi)
  have hgint : ∫ x, g x ∂P ≤ C / δ := by
    rw [integral_congr_ae hgg, integral_sub i3 hi, integral_add ig' (integrable_const _)]
    have b1 : ∫ x, g' x ∂P ≤ C * s / M := by
      calc _ ≤ ∫ x, ‖Fv A c n N 0 (u₁ + y * x) - Fv A c n N y u₁‖ / M ∂P :=
            integral_mono ig' (hdi.div_const M) hg'
        _ ≤ _ := by rw [integral_div]; gcongr
    have b2 : C * s / M ≤ C / δ := by
      rw [div_le_div_iff₀ hM hδ]
      calc C * s * δ = C * (δ * s) := by ring
        _ ≤ _ := by gcongr
    have b3 : Real.log M ≤ ∫ x, Real.log ‖(poly A c n N).eval (bd u₁ y x)‖ ∂P := hle
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  -- return to the centre `u`
  have hmeas : Measurable fun x => ENNReal.ofReal (log⁺ (s * ‖Fv A c n N 0 (u + y * x)‖⁻¹)) :=
    (measurable_logF A c n N s).comp (by fun_prop)
  calc _ ≤ ENNReal.ofReal (2 + 2 * Λ ^ 2)
        * ∫⁻ x, ENNReal.ofReal (log⁺ (s * ‖Fv A c n N 0 (u + y * (x + t₁))‖⁻¹)) ∂P :=
        lintegral_P_shift ht hmeas
    _ ≤ ENNReal.ofReal (2 + 2 * Λ ^ 2) * ∫⁻ x, ENNReal.ofReal (Real.log (1 / δ) + g x) ∂P := by
        gcongr with x
        have e : u + y * (x + t₁) = u₁ + y * x := by simp only [u₁]; ring
        rw [e]
        calc _ ≤ log⁺ (1 / δ * (M * ‖Fv A c n N 0 (u₁ + y * x)‖⁻¹)) := by
              refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) ?_
              rw [← mul_assoc]
              gcongr
              rw [one_div, le_inv_mul_iff₀ hδ]; exact hF
          _ ≤ _ := Real.posLog_mul.trans_eq (by
              rw [Real.posLog_eq_log (x := 1 / δ) (by
                rw [abs_of_pos (by positivity)]; exact one_le_one_div hδ hδ1)])
    _ = ENNReal.ofReal ((2 + 2 * Λ ^ 2) * ∫ x, (Real.log (1 / δ) + g x) ∂P) := by
        have i5 : Integrable (fun x => Real.log (1 / δ) + g x) P := (integrable_const _).add ig
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
          i5 (Eventually.of_forall fun x =>
            add_nonneg hl Real.posLog_nonneg)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_add (integrable_const _) ig]
        simp only [integral_const, probReal_univ, one_smul]
        gcongr

/-- Lemma 3 of the written proof, combined with Lemma 2. -/
lemma lemma_three (hq : 1 < q) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ) (m k : ℕ) (u : ℝ), Gap q n → (∀ k ≥ N, c k = 0) →
    Rec c n N m → 0 < T c N m → m ≤ k → k < N → (n k : ℝ) ≤ 2 * n m →
    δ₀ * √(T c N m) ≤ ‖c k‖ → W A c n N √(T c N m) (n m : ℝ)⁻¹ u ≤ ENNReal.ofReal C := by
  obtain ⟨Λ, δ, _, hδ, h⟩ := exists_large hq (show 0 < rexp (-2) * δ₀ by positivity)
  obtain ⟨C, hC, h2⟩ := lemma_two hq Λ (show 0 < min δ 1 by positivity) (min_le_right _ _)
  refine ⟨C, hC, fun n c N A m k u H hc hm hT hmk hkN hk hck => ?_⟩
  have hm0 := H.cpos m
  have hs : 0 < √(T c N m) := Real.sqrt_pos.2 hT
  obtain ⟨t, ht, hG⟩ := h _ m _ _ A (N - m) (k - m) (dat H hc hm u (η := (n m : ℝ)⁻¹)
    (by positivity)) hs (by omega) (by
      rw [Nat.add_sub_cancel' hmk, norm_co, mul_assoc, mul_comm]
      gcongr
      rw [← div_eq_mul_inv, div_le_iff₀ hm0]; exact hk)
  rw [Nat.add_sub_cancel' (by omega), ← Fv_eq_G] at hG
  refine h2 n c N A m u t H hc hm hT ht (le_trans ?_ hG)
  gcongr; exact min_le_left _ _

/-- Lemma 4 of the written proof. -/
lemma lemma_four (hq : 1 < q) : ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (N : ℕ) (A : ℂ) (m m' : ℕ) (u : ℝ), Gap q n → (∀ k ≥ N, c k = 0) →
    Rec c n N m → 0 < T c N m → m < m' → m' ≤ N → T c N m' ≤ T c N m / 2 →
    c₀ ≤ P.real {x | c₁ * √(T c N m) ≤ ‖Fv A c n N (n m' : ℝ)⁻¹
      (u + ((n m : ℝ)⁻¹ - (n m' : ℝ)⁻¹) * x)‖} := by
  obtain ⟨R, c₁, c₀, hR, hc₁, hc₀, h⟩ := large_proportion hq
    (show 0 < rexp (-2) / 2 by positivity)
  have hg : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨κ, hκ, hP⟩ := unif_le_P hR hg
  refine ⟨min c₁ 1, min (κ * c₀) 1, by positivity, min_le_right _ _, by positivity,
    min_le_right _ _, ?_⟩
  intro n c N A m m' u H hc hm hT hmm hmN hhalf
  have hm0 := H.cpos m
  have hm0' := H.cpos m'
  have hs : 0 < √(T c N m) := Real.sqrt_pos.2 hT
  have hD := dat H hc hm u (η := (n m' : ℝ)⁻¹) (by positivity)
  have h1 := h _ m _ _ A (N - m) hD hs (by
    rw [Real.sq_sqrt hT.le]
    have e1 := T_sub (c := c) hmm.le hmN
    calc rexp (-2) / 2 * T c N m ≤ rexp (-2) * ∑ k ∈ Ico m m', ‖c k‖ ^ 2 := by
          have : T c N m / 2 ≤ ∑ k ∈ Ico m m', ‖c k‖ ^ 2 := by linarith
          have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-2)).le
          linarith
      _ ≤ ∑ k ∈ Ico m m', ‖co c n u (n m' : ℝ)⁻¹ k‖ ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun k hk => ?_
          rw [norm_co, mul_pow, mul_comm, ← Real.exp_nat_mul]
          gcongr
          have h3 : (n k : ℝ) ≤ n m' := by
            exact_mod_cast H.strictMono.monotone (mem_Ico.1 hk).2.le
          have h4 : (n k : ℝ) * (n m' : ℝ)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hm0']; exact h3
          push_cast; linarith
      _ ≤ ∑ k ∈ Ico m N, ‖co c n u (n m' : ℝ)⁻¹ k‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hmN) fun _ _ _ => by positivity
      _ = _ := by rw [sum_Ico_eq_sum_range])
  rw [Nat.add_sub_cancel' (by omega)] at h1
  have hgap := H.lac.lt_gap hmm
  have hr0 : 0 < (n m : ℝ) / n m' := by positivity
  have hr1 : (n m : ℝ) / n m' ≤ q⁻¹ := by
    rw [div_le_iff₀ hm0', ← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]; exact hgap
  have hcG : Continuous fun t => ‖G A (co c n u (n m' : ℝ)⁻¹) (fun k => n k * (n m : ℝ)⁻¹) N t‖ := by
    unfold G; fun_prop
  have h2 := hP (1 - n m / n m') (by linarith) (by linarith) _
    (isClosed_le (continuous_const (y := c₁ * √(T c N m))) hcG).measurableSet
  refine (min_le_left _ _).trans (le_trans (by gcongr) (h2.trans (measureReal_mono fun x hx => ?_)))
  have hx : c₁ * √(T c N m) ≤ ‖G A (co c n u (n m' : ℝ)⁻¹) (fun k => n k * (n m : ℝ)⁻¹) N
    ((1 - n m / n m') * x)‖ := hx
  rw [← Fv_eq_G] at hx
  have e : u + (n m : ℝ)⁻¹ * ((1 - n m / n m') * x)
      = u + ((n m : ℝ)⁻¹ - (n m' : ℝ)⁻¹) * x := by field_simp
  rw [e] at hx
  refine le_trans ?_ hx
  gcongr; exact min_le_left _ _

end
end HadamardGapDeficiency
