import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weierstrass division for real analytic functions

For a real analytic function `g` near the origin of `ℝ × F`, with `F` finite dimensional, such that
`z ↦ g (z, 0)` does not vanish identically near `0`, every real analytic `f` can be divided by `g`
with a remainder that is a polynomial in `z` with coefficients analytic on `F`.

The proof substitutes a multiple of the shift operator on `ℓ¹` for `z`, and inverts an operator that
depends analytically on the parameter in `F`.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace RubelLightOpenCriterion

section Substitution

variable {E κ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]

/-- The multilinear mapping `v ↦ v 0 (j 0) * ⋯ * v (n - 1) (j (n - 1))`. -/
noncomputable def word (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] {n : ℕ} (j : Fin n → κ) :
    (κ → A) [×n]→L[ℝ] A :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
    (fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ A) (j i))

omit [CompleteSpace A] in
lemma norm_word_le {n : ℕ} (j : Fin n → κ) : ‖word A j‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa using norm_le_pi_norm x (j i)

/-- The power series of `f` in coordinates, read as a power series on tuples of elements of a
Banach algebra. -/
noncomputable def substSeries (p : FormalMultilinearSeries ℝ E ℝ) (e : κ → E) :
    FormalMultilinearSeries ℝ (κ → A) A := fun n ↦
  ∑ j : Fin n → κ, p n (fun i ↦ e (j i)) • word A j

omit [CompleteSpace A] in
lemma norm_substSeries_le (p : FormalMultilinearSeries ℝ E ℝ) (e : κ → E) {M : ℝ}
    (hM : ∀ k, ‖e k‖ ≤ M) (n : ℕ) :
    ‖substSeries (A := A) p e n‖ ≤ ‖p n‖ * (Fintype.card κ * M) ^ n := by
  have h1 : ∀ j : Fin n → κ, ‖p n (fun i ↦ e (j i)) • word A j‖ ≤ ‖p n‖ * M ^ n := by
    intro j
    have h2 : ‖p n (fun i ↦ e (j i))‖ ≤ ‖p n‖ * M ^ n := by
      refine ((p n).le_opNorm _).trans ?_
      gcongr
      calc ∏ i, ‖e (j i)‖ ≤ ∏ _i : Fin n, M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hM _)
        _ = M ^ n := by simp
    have h3 := ContinuousMultilinearMap.opNorm_smul_le (p n (fun i ↦ e (j i))) (word A j)
    have h4 : ‖p n (fun i ↦ e (j i))‖ * ‖word A j‖ ≤ ‖p n (fun i ↦ e (j i))‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_word_le j) (norm_nonneg _)
    exact (h3.trans h4).trans (by rwa [mul_one])
  have h5 : ‖substSeries (A := A) p e n‖ ≤ ∑ j : Fin n → κ, ‖p n (fun i ↦ e (j i)) • word A j‖ :=
    norm_sum_le Finset.univ (fun j : Fin n → κ ↦ p n (fun i ↦ e (j i)) • word A j)
  refine (h5.trans (Finset.sum_le_sum fun j _ ↦ h1 j)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_pow, Nat.cast_pow]
  ring

/-- Substitution of elements of a Banach algebra into a real analytic function. The functional `χ`
in the last part plays the role of the evaluation at the point `v`. -/
theorem exists_subst {f : E → ℝ} (hf : AnalyticAt ℝ f 0) (e : κ → E) (ℓ : κ → E → ℝ)
    (hℓ : ∀ v, ∑ k, ℓ k v • e k = v) :
    ∃ ρ > 0, ∃ Φ : (κ → A) → A, (∀ b, ‖b‖ < ρ → AnalyticAt ℝ Φ b) ∧
      ∀ b, ‖b‖ < ρ → ∀ v : E, ‖v‖ < ρ → ∀ χ : A →L[ℝ] ℝ,
        (∀ k a, χ (b k * a) = ℓ k v * χ a) → χ (Φ b) = f v * χ 1 := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖e k‖ ≤ M :=
    ⟨∑ k, ‖e k‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun k ↦
      Finset.single_le_sum (f := fun k ↦ ‖e k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)⟩
  set N : ℝ := Fintype.card κ * M + 1 with hN
  have hN0 : 0 < N := by positivity
  let q := substSeries (A := A) p e
  obtain ⟨C, hC0, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hrR.trans_le hp.r_le)
  let s : ℝ≥0 := r / ⟨N, hN0.le⟩
  have hs0 : 0 < s := div_pos hr0' hN0
  have hqr : (s : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n ↦ ?_
    have h1 := norm_substSeries_le (A := A) p e hM n
    have h2 : (s : ℝ) = r / N := rfl
    calc ‖q n‖ * (s : ℝ) ^ n ≤ (‖p n‖ * N ^ n) * (r / N) ^ n := by
          rw [h2]; gcongr; refine h1.trans ?_; gcongr; simp [hN]
      _ = ‖p n‖ * (r : ℝ) ^ n := by rw [div_pow]; field_simp
      _ ≤ C := hC n
  have hq := q.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hs0) hqr)
  refine ⟨min s r, lt_min hs0 hr0', q.sum, fun b hb ↦ ?_, fun b hb v hv χ hχ ↦ ?_⟩
  · refine hq.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    refine lt_of_lt_of_le ?_ hqr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 (hb.trans_le (min_le_left _ _))
  · have hbq : b ∈ Metric.eball (0 : κ → A) q.radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      refine lt_of_lt_of_le ?_ hqr
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 (hb.trans_le (min_le_left _ _))
    have hvp : v ∈ Metric.eball (0 : E) R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      refine lt_trans ?_ hrR
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0').2 (hv.trans_le (min_le_right _ _))
    have h1 := (hq.hasSum hbq).mapL χ
    have h2 := (hp.hasSum hvp).mul_right (χ 1)
    rw [zero_add] at h1 h2
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    have hprod : ∀ l : List κ, χ ((l.map b).prod) = (l.map fun k ↦ ℓ k v).prod * χ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih => simp [hχ, ih, mul_assoc]
    have h3 : p n (fun _ ↦ v) = ∑ j : Fin n → κ, (∏ i, ℓ (j i) v) * p n (fun i ↦ e (j i)) := by
      conv_lhs => rw [← hℓ v]
      rw [ContinuousMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rw [h3, Finset.sum_mul]
    simp only [q, substSeries, word, sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h4 := hprod (List.ofFn j)
    rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn (f := (fun k ↦ ℓ k v) ∘ j)] at h4
    simp only [Function.comp_def] at h4
    rw [h4]; ring

end Substitution

section Shift

/-- The sequence space `ℓ¹`. -/
abbrev Seq : Type := lp (fun _ : ℕ ↦ ℝ) 1

lemma Seq.summable (x : Seq) : Summable fun n ↦ |x n| := by
  simpa using (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp x)

lemma Seq.norm_eq (x : Seq) : ‖x‖ = ∑' n, |x n| := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

lemma Seq.memℓp {f : ℕ → ℝ} (h : Summable fun n ↦ |f n|) : Memℓp f 1 :=
  (memℓp_gen_iff (p := 1) (by simp)).2 (by simpa using h)

/-- The sequence `0, x 0, x 1, …`. -/
def shiftFun (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

lemma summable_shiftFun (x : Seq) : Summable fun n ↦ |shiftFun x n| :=
  (summable_nat_add_iff 1).1 (by simpa [shiftFun] using x.summable)

/-- The right shift on `ℓ¹`. -/
noncomputable def shift : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftFun x, Seq.memℓp (summable_shiftFun x)⟩
      map_add' := fun x y ↦ by
        ext n; cases n; exacts [(add_zero (0 : ℝ)).symm, rfl]
      map_smul' := fun c x ↦ by
        ext n; cases n <;> simp [shiftFun] } 1 (fun x ↦ by
      rw [Seq.norm_eq, Seq.norm_eq, one_mul]
      refine le_of_eq ?_
      change ∑' n, |shiftFun x n| = _
      rw [(summable_shiftFun x).tsum_eq_zero_add]
      simp [shiftFun])

/-- The left shift on `ℓ¹`. -/
noncomputable def unshift : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), Seq.memℓp ((summable_nat_add_iff 1).2 x.summable)⟩
      map_add' := fun x y ↦ by ext n; rfl
      map_smul' := fun c x ↦ by ext n; simp } 1 (fun x ↦ by
      rw [Seq.norm_eq, Seq.norm_eq, one_mul, x.summable.tsum_eq_zero_add]
      change ∑' n, |x (n + 1)| ≤ _
      linarith [abs_nonneg (x 0)])

lemma norm_shift_le : ‖shift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] lemma shift_zero (x : Seq) : shift x 0 = 0 := rfl
@[simp] lemma shift_succ (x : Seq) (n : ℕ) : shift x (n + 1) = x n := rfl
@[simp] lemma unshift_apply (x : Seq) (n : ℕ) : unshift x n = x (n + 1) := rfl

lemma unshift_pow_apply (x : Seq) (m n : ℕ) : (unshift ^ m) x n = x (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, unshift_apply, ih,
    show n + 1 + m = n + (m + 1) by ring]

/-- A coordinate as a continuous functional. -/
noncomputable def coord (n : ℕ) : Seq →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp } 1 (fun x ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero x n)

@[simp] lemma coord_apply (n : ℕ) (x : Seq) : coord n x = x n := rfl

/-- The power series of `t ↦ (x ↦ ∑ t ^ n * x n)`. -/
noncomputable def evalSeries : FormalMultilinearSeries ℝ ℝ (Seq →L[ℝ] ℝ) :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (coord n)

lemma one_le_radius_evalSeries : 1 ≤ evalSeries.radius := by
  refine evalSeries.le_radius_of_bound (r := 1) 1 fun n ↦ ?_
  simp only [evalSeries, ContinuousMultilinearMap.norm_mkPiRing]
  rw [NNReal.coe_one, one_pow, mul_one]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation of the power series with the coefficients `x` at the point `t`. -/
noncomputable def evalAt (t : ℝ) : Seq →L[ℝ] ℝ := evalSeries.sum t

lemma hasFPowerSeries_evalAt :
    HasFPowerSeriesOnBall evalAt evalSeries 0 evalSeries.radius :=
  evalSeries.hasFPowerSeriesOnBall (zero_lt_one.trans_le one_le_radius_evalSeries)

lemma analyticAt_evalAt : AnalyticAt ℝ evalAt 0 := hasFPowerSeries_evalAt.analyticAt

lemma hasSum_evalAt {t : ℝ} (ht : |t| < 1) (x : Seq) :
    HasSum (fun n ↦ t ^ n * x n) (evalAt t x) := by
  have h : t ∈ Metric.eball (0 : ℝ) evalSeries.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    refine lt_of_lt_of_le ?_ one_le_radius_evalSeries
    simpa using ht
  have h1 := (hasFPowerSeries_evalAt.hasSum h).mapL (ContinuousLinearMap.apply ℝ ℝ x)
  simpa [evalSeries] using h1

lemma evalAt_shift {t : ℝ} (ht : |t| < 1) (x : Seq) : evalAt t (shift x) = t * evalAt t x := by
  have h1 := hasSum_evalAt ht (shift x)
  have h2 := (hasSum_evalAt ht x).mul_left t
  rw [← hasSum_nat_add_iff' 1] at h1
  simp only [Finset.range_one, Finset.sum_singleton, shift_zero, mul_zero, sub_zero,
    shift_succ] at h1
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  ring

lemma evalAt_shift_pow {t : ℝ} (ht : |t| < 1) (m : ℕ) (x : Seq) :
    evalAt t ((shift ^ m) x) = t ^ m * evalAt t x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, evalAt_shift ht, ih]; ring

lemma evalAt_split {t : ℝ} (ht : |t| < 1) (m : ℕ) (x : Seq) :
    evalAt t x = evalAt t ((shift ^ m) ((unshift ^ m) x)) + ∑ i ∈ Finset.range m, x i * t ^ i := by
  rw [evalAt_shift_pow ht]
  have h1 := (hasSum_nat_add_iff' m).2 (hasSum_evalAt ht x)
  have h2 := (hasSum_evalAt ht ((unshift ^ m) x)).mul_left (t ^ m)
  have h3 := h1.unique (h2.congr_fun fun n ↦ by rw [unshift_pow_apply]; ring)
  rw [← h3, Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (t ^ i)]
  ring

lemma evalAt_inj {x y : Seq} (h : ∀ᶠ t in 𝓝 0, evalAt t x = evalAt t y) : x = y := by
  have h1 : HasFPowerSeriesAt (fun t ↦ evalAt t (x - y))
      ((ContinuousLinearMap.apply ℝ ℝ (x - y)).compFormalMultilinearSeries evalSeries) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (x - y)).comp_hasFPowerSeriesOnBall
      hasFPowerSeries_evalAt).hasFPowerSeriesAt
  have h2 : (fun t ↦ evalAt t (x - y)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [h] with t ht
    simp [map_sub, ht]
  have h3 := (h1.congr h2).eq_zero
  ext n
  have h4 := congrArg (fun q ↦ q n fun _ ↦ 1) h3
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply, evalSeries] at h4
  have h5 : x n - y n = 0 := by simpa using h4
  linarith

/-- The first unit vector. -/
noncomputable def e₀ : Seq := lp.single 1 0 1

lemma evalAt_e₀ {t : ℝ} (ht : |t| < 1) : evalAt t e₀ = 1 := by
  refine (hasSum_evalAt ht e₀).unique ?_
  convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 2 with n
  by_cases hn : n = 0
  · subst hn; simp [e₀]
  · simp [e₀, hn]

instance : Nontrivial Seq := ⟨e₀, 0, fun h ↦ by
  have h1 := evalAt_e₀ (t := 0) (by simp)
  rw [h, map_zero] at h1
  exact zero_ne_one h1⟩

end Shift

section Division

lemma analyticAt_clm_apply {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y →L[ℝ] Z} {g : X → Y} {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y ↦ f y (g y)) x :=
  ((ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).analyticAt_bilinear (f x, g x)).comp₂ hf hg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Substitution of a small multiple of the shift for the first variable. -/
lemma exists_operator {f : ℝ × F → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ H : F → Seq →L[ℝ] Seq, AnalyticAt ℝ H 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ t, |t| < 1 → ∀ x, evalAt t (H y x) = f (ρ * t, y) * evalAt t x := by
  let b := Module.finBasis ℝ F
  let e : Option (Fin (Module.finrank ℝ F)) → ℝ × F := fun k ↦ k.elim (1, 0) fun i ↦ (0, b i)
  let ℓ : Option (Fin (Module.finrank ℝ F)) → ℝ × F → ℝ :=
    fun k v ↦ k.elim v.1 fun i ↦ b.equivFunL v.2 i
  have hℓ : ∀ v, ∑ k, ℓ k v • e k = v := by
    intro v
    rw [Fintype.sum_option]
    ext
    · simp [e, ℓ, Prod.fst_sum]
    · simp [e, ℓ, Prod.snd_sum]
  obtain ⟨ρ₀, hρ₀, Φ, hΦ, hev⟩ := exists_subst (A := Seq →L[ℝ] Seq) hf e ℓ hℓ
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ1 ↦ ?_⟩
  let c : F → Option (Fin (Module.finrank ℝ F)) → Seq →L[ℝ] Seq :=
    fun y k ↦ k.elim (ρ • shift) fun i ↦ b.equivFunL y i • 1
  have hc : AnalyticAt ℝ c 0 := by
    refine AnalyticAt.pi fun k ↦ ?_
    cases k with
    | none => exact analyticAt_const
    | some i =>
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
        b.equivFunL.toContinuousLinearMap).analyticAt 0).smul analyticAt_const
  have hc0 : ‖c 0‖ < ρ₀ := by
    refine (pi_norm_lt_iff hρ₀).2 fun k ↦ ?_
    cases k with
    | none =>
      change ‖ρ • shift‖ < ρ₀
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith [norm_shift_le, norm_nonneg shift]
    | some i => simpa [c] using hρ₀
  refine ⟨Φ ∘ c, (hΦ _ hc0).comp hc, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (0 : F), ‖c y‖ < ρ₀ :=
    hc.continuousAt.norm.eventually_lt continuousAt_const hc0
  have h2 : ∀ᶠ y in 𝓝 (0 : F), ‖y‖ < ρ₀ :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simpa using hρ₀)
  filter_upwards [h1, h2] with y hy1 hy2 t ht x
  have h3 : ‖((ρ * t, y) : ℝ × F)‖ < ρ₀ := by
    rw [Prod.norm_mk]
    refine max_lt ?_ hy2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    nlinarith [abs_nonneg t]
  refine (hev (c y) hy1 (ρ * t, y) h3
    ((evalAt t).comp (ContinuousLinearMap.apply ℝ Seq x)) ?_).trans (by simp)
  intro k a
  cases k with
  | none =>
    change evalAt t (ρ • shift (a x)) = ρ * t * evalAt t (a x)
    rw [map_smul, evalAt_shift ht, smul_eq_mul, mul_assoc]
  | some i =>
    change evalAt t (b.equivFunL y i • a x) = b.equivFunL y i * evalAt t (a x)
    rw [map_smul, smul_eq_mul]

/-- **Weierstrass division** for real analytic functions of a real variable `z` and a parameter in a
finite dimensional space. -/
theorem weierstrass_division {g : ℝ × F → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg0 : ¬ ∀ᶠ z in 𝓝 (0 : ℝ), g (z, 0) = 0) :
    ∃ m : ℕ, ∀ f : ℝ × F → ℝ, AnalyticAt ℝ f 0 →
      ∃ (q : ℝ × F → ℝ) (r : ℕ → F → ℝ), AnalyticAt ℝ q 0 ∧ (∀ i, AnalyticAt ℝ (r i) 0) ∧
        ∀ᶠ p in 𝓝 (0 : ℝ × F), f p = g p * q p + ∑ i ∈ Finset.range m, r i p.2 * p.1 ^ i := by
  have hg1 : AnalyticAt ℝ (fun z : ℝ ↦ g (z, 0)) 0 := by
    have h : AnalyticAt ℝ (fun z : ℝ ↦ ((z, 0) : ℝ × F)) 0 := analyticAt_id.prod analyticAt_const
    exact AnalyticAt.fun_comp (g := g) (f := fun z : ℝ ↦ ((z, 0) : ℝ × F)) hg h
  obtain ⟨m, u, hu, hu0, hgu⟩ := hg1.exists_eventuallyEq_pow_smul_nonzero_iff.2 hg0
  refine ⟨m, fun f hf ↦ ?_⟩
  have hu1 : AnalyticAt ℝ (fun p : ℝ × F ↦ u p.1) 0 :=
    AnalyticAt.fun_comp (g := u) (f := fun p : ℝ × F ↦ p.1) hu analyticAt_fst
  have hu2 : AnalyticAt ℝ (fun p : ℝ × F ↦ (u p.1)⁻¹) 0 := hu1.inv hu0
  obtain ⟨ρ₁, h₁, H₁⟩ := exists_operator hg
  obtain ⟨ρ₂, h₂, H₂⟩ := exists_operator hu1
  obtain ⟨ρ₃, h₃, H₃⟩ := exists_operator hu2
  obtain ⟨ρ₄, h₄, H₄⟩ := exists_operator hf
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄))
  simp only [lt_min_iff] at hρ'
  obtain ⟨G, hG, hGe⟩ := H₁ ρ hρ hρ'.1.1
  obtain ⟨U, -, hUe⟩ := H₂ ρ hρ hρ'.1.2
  obtain ⟨V, -, hVe⟩ := H₃ ρ hρ hρ'.2.1
  obtain ⟨H, hH, hHe⟩ := H₄ ρ hρ hρ'.2.2
  replace hUe := hUe.self_of_nhds
  replace hVe := hVe.self_of_nhds
  have hball : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    continuousAt_id.abs.eventually_lt continuousAt_const (by simp)
  have hmul : Tendsto (fun t : ℝ ↦ ρ * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ρ).tendsto (0 : ℝ)
  have hUV : ∀ x, U 0 (V 0 x) = x := by
    intro x
    refine evalAt_inj ?_
    filter_upwards [hball, hmul.eventually (hu.continuousAt.eventually_ne hu0)] with t ht hut
    rw [hUe t ht, hVe t ht]
    field_simp
  have hG0 : ∀ x, G 0 x = ρ ^ m • (shift ^ m) (U 0 x) := by
    intro x
    refine evalAt_inj ?_
    filter_upwards [hball, hmul.eventually hgu] with t ht hgt
    rw [hGe.self_of_nhds t ht, hgt, map_smul, evalAt_shift_pow ht, hUe t ht]
    simp only [sub_zero, smul_eq_mul]
    ring
  let W : Seq →L[ℝ] Seq := (ρ ^ m)⁻¹ • (V 0 * unshift ^ m)
  let P : Seq →L[ℝ] Seq := 1 - shift ^ m * unshift ^ m
  let A : F → Seq →L[ℝ] Seq := fun y ↦ G y * W + P
  have hA : AnalyticAt ℝ A 0 := (hG.mul analyticAt_const).add analyticAt_const
  have hA0 : A 0 = 1 := by
    ext1 x
    have : A 0 x = G 0 ((ρ ^ m)⁻¹ • V 0 ((unshift ^ m) x)) +
      (x - (shift ^ m) ((unshift ^ m) x)) := rfl
    rw [this, map_smul, hG0, hUV, smul_smul, inv_mul_cancel₀ (pow_pos hρ m).ne', one_smul]
    simp
  have hAu : ∀ᶠ y in 𝓝 0, IsUnit (A y) :=
    hA.continuousAt.eventually (Units.isOpen.mem_nhds (by rw [hA0]; exact isUnit_one))
  have hAi : AnalyticAt ℝ (fun y ↦ Ring.inverse (A y)) 0 := by
    have h : AnalyticAt ℝ Ring.inverse (A 0) := by
      rw [hA0]; exact analyticAt_inverse (1 : (Seq →L[ℝ] Seq)ˣ)
    exact AnalyticAt.fun_comp (g := Ring.inverse) (f := A) h hA
  let w : F → Seq := fun y ↦ Ring.inverse (A y) (H y e₀)
  have hw : AnalyticAt ℝ w 0 := analyticAt_clm_apply hAi (analyticAt_clm_apply hH analyticAt_const)
  refine ⟨fun p ↦ evalAt (p.1 / ρ) (W (w p.2)), fun i y ↦ w y i * (ρ ^ i)⁻¹, ?_, fun i ↦ ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun p : ℝ × F ↦ p.1 / ρ) 0 := analyticAt_fst.div_const
    have h2 : AnalyticAt ℝ (fun p : ℝ × F ↦ evalAt (p.1 / ρ)) 0 :=
      AnalyticAt.fun_comp (g := evalAt) (f := fun p : ℝ × F ↦ p.1 / ρ)
        (by simpa using analyticAt_evalAt) h1
    have h3 : AnalyticAt ℝ (fun p : ℝ × F ↦ w p.2) 0 :=
      AnalyticAt.fun_comp (g := w) (f := fun p : ℝ × F ↦ p.2) hw analyticAt_snd
    exact analyticAt_clm_apply h2 (analyticAt_clm_apply analyticAt_const h3)
  · exact (AnalyticAt.fun_comp (g := coord i) (f := w) ((coord i).analyticAt _) hw).mul
      analyticAt_const
  · have hs : Tendsto (Prod.snd : ℝ × F → F) (𝓝 0) (𝓝 0) := continuous_snd.tendsto (0 : ℝ × F)
    have hd : Tendsto (fun p : ℝ × F ↦ p.1 / ρ) (𝓝 0) (𝓝 0) := by
      have : Continuous fun p : ℝ × F ↦ p.1 / ρ := by fun_prop
      simpa using this.tendsto (0 : ℝ × F)
    filter_upwards [hd.eventually hball, hs.eventually hAu, hs.eventually hGe, hs.eventually hHe]
      with p ht hu hG' hH'
    obtain ⟨z, y⟩ := p
    simp only at ht hu hG' hH' ⊢
    have hz : ρ * (z / ρ) = z := by field_simp
    have h1 : A y (w y) = H y e₀ := by
      have := congrArg (fun T : Seq →L[ℝ] Seq ↦ T (H y e₀)) (Ring.mul_inverse_cancel _ hu)
      simpa using this
    have h2 : A y (w y) = G y (W (w y)) + (w y - (shift ^ m) ((unshift ^ m) (w y))) := rfl
    have h3 := hH' _ ht e₀
    have h4 := hG' _ ht (W (w y))
    have h5 := evalAt_split ht m (w y)
    rw [hz] at h3 h4
    rw [evalAt_e₀ ht, mul_one, ← h1, h2, map_add, map_sub, h4] at h3
    have h6 : ∑ i ∈ Finset.range m, w y i * (ρ ^ i)⁻¹ * z ^ i =
        ∑ i ∈ Finset.range m, w y i * (z / ρ) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]; ring
    rw [← h3, h6, h5]
    ring

end Division

end RubelLightOpenCriterion
