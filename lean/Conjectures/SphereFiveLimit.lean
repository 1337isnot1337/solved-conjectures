import Conjectures.SphereFiveCompact
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Limits of independent sets

When the forbidden distances converge, a weak limit of independent sets has almost no
forbidden pairs in its support.
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion Real symmDiff

namespace SphereFive

/-- The indicator function. -/
noncomputable def ind (S : Set ℍ[ℝ]) : ℍ[ℝ] → ℝ := S.indicator fun _ => 1

theorem ind_nonneg (S : Set ℍ[ℝ]) (x : ℍ[ℝ]) : 0 ≤ ind S x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem ind_le (S : Set ℍ[ℝ]) (x : ℍ[ℝ]) : ind S x ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) x

theorem ind_abs (S : Set ℍ[ℝ]) (x : ℍ[ℝ]) : |ind S x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ind_nonneg S x], ind_le S x⟩

theorem ind_meas {S : Set ℍ[ℝ]} (hS : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hS

theorem ind_inv {S : Set ℍ[ℝ]} (hS : Inv S) : InvF (ind S) := by
  intro g z hz
  unfold ind
  by_cases h : g ∈ S
  · rw [indicator_of_mem h, indicator_of_mem ((hS.mul_iff hz).mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h2 => h ((hS.mul_iff hz).mp h2)]

theorem ind_diff (S U : Set ℍ[ℝ]) (x y : ℍ[ℝ]) :
    |ind S x-ind U y| = {p : ℍ[ℝ] × ℍ[ℝ] | ¬(p.1 ∈ S ↔ p.2 ∈ U)}.indicator (fun _ => 1) (x, y) := by
  unfold ind
  by_cases h : x ∈ S <;> by_cases h2 : y ∈ U <;> simp [h, h2]

variable {ν : Measure ℍ[ℝ]}

theorem norm_step (m θ : ℝ) : ‖(R θ : ℍ[ℝ])*un m‖ = 1 := by rw [norm_mul, norm_R, norm_un, one_mul]

theorem step_change (hν : Good ν) {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (m₀ θ : ℝ) :
    Tendsto (fun m => ∫ g, |ind S (g*(R θ*un m))-ind S (g*(R θ*un m₀))| ∂ν) (𝓝 m₀) (𝓝 0) := by
  have := hν.fin
  let F : C(ℝ × ℍ[ℝ], ℍ[ℝ]) := ⟨fun x => x.2*(R θ*un x.1),
    continuous_snd.mul (continuous_const.mul (continuous_un.comp continuous_fst))⟩
  have h1 := tendsto_measure_symmDiff_preimage_nhds_zero (μ := ν) (ν := ν) (l := 𝓝 m₀)
    (f := F.curry) (g := F.curry m₀) (s := S) (F.curry.continuous.tendsto m₀)
    (Eventually.of_forall fun m => hν.rot _ (norm_step m θ)) (hν.rot _ (norm_step m₀ θ))
    hS.nullMeasurableSet (measure_ne_top _ _)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine h2.congr fun m => ?_
  have hms : MeasurableSet ((F.curry m ⁻¹' S) ∆ (F.curry m₀ ⁻¹' S)) :=
    ((F.curry m).continuous.measurable hS).symmDiff ((F.curry m₀).continuous.measurable hS)
  change ν.real _ = _
  rw [← integral_indicator_one hms]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  change _ = |ind S (F.curry m g)-ind S (F.curry m₀ g)|
  unfold ind
  by_cases h : F.curry m g ∈ S <;> by_cases h2 : F.curry m₀ g ∈ S <;>
    simp [h, h2, mem_symmDiff, -ContinuousMap.curry_apply]

theorem T_change (hν : Good ν) {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (m₀ : ℝ) :
    Tendsto (fun m => ∫ g, |T m (ind S) g-T m₀ (ind S) g| ∂ν) (𝓝 m₀) (𝓝 0) := by
  have := hν.fin
  have cm (m : ℝ) : Measurable fun x : ℍ[ℝ] × ℝ => ind S (x.1*(R x.2*un m)) :=
    (ind_meas hS).comp (T_cont m).measurable
  have dm (m : ℝ) : Measurable fun x : ℍ[ℝ] × ℝ =>
      |ind S (x.1*(R x.2*un m))-ind S (x.1*(R x.2*un m₀))| :=
    continuous_abs.measurable.comp ((cm m).sub (cm m₀))
  have db (m : ℝ) (x : ℍ[ℝ] × ℝ) :
      |ind S (x.1*(R x.2*un m))-ind S (x.1*(R x.2*un m₀))| ≤ 1 := by
    have a := ind_nonneg S (x.1*(R x.2*un m))
    have b := ind_nonneg S (x.1*(R x.2*un m₀))
    have a' := ind_le S (x.1*(R x.2*un m))
    have b' := ind_le S (x.1*(R x.2*un m₀))
    rw [abs_le]; constructor <;> linarith
  have h1 : Tendsto (fun m => ∫ θ, ∫ g, |ind S (g*(R θ*un m))-ind S (g*(R θ*un m₀))| ∂ν ∂Q) (𝓝 m₀)
      (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := Q) (l := 𝓝 m₀)
      (F := fun m θ => ∫ g, |ind S (g*(R θ*un m))-ind S (g*(R θ*un m₀))| ∂ν) (f := fun _ => 0)
      (fun _ => 1*ν.real univ) (Eventually.of_forall fun m => ?_)
      (Eventually.of_forall fun m => Eventually.of_forall fun θ => ?_) (integrable_const _)
      (Eventually.of_forall fun θ => step_change hν hS m₀ θ)
    · simpa using h
    · have h2 : StronglyMeasurable (Function.uncurry fun (θ : ℝ) (g : ℍ[ℝ]) =>
          |ind S (g*(R θ*un m))-ind S (g*(R θ*un m₀))|) :=
        ((dm m).comp measurable_swap).stronglyMeasurable
      exact (h2.integral_prod_right (ν := ν)).aestronglyMeasurable
    · exact bint_le fun g => by rw [abs_abs]; exact db m (g, θ)
  refine squeeze_zero (fun m => integral_nonneg fun _ => abs_nonneg _) (fun m => ?_) h1
  have hi : Integrable (Function.uncurry fun (g : ℍ[ℝ]) (θ : ℝ) =>
      |ind S (g*(R θ*un m))-ind S (g*(R θ*un m₀))|) (ν.prod Q) :=
    bint (C := 1) (dm m) fun x => by
      simp only [Function.uncurry, abs_abs]; exact db m x
  rw [← integral_integral_swap hi]
  refine integral_mono_ae ?_ hi.integral_prod_left (Eventually.of_forall fun g => ?_)
  · exact ((bint (T_meas (ind_meas hS) m) (T_bound (ind_abs S) m)).sub
      (bint (T_meas (ind_meas hS) m₀) (T_bound (ind_abs S) m₀))).abs
  · have i (m : ℝ) : Integrable (fun θ => ind S (g*(R θ*un m))) Q :=
      bint (C := 1) ((cm m).comp (measurable_const.prodMk measurable_id)) fun _ => ind_abs _ _
    simp only [T]
    rw [← integral_sub (i m) (i m₀)]
    exact abs_integral_le_integral_abs

/-- Weak convergence survives a right translation. -/
theorem weak_shift (hν : Good ν) {φ : ℕ → ℍ[ℝ] → ℝ} (hφ : ∀ n, Measurable (φ n)) {f F : ℍ[ℝ] → ℝ}
    (fm : Measurable f) (Fm : Measurable F) (Fb : ∀ x, |F x| ≤ 1) (hw : Weak ν atTop φ f)
    {w : ℍ[ℝ]} (h1 : ‖w‖ = 1) :
    Tendsto (fun n => ∫ g, F g*φ n (g*w) ∂ν) atTop (𝓝 (∫ g, F g*f (g*w) ∂ν)) := by
  have := hν.fin
  have w0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have mG : Measurable fun x : ℍ[ℝ] => F (x*w⁻¹) := Fm.comp (continuous_mul_const _).measurable
  have h2 := hw (fun x => F (x*w⁻¹)) (bint (C := 1) mG fun _ => Fb _)
  have e {p : ℍ[ℝ] → ℝ} (hp : Measurable p) :
      ∫ x, p x*F (x*w⁻¹) ∂ν = ∫ g, F g*p (g*w) ∂ν := by
    have h3 := integral_map (μ := ν) (φ := fun x => x*w) (hν.rot w h1).measurable.aemeasurable
      (f := fun x => p x*F (x*w⁻¹)) (hp.mul mG).aestronglyMeasurable
    rw [(hν.rot w h1).map_eq] at h3
    rw [h3]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [mul_inv_cancel_right₀ w0, mul_comm]
  simpa only [e (hφ _), e fm] using h2

theorem mean_le (hν : Good ν) {t : ℍ[ℝ] → ℝ} (ht : Measurable t) {C : ℝ} (hb : ∀ x, |t x| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) : ∫ g, |t g| ∂ν ≤ δ*ν.real univ+(∫ g, t g^2 ∂ν)/δ := by
  have := hν.fin
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have i2 : Integrable (fun g => t g^2) ν := bint (C := C^2) (ht.pow_const 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h1 : ∫ g, |t g| ∂ν ≤ ∫ g, (δ+t g^2/δ) ∂ν := by
    refine integral_mono (bint ht hb).abs ((integrable_const δ).add (i2.div_const δ)) fun g => ?_
    simp only
    rcases le_total |t g| δ with h | h
    · have : 0 ≤ t g^2/δ := by positivity
      linarith
    · have : |t g| ≤ t g^2/δ := by
        rw [le_div_iff₀ hδ, ← sq_abs, sq]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      linarith
  refine h1.trans_eq ?_
  rw [integral_add (integrable_const δ) (i2.div_const δ), integral_div, integral_const, smul_eq_mul]
  ring

/-- A weak limit of independent sets has almost no forbidden pairs in its support. -/
theorem limit_zero {A : ℕ → Set ℍ[ℝ]} (hA : ∀ n, MeasurableSet (A n)) (hi : ∀ n, Inv (A n))
    {m : ℕ → ℝ} {m₀ : ℝ} (h0 : 0 < m₀) (hml : Tendsto m atTop (𝓝 m₀))
    (hind : ∀ n, ∀ g ∈ A n, ∀ h ∈ A n, ¬ Forb (m n) g h) {f : ℍ[ℝ] → ℝ} (fm : Measurable f)
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hw : Weak volume atTop (fun n => ind (A n)) f) :
    ∀ᵐ θ ∂Q, ∀ᵐ g, f g*f (g*(R θ*un m₀)) = 0 := by
  obtain ⟨ν, hν⟩ := exists_good
  have := hν.fin
  have hwν := hw.ac hν.ac
  have fb (x : ℍ[ℝ]) : |f x| ≤ 1 := abs_le.mpr ⟨by linarith [f0 x], f1 x⟩
  have im (n : ℕ) := ind_meas (hA n)
  have ib (n : ℕ) := ind_abs (A n)
  have Tm (a : ℝ) (k : ℕ) := T_meas (im k) a
  have Tb (a : ℝ) (k : ℕ) := T_bound (ib k) a
  let E : ℕ → ℕ → ℝ := fun n k => ∫ g, ind (A n) g*T (m n) (ind (A k)) g ∂ν
  have prodint {a b : ℍ[ℝ] → ℝ} (am : Measurable a) (bm : Measurable b) (ab : ∀ x, |a x| ≤ 1)
      {C : ℝ} (bb : ∀ x, |b x| ≤ C) : Integrable (fun g => a g*b g) ν :=
    bint (C := 1*C) (am.mul bm) fun x => by
      rw [abs_mul]; exact mul_le_mul (ab x) (bb x) (abs_nonneg _) zero_le_one
  have diag (n : ℕ) (g : ℍ[ℝ]) : ind (A n) g*T (m n) (ind (A n)) g = 0 := by
    by_cases hg : g ∈ A n
    · have : T (m n) (ind (A n)) g = 0 := by
        have h2 (θ : ℝ) : ind (A n) (g*(R θ*un (m n))) = 0 := by
          refine indicator_of_notMem (fun h3 => ?_) _
          have e : g*(R θ*un (m n)) = ‖B (m n)‖⁻¹ • (g*R θ*B (m n)) := by
            simp only [un, mul_smul_comm, mul_assoc]
          rw [e, (hi n).real_smul (inv_ne_zero (norm_ne_zero_iff.mpr (B_ne _)))] at h3
          exact hind n g hg _ h3 (forb_circle (R θ))
        simp [T, h2]
      rw [this, mul_zero]
    · rw [ind, indicator_of_notMem hg, zero_mul]
  -- the averages of the differences are small
  let c : ℕ × ℕ → ℍ[ℝ] → ℝ := fun p x => ind (A p.2) x-ind (A p.1) x
  have cm (p : ℕ × ℕ) : Measurable (c p) := (im p.2).sub (im p.1)
  have cb (p : ℕ × ℕ) (x : ℍ[ℝ]) : |c p x| ≤ 1 := by
    have a := ind_nonneg (A p.1) x
    have b := ind_nonneg (A p.2) x
    have a' := ind_le (A p.1) x
    have b' := ind_le (A p.2) x
    simp only [c]
    rw [abs_le]; constructor <;> linarith
  have cw : Weak volume (atTop ×ˢ atTop) c fun _ => 0 := by
    intro η hη
    have h1 := ((hw η hη).comp tendsto_snd).sub
      ((hw η hη).comp (tendsto_fst (f := atTop) (g := atTop)))
    simp only [zero_mul, integral_zero]
    rw [sub_self] at h1
    refine h1.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← integral_sub (bdd_mul_int (im _) (ib _) hη) (bdd_mul_int (im _) (ib _) hη)]
    congr 1; ext x; simp only [c]; ring
  have csq := square_tendsto (fun p g z hz => by
    simp only [c, ind_inv (hi _) g z hz]) cm cb cw hν h0 (hml.comp tendsto_fst)
  have small (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ k ≥ N, |E n k| ≤ ε := by
    have v0 : 0 ≤ ν.real univ := measureReal_nonneg
    let δ := ε/(2*(ν.real univ+1))
    have hδ : 0 < δ := by positivity
    have h1 := csq.eventually (gt_mem_nhds (show 0 < δ*(ε/2) by positivity))
    rw [prod_atTop_atTop_eq, eventually_atTop] at h1
    obtain ⟨⟨a, b⟩, h2⟩ := h1
    refine ⟨max a b, fun n hn k hk => ?_⟩
    have h3 := h2 (n, k) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hk⟩
    simp only [Function.comp_apply] at h3
    have e : E n k = ∫ g, ind (A n) g*T (m n) (c (n, k)) g ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have i (k : ℕ) : Integrable (fun θ => ind (A k) (g*(R θ*un (m n)))) Q :=
        bint (C := 1) ((im k).comp ((T_cont (m n)).comp
          (continuous_const.prodMk continuous_id)).measurable) fun _ => ib _ _
      have h4 : T (m n) (c (n, k)) g = T (m n) (ind (A k)) g-T (m n) (ind (A n)) g :=
        integral_sub (i k) (i n)
      simp only
      rw [h4, mul_sub, diag, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (bint (T_meas (cm (n, k)) (m n))
      (T_bound (cb (n, k)) (m n))).abs (Eventually.of_forall fun g => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ib n g)
    · refine (mean_le hν (T_meas (cm (n, k)) (m n)) (T_bound (cb (n, k)) (m n)) hδ).trans ?_
      have h5 : (∫ g, T (m n) (c (n, k)) g^2 ∂ν)/δ ≤ ε/2 := by
        rw [div_le_iff₀ hδ]; linarith
      have h6 : δ*ν.real univ ≤ ε/2 := by
        simp only [δ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith
  -- the limit in the first index
  let L : ℕ → ℝ := fun k => ∫ g, f g*T m₀ (ind (A k)) g ∂ν
  have hL (k : ℕ) : Tendsto (fun n => E n k) atTop (𝓝 (L k)) := by
    have h1 := hwν (T m₀ (ind (A k))) (bint (Tm m₀ k) (Tb m₀ k))
    have h2 := (T_change hν (hA k) m₀).comp hml
    have h3 : Tendsto (fun n => E n k-∫ g, ind (A n) g*T m₀ (ind (A k)) g ∂ν) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) h2
      simp only [E, Function.comp_apply]
      rw [← integral_sub (prodint (im n) (Tm _ k) (ib n) (Tb _ k))
        (prodint (im n) (Tm _ k) (ib n) (Tb _ k))]
      refine norm_integral_le_of_norm_le ((bint (Tm (m n) k) (Tb (m n) k)).sub
        (bint (Tm m₀ k) (Tb m₀ k))).abs (Eventually.of_forall fun g => ?_)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ib n g)
    have h4 := h3.add h1
    rw [zero_add] at h4
    refine h4.congr fun n => ?_
    ring
  -- the limit in the second index
  let I : ℝ → ℝ := fun θ => ∫ g, f g*f (g*(R θ*un m₀)) ∂ν
  have fpm {p : ℍ[ℝ] → ℝ} (hp : Measurable p) :
      Measurable fun x : ℍ[ℝ] × ℝ => f x.1*p (x.1*(R x.2*un m₀)) :=
    (fm.comp measurable_fst).mul (hp.comp (T_cont m₀).measurable)
  have fpb {p : ℍ[ℝ] → ℝ} (hp : ∀ x, |p x| ≤ 1) (x : ℍ[ℝ] × ℝ) :
      |f x.1*p (x.1*(R x.2*un m₀))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (fb _) (hp _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have inner {p : ℍ[ℝ] → ℝ} (hp : Measurable p) :
      Measurable fun θ => ∫ g, f g*p (g*(R θ*un m₀)) ∂ν := by
    have h2 : StronglyMeasurable (Function.uncurry fun (θ : ℝ) (g : ℍ[ℝ]) =>
        f g*p (g*(R θ*un m₀))) := ((fpm hp).comp measurable_swap).stronglyMeasurable
    exact (h2.integral_prod_right (ν := ν)).measurable
  have innerb {p : ℍ[ℝ] → ℝ} (hp : ∀ x, |p x| ≤ 1) (θ : ℝ) :
      |∫ g, f g*p (g*(R θ*un m₀)) ∂ν| ≤ 1*ν.real univ := bint_le fun g => fpb hp (g, θ)
  have hL2 : Tendsto L atTop (𝓝 (∫ θ, I θ ∂Q)) := by
    have e (k : ℕ) : L k = ∫ θ, ∫ g, f g*ind (A k) (g*(R θ*un m₀)) ∂ν ∂Q := by
      have h1 : L k = ∫ g, ∫ θ, f g*ind (A k) (g*(R θ*un m₀)) ∂Q ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp only [T, integral_const_mul]
      rw [h1]
      exact integral_integral_swap (bint (C := 1) (fpm (im k)) fun x => fpb (ib k) x)
    rw [funext e]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1*ν.real univ)
      (Eventually.of_forall fun k => (inner (im k)).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall fun θ => innerb (ib k) θ)
      (integrable_const _) (Eventually.of_forall fun θ => ?_)
    exact weak_shift hν im fm fm fb hwν (norm_step m₀ θ)
  have hI : ∫ θ, I θ ∂Q = 0 := by
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨N, hN⟩ := small ε hε
    rw [zero_add]
    refine le_of_tendsto hL2.abs ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    refine le_of_tendsto (hL k).abs ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn k hk
  have I0 (θ : ℝ) : 0 ≤ I θ := integral_nonneg fun g => mul_nonneg (f0 _) (f0 _)
  have h1 := (integral_eq_zero_iff_of_nonneg I0 (bint (inner fm) (innerb fb))).mp hI
  filter_upwards [h1] with θ hθ
  have h2 := (integral_eq_zero_iff_of_nonneg (fun g => mul_nonneg (f0 g) (f0 _))
    (bint (C := 1) ((fpm fm).comp (measurable_id.prodMk measurable_const))
      fun g => fpb fb (g, θ))).mp hθ
  exact hν.ca.ae_le h2

end SphereFive
