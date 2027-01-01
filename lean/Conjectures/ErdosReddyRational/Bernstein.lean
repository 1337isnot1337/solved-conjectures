import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# The interior `L¹` polynomial derivative estimate (18)

`interior_bernstein` bounds `∫_{1/2}^2 |Q'|` by a constant times `(m+1) ∫_{1/4}^3 |Q|` for real
polynomials `Q` of degree at most `m`. It uses the de la Vallée Poussin kernel `2F_{2l} - F_l`.
-/

open Complex Set MeasureTheory Finset Polynomial Submodule
open scoped Real ComplexConjugate Pointwise

namespace ErdosReddyRational

/-- The character `θ ↦ e^{ijθ}`. -/
noncomputable def ch (j : ℤ) (θ : ℝ) : ℂ := Complex.exp ((j : ℂ) * θ * I)

lemma continuous_ch (j : ℤ) : Continuous (ch j) := by unfold ch; fun_prop

lemma ch_add (i j : ℤ) (θ : ℝ) : ch (i + j) θ = ch i θ * ch j θ := by
  unfold ch
  rw [← Complex.exp_add]
  push_cast; ring_nf

lemma ch_sub_arg (j : ℤ) (θ φ : ℝ) : ch j (θ - φ) = ch j θ * ch (-j) φ := by
  unfold ch
  rw [← Complex.exp_add]
  push_cast; ring_nf

lemma conj_ch (j : ℤ) (θ : ℝ) : conj (ch j θ) = ch (-j) θ := by
  unfold ch
  rw [← Complex.exp_conj]
  simp

lemma integral_ch (j : ℤ) : ∫ θ in (0 : ℝ)..(2 * π), ch j θ = if j = 0 then 2 * π else 0 := by
  split_ifs with h
  · simp [ch, h]
  · have hj : (j : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) I_ne_zero
    have e : ∀ θ : ℝ, ch j θ = Complex.exp ((j : ℂ) * I * θ) := fun θ => by
      unfold ch; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hj]
    have : Complex.exp ((j : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      have : (j : ℂ) * I * ((2 * π : ℝ) : ℂ) = j * (2 * π * I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [this]
    simp

/-- Trigonometric polynomials of degree at most `n`. -/
noncomputable def trig (n : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (ch '' Set.Icc (-(n : ℤ)) n)

lemma ch_mem_trig {j : ℤ} {n : ℕ} (h1 : -(n : ℤ) ≤ j) (h2 : j ≤ n) : ch j ∈ trig n :=
  subset_span ⟨j, ⟨h1, h2⟩, rfl⟩

lemma trig_mono {n m : ℕ} (h : n ≤ m) : trig n ≤ trig m :=
  span_mono (Set.image_mono (Set.Icc_subset_Icc (by omega) (by omega)))

lemma trig_mul {n m : ℕ} {f g : ℝ → ℂ} (hf : f ∈ trig n) (hg : g ∈ trig m) :
    f * g ∈ trig (n + m) := by
  have h : trig n * trig m ≤ trig (n + m) := by
    rw [trig, trig, span_mul_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have : ch i * ch j = ch (i + j) := by
      funext θ; rw [Pi.mul_apply, ch_add]
    show ch i * ch j ∈ trig (n + m)
    rw [this]
    obtain ⟨a, b⟩ := hi
    obtain ⟨c, d⟩ := hj
    exact ch_mem_trig (by push_cast; omega) (by push_cast; omega)
  exact h (mul_mem_mul hf hg)

lemma const_mem_trig (c : ℂ) : (fun _ => c) ∈ trig 0 := by
  have : (fun _ : ℝ => c) = c • ch 0 := by funext θ; simp [ch]
  rw [this]
  exact smul_mem _ _ (ch_mem_trig (by simp) (by simp))

lemma cos_mem_trig : (fun θ : ℝ => (Real.cos θ : ℂ)) ∈ trig 1 := by
  have : (fun θ : ℝ => (Real.cos θ : ℂ)) = (2⁻¹ : ℂ) • (ch 1 + ch (-1)) := by
    funext θ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ofReal_cos, Complex.cos, ch]
    push_cast
    ring_nf
  rw [this]
  exact smul_mem _ _ (add_mem (ch_mem_trig (by simp) (by simp)) (ch_mem_trig (by simp) (by simp)))

lemma sin_mem_trig : (fun θ : ℝ => (Real.sin θ : ℂ)) ∈ trig 1 := by
  have : (fun θ : ℝ => (Real.sin θ : ℂ)) = (I / 2) • (ch (-1) - ch 1) := by
    funext θ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ofReal_sin, Complex.sin, ch]
    push_cast
    ring_nf
  rw [this]
  exact smul_mem _ _ (sub_mem (ch_mem_trig (by simp) (by simp)) (ch_mem_trig (by simp) (by simp)))

lemma poly_cos_mem_trig (Q : ℝ[X]) (a b : ℝ) :
    (fun θ : ℝ => ((Q.eval (a + b * Real.cos θ) : ℝ) : ℂ)) ∈ trig Q.natDegree := by
  have h1 : (fun θ : ℝ => ((a + b * Real.cos θ : ℝ) : ℂ)) ∈ trig 1 := by
    have : (fun θ : ℝ => ((a + b * Real.cos θ : ℝ) : ℂ))
        = (fun _ => (a : ℂ)) + (b : ℂ) • fun θ : ℝ => (Real.cos θ : ℂ) := by
      funext θ
      simp
    rw [this]
    exact add_mem (trig_mono zero_le_one (const_mem_trig _)) (smul_mem _ _ cos_mem_trig)
  have hpow : ∀ i : ℕ, (fun θ : ℝ => ((a + b * Real.cos θ : ℝ) : ℂ) ^ i) ∈ trig i := by
    intro i
    induction i with
    | zero => simpa using const_mem_trig 1
    | succ i ih =>
      simp only [pow_succ]
      exact trig_mul ih h1
  have : (fun θ : ℝ => ((Q.eval (a + b * Real.cos θ) : ℝ) : ℂ))
      = ∑ i ∈ range (Q.natDegree + 1),
        (Q.coeff i : ℂ) • fun θ : ℝ => ((a + b * Real.cos θ : ℝ) : ℂ) ^ i := by
    funext θ
    rw [Q.eval_eq_sum_range, Finset.sum_apply]
    push_cast
    rfl
  rw [this]
  exact sum_mem fun i hi => smul_mem _ _ (trig_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      (hpow i))

/-- A finite exponential sum `∑ w_x e^{i n_x θ}`. -/
noncomputable def expSum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (n : ι → ℤ) (θ : ℝ) : ℂ :=
  ∑ x ∈ s, w x * ch (n x) θ

lemma continuous_expSum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (n : ι → ℤ) :
    Continuous (expSum s w n) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_ch _)

lemma periodic_expSum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (n : ι → ℤ) :
    Function.Periodic (expSum s w n) (2 * π) := by
  intro θ
  unfold expSum ch
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ((n x : ℂ)) * ((θ + 2 * π : ℝ) : ℂ) * I = (n x : ℂ) * θ * I + (n x) * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma conv_ch {ι : Type*} (s : Finset ι) (w : ι → ℂ) (n : ι → ℤ) (j : ℤ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), ch j φ * expSum s w n (θ - φ)
      = 2 * π * (∑ x ∈ s with n x = j, w x) * ch j θ := by
  have e : ∀ φ : ℝ, ch j φ * expSum s w n (θ - φ)
      = ∑ x ∈ s, w x * ch (n x) θ * ch (j + -n x) φ := by
    intro φ
    rw [expSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ch_sub_arg, ch_add]
    ring
  simp_rw [e]
  have hi : ∀ x ∈ s, IntervalIntegrable (fun φ => w x * ch (n x) θ * ch (j + -n x) φ)
      volume 0 (2 * π) := fun x _ =>
    (continuous_const.mul (continuous_ch _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul, integral_ch]
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : n x = j
  · rw [ite_eq_left h, ite_eq_left (by omega), h]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    simp

/-- The exponential sum of `F_l`, over pairs `(p, q)` with `p, q < l`. -/
noncomputable def fejer (l : ℕ) : ℝ → ℂ :=
  expSum (range l ×ˢ range l) (fun _ => (l : ℂ)⁻¹) (fun x => (x.1 : ℤ) - x.2)

noncomputable def fejer' (l : ℕ) : ℝ → ℂ :=
  expSum (range l ×ˢ range l) (fun x => (l : ℂ)⁻¹ * ((((x.1 : ℤ) - x.2 : ℤ) : ℂ) * I))
    (fun x => (x.1 : ℤ) - x.2)

lemma card_pairs (l : ℕ) (j : ℤ) (hj : j.natAbs ≤ l) :
    ((range l ×ˢ range l).filter fun x => (x.1 : ℤ) - x.2 = j).card = l - j.natAbs := by
  have key : ((range l ×ˢ range l).filter fun x => (x.1 : ℤ) - x.2 = j)
      = (range (l - j.natAbs)).image fun t => (t + j.toNat, t + (-j).toNat) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, hq⟩, h⟩
      exact ⟨min p q, by omega, by omega, by omega⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      omega
  rw [key, Finset.card_image_of_injective _ fun a b h => by
    simpa using (Prod.mk.inj h).1, Finset.card_range]

lemma conv_fejer {l : ℕ} {j : ℤ} (hj : j.natAbs ≤ l) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), ch j φ * fejer l (θ - φ)
        = 2 * π * ((l - j.natAbs : ℕ) * (l : ℂ)⁻¹) * ch j θ ∧
      ∫ φ in (0 : ℝ)..(2 * π), ch j φ * fejer' l (θ - φ)
        = 2 * π * ((l - j.natAbs : ℕ) * (l : ℂ)⁻¹ * (j * I)) * ch j θ := by
  constructor
  · rw [fejer, conv_ch, Finset.sum_const, card_pairs l j hj, nsmul_eq_mul]
  · rw [fejer', conv_ch]
    have : ∀ x ∈ (range l ×ˢ range l).filter (fun x => (x.1 : ℤ) - x.2 = j),
        (l : ℂ)⁻¹ * ((((x.1 : ℤ) - x.2 : ℤ) : ℂ) * I) = (l : ℂ)⁻¹ * ((j : ℂ) * I) := by
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_pairs l j hj, nsmul_eq_mul]
    ring

/-- The derivative `V'` of the de la Vallée Poussin kernel. -/
noncomputable def vp' (l : ℕ) (θ : ℝ) : ℂ := 2 * fejer' (2 * l) θ - fejer' l θ

lemma continuous_vp' (l : ℕ) : Continuous (vp' l) :=
  ((continuous_expSum _ _ _).const_mul 2).sub (continuous_expSum _ _ _)

/-- `V_l'` reproduces derivatives of trigonometric polynomials of degree at most `l`. -/
lemma conv_vp' {l : ℕ} (hl : l ≠ 0) {D : ℝ → ℂ} (hD : D ∈ trig l) :
    ∃ D' : ℝ → ℂ, (∀ θ, HasDerivAt D (D' θ) θ) ∧ Continuous D' ∧ Continuous D ∧
      ∀ θ, ∫ φ in (0 : ℝ)..(2 * π), D φ * vp' l (θ - φ) = 2 * π * D' θ := by
  induction hD using span_induction with
  | mem f hf =>
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hf
    have hd : ∀ θ : ℝ, HasDerivAt (ch j) ((j : ℂ) * I * ch j θ) θ := by
      intro θ
      have h : HasDerivAt (fun z : ℂ => Complex.exp ((j : ℂ) * z * I))
          (Complex.exp ((j : ℂ) * θ * I) * ((j : ℂ) * 1 * I)) (θ : ℂ) :=
        (((hasDerivAt_id (θ : ℂ)).const_mul (j : ℂ)).mul_const I).cexp
      refine h.comp_ofReal.congr_deriv ?_
      unfold ch; ring
    refine ⟨fun θ => (j : ℂ) * I * ch j θ, hd, (continuous_ch j).const_mul _, continuous_ch j,
      fun θ => ?_⟩
    have hj : j.natAbs ≤ l := by omega
    have hj2 : j.natAbs ≤ 2 * l := by omega
    have e : ∀ φ : ℝ, ch j φ * vp' l (θ - φ)
        = 2 * (ch j φ * fejer' (2 * l) (θ - φ)) - ch j φ * fejer' l (θ - φ) := fun φ => by
      unfold vp'; ring
    have hi : ∀ m : ℕ, IntervalIntegrable (fun φ => ch j φ * fejer' m (θ - φ)) volume 0 (2 * π) :=
      fun m => ((continuous_ch j).mul ((continuous_expSum _ _ _).comp
        (continuous_const.sub continuous_id))).intervalIntegrable _ _
    simp_rw [e]
    rw [intervalIntegral.integral_sub ((hi _).const_mul 2) (hi _),
      intervalIntegral.integral_const_mul, (conv_fejer hj2 θ).2, (conv_fejer hj θ).2,
      Nat.cast_sub hj2, Nat.cast_sub hj]
    have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
    push_cast
    field_simp
    ring
  | zero =>
    exact ⟨fun _ => 0, fun θ => hasDerivAt_const _ _, continuous_const, continuous_const,
      fun θ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', a1, a2, a3, a4⟩ := hf
    obtain ⟨g', b1, b2, b3, b4⟩ := hg
    refine ⟨fun θ => f' θ + g' θ, fun θ => (a1 θ).add (b1 θ), a2.add b2, a3.add b3, fun θ => ?_⟩
    have hv : Continuous fun φ => vp' l (θ - φ) :=
      (continuous_vp' l).comp (continuous_const.sub continuous_id)
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (f := fun φ => f φ * vp' l (θ - φ))
      (g := fun φ => g φ * vp' l (θ - φ)) ((a3.fun_mul hv).intervalIntegrable _ _)
      ((b3.fun_mul hv).intervalIntegrable _ _), a4, b4]
    ring
  | smul c f _ hf =>
    obtain ⟨f', a1, a2, a3, a4⟩ := hf
    refine ⟨fun θ => c * f' θ, fun θ => (a1 θ).const_mul c, a2.const_mul c, a3.const_smul c,
      fun θ => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, a4]
    ring

/-- `∫ |F_l'| ≤ 4 π l`. -/
lemma integral_norm_fejer' {l : ℕ} (hl : l ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), ‖fejer' l θ‖ ≤ 4 * π * l := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
  set S : ℝ → ℂ := expSum (range l) (fun _ => 1) (fun p => (p : ℤ)) with hS
  set T : ℝ → ℂ := expSum (range l) (fun p => (p : ℂ)) (fun p => (p : ℤ)) with hT
  have hcS : Continuous S := continuous_expSum _ _ _
  have hcT : Continuous T := continuous_expSum _ _ _
  have hparseval : ∀ (w : ℕ → ℝ), ∫ θ in (0 : ℝ)..(2 * π),
      ‖expSum (range l) (fun p => (w p : ℂ)) (fun p => (p : ℤ)) θ‖ ^ 2
        = 2 * π * ∑ p ∈ range l, w p ^ 2 := by
    intro w
    set U := expSum (range l) (fun p => (w p : ℂ)) (fun p => (p : ℤ)) with hU
    have e : ∀ θ : ℝ, ((‖U θ‖ ^ 2 : ℝ) : ℂ)
        = ∑ p ∈ range l, ∑ q ∈ range l, (w p * w q : ℂ) * ch ((p : ℤ) - q) θ := by
      intro θ
      rw [ofReal_pow, ← Complex.mul_conj', hU, expSum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, conj_ofReal, conj_ch, sub_eq_add_neg, ch_add]
      ring
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [e]
    have hi : ∀ p q : ℕ, IntervalIntegrable (fun θ => (w p * w q : ℂ) * ch ((p : ℤ) - q) θ)
        volume 0 (2 * π) := fun p q =>
      (continuous_const.mul (continuous_ch _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum fun p _ => by
      exact (continuous_finsetSum _ fun q _ =>
        continuous_const.mul (continuous_ch _)).intervalIntegrable _ _]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [intervalIntegral.integral_finsetSum fun q _ => hi p q, Finset.sum_eq_single p]
    · rw [intervalIntegral.integral_const_mul, integral_ch, ite_eq_left (sub_self _)]
      push_cast; ring
    · intro q _ hq
      rw [intervalIntegral.integral_const_mul, integral_ch, ite_eq_right (by omega),
          ofReal_zero, mul_zero]
    · exact fun h => absurd hp h
  have hfe : ∀ θ : ℝ, fejer' l θ = (l : ℂ)⁻¹ * I * (T θ * conj (S θ) - S θ * conj (T θ)) := by
    intro θ
    have e1 : T θ * conj (S θ)
        = ∑ p ∈ range l, ∑ q ∈ range l, (p : ℂ) * ch ((p : ℤ) - q) θ := by
      rw [hT, hS, expSum, expSum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, map_one, conj_ch, sub_eq_add_neg, ch_add]
      ring
    have e2 : S θ * conj (T θ)
        = ∑ p ∈ range l, ∑ q ∈ range l, (q : ℂ) * ch ((p : ℤ) - q) θ := by
      rw [hT, hS, expSum, expSum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, map_natCast, conj_ch, sub_eq_add_neg, ch_add]
      ring
    rw [e1, e2, fejer', expSum, Finset.sum_product, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  have hbound : ∀ θ : ℝ, ‖fejer' l θ‖ ≤ (l : ℝ)⁻¹ * (‖T θ‖ ^ 2 / l + l * ‖S θ‖ ^ 2) := by
    intro θ
    rw [hfe, norm_mul, norm_mul, norm_I, mul_one, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_comm ‖S θ‖]
    have h := two_mul_le_add_sq (‖T θ‖ / √l) (√l * ‖S θ‖)
    have hs : √(l : ℝ) ≠ 0 := (Real.sqrt_pos.2 hl0).ne'
    rw [div_pow, mul_pow, Real.sq_sqrt hl0.le] at h
    have e : 2 * (‖T θ‖ / √l) * (√l * ‖S θ‖) = ‖T θ‖ * ‖S θ‖ + ‖T θ‖ * ‖S θ‖ := by
      field_simp
      ring
    rwa [e] at h
  have hci : Continuous fun θ => (l : ℝ)⁻¹ * (‖T θ‖ ^ 2 / l + l * ‖S θ‖ ^ 2) := by
    fun_prop
  refine (intervalIntegral.integral_mono_on (by positivity)
    ((continuous_expSum _ _ _).norm.intervalIntegrable _ _) (hci.intervalIntegrable _ _)
    fun θ _ => hbound θ).trans ?_
  have h1 := hparseval (fun p => (p : ℝ))
  have h2 := hparseval (fun _ => 1)
  simp only [ofReal_natCast, ofReal_one] at h1 h2
  rw [← hT] at h1
  rw [← hS] at h2
  have i1 : IntervalIntegrable (fun θ => ‖T θ‖ ^ 2 / l) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => ‖T θ‖ ^ 2 / l).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (l : ℝ) * ‖S θ‖ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => (l : ℝ) * ‖S θ‖ ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, h1, h2]
  have h3 : ∑ p ∈ range l, (p : ℝ) ^ 2 ≤ l ^ 3 := by
    refine (Finset.sum_le_card_nsmul _ _ ((l : ℝ) ^ 2) fun p hp => ?_).trans (le_of_eq ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_range.1 hp).le) 2
    · rw [Finset.card_range, nsmul_eq_mul]; ring
  have h4 : ∑ _p ∈ range l, (1 : ℝ) ^ 2 = l := by simp
  rw [h4, inv_mul_le_iff₀ hl0]
  have h5 : 2 * π * (∑ p ∈ range l, (p : ℝ) ^ 2) / l ≤ 2 * π * (l : ℝ) ^ 2 := by
    rw [div_le_iff₀ hl0]
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * π by positivity)
    nlinarith
  nlinarith [Real.pi_pos]

/-- The `L¹` Bernstein inequality for trigonometric polynomials. -/
lemma integral_norm_deriv_trig {l : ℕ} (hl : l ≠ 0) {D : ℝ → ℂ} (hD : D ∈ trig l) :
    ∃ D' : ℝ → ℂ, (∀ θ, HasDerivAt D (D' θ) θ) ∧ Continuous D' ∧ Continuous D ∧
      ∫ θ in (0 : ℝ)..(2 * π), ‖D' θ‖ ≤ 10 * l * ∫ θ in (0 : ℝ)..(2 * π), ‖D θ‖ := by
  obtain ⟨D', h1, h2, h3, h4⟩ := conv_vp' hl hD
  refine ⟨D', h1, h2, h3, ?_⟩
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hv := continuous_vp' l
  have hjoint : Continuous fun q : ℝ × ℝ => ‖D q.2‖ * ‖vp' l (q.1 - q.2)‖ :=
    ((h3.comp continuous_snd).norm).mul ((hv.comp (continuous_fst.sub continuous_snd)).norm)
  have hV : ∫ θ in (0 : ℝ)..(2 * π), ‖vp' l θ‖ ≤ 20 * π * l := by
    have a1 := integral_norm_fejer' (l := 2 * l) (by omega)
    have a2 := integral_norm_fejer' hl
    have i1 : IntervalIntegrable (fun θ => 2 * ‖fejer' (2 * l) θ‖) volume 0 (2 * π) :=
      ((continuous_expSum _ _ _).norm.const_mul 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => ‖fejer' l θ‖) volume 0 (2 * π) :=
      (continuous_expSum _ _ _).norm.intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on h2π (hv.norm.intervalIntegrable _ _) (i1.add i2)
      fun θ _ => ?_).trans ?_
    · refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_ofNat]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
    push_cast at a1
    linarith
  have hper : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * π), ‖vp' l (θ - φ)‖
      = ∫ θ in (0 : ℝ)..(2 * π), ‖vp' l θ‖ := by
    intro φ
    rw [intervalIntegral.integral_comp_sub_right (fun θ => ‖vp' l θ‖)]
    have hp : Function.Periodic (fun θ => ‖vp' l θ‖) (2 * π) := fun θ => by
      simp only [vp', fejer', periodic_expSum _ _ _ θ]
    have := hp.intervalIntegral_add_eq (0 - φ) 0
    rw [show 2 * π - φ = 0 - φ + 2 * π by ring, this, zero_add]
  have hstep : ∀ θ : ℝ, 2 * π * ‖D' θ‖
      ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖D φ‖ * ‖vp' l (θ - φ)‖ := by
    intro θ
    have e : (2 * π : ℝ) * ‖D' θ‖ = ‖(2 * π : ℂ) * D' θ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [e, ← h4]
    refine (intervalIntegral.norm_integral_le_integral_norm h2π).trans (le_of_eq ?_)
    simp only [norm_mul]
  have hF : Continuous fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖D φ‖ * ‖vp' l (θ - φ)‖ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => ‖D φ‖ * ‖vp' l (θ - φ)‖) hjoint 0 (2 * π)
  have hmain : 2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖D' θ‖
      ≤ (∫ φ in (0 : ℝ)..(2 * π), ‖D φ‖) * (20 * π * l) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on h2π ((h2.norm.const_mul _).intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) fun θ _ => hstep θ).trans ?_
    have hswap : (∫ θ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), ‖D φ‖ * ‖vp' l (θ - φ)‖)
        = ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), ‖D φ‖ * ‖vp' l (θ - φ)‖ := by
      refine intervalIntegral_intervalIntegral_swap ?_
      rw [uIoc_of_le h2π]
      exact (hjoint.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [hswap, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on h2π ?_ ((h3.norm.mul_const _).intervalIntegrable _ _)
      fun φ _ => ?_
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun φ θ => ‖D φ‖ * ‖vp' l (θ - φ)‖)
        (hjoint.comp continuous_swap) 0 (2 * π)).intervalIntegrable _ _
    · rw [intervalIntegral.integral_const_mul, hper]
      exact mul_le_mul_of_nonneg_left hV (norm_nonneg _)
  have hD0 : 0 ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖D φ‖ :=
    intervalIntegral.integral_nonneg h2π fun _ _ => norm_nonneg _
  refine le_of_mul_le_mul_left (hmain.trans (le_of_eq ?_)) (show (0 : ℝ) < 2 * π by positivity)
  ring

/-- The interior estimate (18). -/
theorem interior_bernstein (Q : ℝ[X]) (m : ℕ) (hQ : Q.natDegree ≤ m) :
    ∫ s in (1 / 2 : ℝ)..2, |Q.derivative.eval s|
      ≤ 60 * (m + 1) * ∫ s in (1 / 4 : ℝ)..3, |Q.eval s| := by
  set a : ℝ := 13 / 8 with ha
  set b : ℝ := 11 / 8 with hb
  set s : ℝ → ℝ := fun θ => a + b * Real.cos θ with hs
  have hsc : Continuous s := by rw [hs]; fun_prop
  have hsd : ∀ θ, HasDerivAt s (-(b * Real.sin θ)) θ := fun θ => by
    simpa [hs] using ((Real.hasDerivAt_cos θ).const_mul b).const_add a
  set D : ℝ → ℂ := fun θ => ((Real.sin θ * Q.eval (s θ) : ℝ) : ℂ) with hD
  have hDm : D ∈ trig (m + 1) := by
    have h1 := trig_mul sin_mem_trig (poly_cos_mem_trig Q a b)
    have e : D = (fun θ : ℝ => (Real.sin θ : ℂ)) * fun θ : ℝ =>
        ((Q.eval (a + b * Real.cos θ) : ℝ) : ℂ) := by
      funext θ
      simp [hD, hs]
    rw [e]
    exact trig_mono (by omega) h1
  obtain ⟨D', h1, h2, h3, h4⟩ := integral_norm_deriv_trig (Nat.succ_ne_zero m) hDm
  set E : ℝ → ℝ := fun θ => Real.cos θ * Q.eval (s θ)
    - b * Real.sin θ ^ 2 * Q.derivative.eval (s θ) with hE
  have hD' : ∀ θ, D' θ = (E θ : ℂ) := by
    intro θ
    have h5 : HasDerivAt (fun t => Real.sin t * Q.eval (s t)) (E θ) θ := by
      refine ((Real.hasDerivAt_sin θ).mul ((Q.hasDerivAt (s θ)).comp θ (hsd θ))).congr_deriv ?_
      simp only [hE, Function.comp]
      ring
    exact (h1 θ).unique h5.ofReal_comp
  -- change of variables
  have hcos1 : Real.cos (Real.arccos (3 / 11)) = 3 / 11 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hcos2 : Real.cos (Real.arccos (-9 / 11)) = -9 / 11 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  set θ1 := Real.arccos (3 / 11) with hθ1
  set θ2 := Real.arccos (-9 / 11) with hθ2
  have h12 : θ1 ≤ θ2 := Real.antitone_arccos (by norm_num)
  have hsub : ∀ (f : ℝ → ℝ), Continuous f → ∀ u v : ℝ,
      ∫ θ in u..v, f (s θ) * (b * Real.sin θ) = ∫ t in (s v)..(s u), f t := by
    intro f hf u v
    have h := intervalIntegral.integral_comp_mul_deriv (a := u) (b := v) (f := s)
      (f' := fun θ => -(b * Real.sin θ)) (g := f) (fun θ _ => hsd θ)
      (by fun_prop) hf
    simp only [Function.comp, mul_neg, intervalIntegral.integral_neg] at h
    rw [intervalIntegral.integral_symm (s u) (s v), ← h, neg_neg]
  have hs1 : s θ1 = 2 := by simp only [hs, hcos1, ha, hb]; norm_num
  have hs2 : s θ2 = 1 / 2 := by simp only [hs, hcos2, ha, hb]; norm_num
  have hsinpos : ∀ θ ∈ Icc θ1 θ2, 1 / 2 ≤ Real.sin θ := by
    intro θ hθ
    have m0 : 0 ≤ θ := (Real.arccos_nonneg _).trans hθ.1
    have mπ : θ ≤ π := hθ.2.trans (Real.arccos_le_pi _)
    have c1 : Real.cos θ ≤ 3 / 11 := by
      rw [← hcos1]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) mπ hθ.1
    have c2 : -9 / 11 ≤ Real.cos θ := by
      rw [← hcos2]
      exact Real.cos_le_cos_of_nonneg_of_le_pi m0 (Real.arccos_le_pi _) hθ.2
    have h0 := Real.sin_nonneg_of_nonneg_of_le_pi m0 mπ
    have h5 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hQc : Continuous fun t => |Q.derivative.eval t| := Q.derivative.continuous.abs
  have e1 : ∫ t in (1 / 2 : ℝ)..2, |Q.derivative.eval t|
      = ∫ θ in θ1..θ2, |Q.derivative.eval (s θ)| * (b * Real.sin θ) := by
    rw [hsub _ hQc, hs1, hs2]
  have i1 : Continuous fun θ => ‖D θ‖ := h3.norm
  have i2 : Continuous fun θ => ‖D' θ‖ := h2.norm
  have hpt : ∀ θ ∈ Icc θ1 θ2, |Q.derivative.eval (s θ)| * (b * Real.sin θ)
      ≤ 4 * ‖D θ‖ + 2 * ‖D' θ‖ := by
    intro θ hθ
    have h5 := hsinpos θ hθ
    have h0 : 0 < Real.sin θ := lt_of_lt_of_le (by norm_num) h5
    have hb0 : (0 : ℝ) < b := by rw [hb]; norm_num
    have e2 : ‖D θ‖ = Real.sin θ * |Q.eval (s θ)| := by
      simp only [hD]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    have e3 : ‖D' θ‖ = |E θ| := by rw [hD', Complex.norm_real, Real.norm_eq_abs]
    set y := |Q.derivative.eval (s θ)| with hy
    set z := |Q.eval (s θ)| with hz
    have hy0 : 0 ≤ y := abs_nonneg _
    have hz0 : 0 ≤ z := abs_nonneg _
    have h6 : b * Real.sin θ ^ 2 * y ≤ |E θ| + z := by
      have e4 : b * Real.sin θ ^ 2 * y = |b * Real.sin θ ^ 2 * Q.derivative.eval (s θ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b * Real.sin θ ^ 2)]
      have e5 : b * Real.sin θ ^ 2 * Q.derivative.eval (s θ)
          = Real.cos θ * Q.eval (s θ) - E θ := by simp only [hE]; ring
      rw [e4, e5]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, add_comm]
      exact add_le_add le_rfl (mul_le_of_le_one_left hz0 (Real.abs_cos_le_one θ))
    rw [e2, e3]
    have h7 : Real.sin θ * (y * (b * Real.sin θ)) ≤ Real.sin θ * (4 * (Real.sin θ * z)
        + 2 * |E θ|) := by
      have h8 : z ≤ 4 * Real.sin θ ^ 2 * z := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Real.sin θ ^ 2 by nlinarith) hz0]
      have h9 : |E θ| ≤ 2 * Real.sin θ * |E θ| := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * Real.sin θ by linarith)
          (abs_nonneg (E θ))]
      nlinarith
    exact le_of_mul_le_mul_left h7 h0
  have hθ10 : 0 ≤ θ1 := Real.arccos_nonneg _
  have hθ2π : θ2 ≤ 2 * π := (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])
  have hsum : Continuous fun θ => 4 * ‖D θ‖ + 2 * ‖D' θ‖ := (i1.const_mul 4).add (i2.const_mul 2)
  have h5 : ∫ t in (1 / 2 : ℝ)..2, |Q.derivative.eval t|
      ≤ ∫ θ in (0 : ℝ)..(2 * π), (4 * ‖D θ‖ + 2 * ‖D' θ‖) := by
    rw [e1]
    refine (intervalIntegral.integral_mono_on h12 ?_ (hsum.intervalIntegrable _ _) hpt).trans ?_
    · exact ((hQc.comp hsc).mul (by fun_prop)).intervalIntegrable _ _
    exact intervalIntegral.integral_mono_interval hθ10 h12 hθ2π
      (ae_of_all _ fun θ => by positivity) (hsum.intervalIntegrable _ _)
  -- the norm of `D`
  have h6 : ∫ θ in (0 : ℝ)..(2 * π), ‖D θ‖ = 2 / b * ∫ t in (1 / 4 : ℝ)..3, |Q.eval t| := by
    have hb0 : (0 : ℝ) < b := by rw [hb]; norm_num
    have half : ∫ θ in (0 : ℝ)..π, ‖D θ‖ = b⁻¹ * ∫ t in (1 / 4 : ℝ)..3, |Q.eval t| := by
      have h7 := hsub (fun t => |Q.eval t|) Q.continuous.abs 0 π
      have s0 : s 0 = 3 := by simp only [hs, Real.cos_zero, ha, hb]; norm_num
      have sπ : s π = 1 / 4 := by simp only [hs, Real.cos_pi, ha, hb]; norm_num
      rw [s0, sπ] at h7
      rw [← h7, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      simp only [hD]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      field_simp
    have other : ∫ θ in π..(2 * π), ‖D θ‖ = ∫ θ in (0 : ℝ)..π, ‖D θ‖ := by
      have h8 := intervalIntegral.integral_comp_sub_left (fun θ => ‖D θ‖) (a := 0) (b := π) (2 * π)
      rw [sub_zero, show 2 * π - π = π by ring] at h8
      rw [← h8]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hD, hs, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_mul, ofReal_neg, norm_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.intervalIntegrable 0 π)
      (i1.intervalIntegrable π _), other, half]
    ring
  have h9 : ∫ θ in (0 : ℝ)..(2 * π), (4 * ‖D θ‖ + 2 * ‖D' θ‖)
      ≤ 24 * (m + 1) * ∫ θ in (0 : ℝ)..(2 * π), ‖D θ‖ := by
    rw [intervalIntegral.integral_add (f := fun θ => 4 * ‖D θ‖) (g := fun θ => 2 * ‖D' θ‖)
      ((i1.const_mul 4).intervalIntegrable _ _) ((i2.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖D θ‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    push_cast at h4
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg hm h0]
  refine (h5.trans h9).trans ?_
  rw [h6]
  have h0 : 0 ≤ ∫ t in (1 / 4 : ℝ)..3, |Q.eval t| :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [show 24 * ((m : ℝ) + 1) * (2 / b * ∫ t in (1 / 4 : ℝ)..3, |Q.eval t|)
    = 384 / 11 * ((m + 1) * ∫ t in (1 / 4 : ℝ)..3, |Q.eval t|) by rw [hb]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) h0)

end ErdosReddyRational
