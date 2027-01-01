import Conjectures.PythagoreanAverages.Concentration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pythagorean averages: atoms of the prime counts in the independent model

The sums of the exponents of two ratios over finitely many classes of primes.  In the independent
model the largest joint atom is bounded by the inverse of the product of the reciprocal sums of
the classes, by Fourier inversion and a Gaussian bound for the characteristic function.
-/

noncomputable section

namespace PythagoreanAverages

open Finset MeasureTheory
open scoped Real

theorem normSq_sum_exp {ι : Type*} (T : Finset ι) (f θ : ι → ℝ) :
    ‖∑ j ∈ T, (f j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 =
      ∑ j ∈ T, ∑ k ∈ T, f j * f k * Real.cos (θ j - θ k) := by
  have h1 : ∑ j ∈ T, (f j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) =
      ((∑ j ∈ T, f j * Real.cos (θ j) : ℝ) : ℂ) +
        ((∑ j ∈ T, f j * Real.sin (θ j) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.exp_mul_I]; ring
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq, sum_mul_sum, sum_mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [Real.cos_sub]; ring

/-- The characteristic function of the exponents at one prime. -/
theorem norm_char_le {q : Fin 3 → Quad} (hq : Function.Injective q) (h0 : q 0 ≠ .add)
    (h1 : q 1 ≠ .add) {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) {s t : ℝ} (hs : |s| ≤ π)
    (ht : |t| ≤ π) : ‖∑ j, (freq q p j : ℂ) *
      Complex.exp (((s * aexp j + t * bexp j : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (-(s ^ 2 + t ^ 2) / (2 * π ^ 2 * p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpi := Real.pi_pos
  have hf := sum_freq q hp.pos
  have f0 : 1 / 2 ≤ freq q p 0 := by have := nz_le_half hq hp hp29; unfold nz at this; linarith
  have f1 : 1 / (2 * p) ≤ freq q p 1 := le_freq hq hp (by omega) 0 h0
  have f2 : 1 / (2 * p) ≤ freq q p 2 := le_freq hq hp (by omega) 1 h1
  have f3 : 0 ≤ freq q p 3 := freq_nonneg q p 3
  have g : (0 : ℝ) < 1 / (2 * p) := by positivity
  rw [Fin.sum_univ_four] at hf
  have hsq : ‖∑ j, (freq q p j : ℂ) *
      Complex.exp (((s * aexp j + t * bexp j : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        1 - (s ^ 2 + t ^ 2) / (π ^ 2 * p) := by
    rw [normSq_sum_exp]
    have a0 : aexp 0 = 0 := rfl
    have a1 : aexp 1 = 1 := rfl
    have a2 : aexp 2 = 0 := rfl
    have a3 : aexp 3 = -1 := rfl
    have b0 : bexp 0 = 0 := rfl
    have b1 : bexp 1 = 0 := rfl
    have b2 : bexp 2 = 1 := rfl
    have b3 : bexp 3 = -1 := rfl
    simp only [Fin.sum_univ_four, a0, a1, a2, a3, b0, b1, b2, b3, sub_self, Real.cos_zero]
    push_cast
    simp only [mul_zero, mul_one, add_zero, zero_add, zero_sub, sub_zero, Real.cos_neg]
    set w0 := freq q p 0
    set w1 := freq q p 1
    set w2 := freq q p 2
    set w3 := freq q p 3
    have c1 := Real.cos_le_one_sub_mul_cos_sq hs
    have c2 := Real.cos_le_one_sub_mul_cos_sq ht
    have hk : ∀ (a b x : ℝ), 0 ≤ a → 0 ≤ b → a * b * Real.cos x ≤ a * b := fun a b x ha hb =>
      mul_le_of_le_one_right (mul_nonneg ha hb) (Real.cos_le_one x)
    have hg : ∀ w x : ℝ, 1 / (2 * p) ≤ w → Real.cos x ≤ 1 - 2 / π ^ 2 * x ^ 2 →
        2 * (w0 * w * Real.cos x) ≤ 2 * (w0 * w) - x ^ 2 / (π ^ 2 * p) := by
      intro w x hw hx
      have e1 : 1 / 2 * (1 / (2 * p)) ≤ w0 * w :=
        mul_le_mul f0 hw g.le (by linarith)
      have e2 : w0 * w * Real.cos x ≤ w0 * w * (1 - 2 / π ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hx ((show (0 : ℝ) ≤ 1 / 2 * (1 / (2 * p)) by
          positivity).trans e1)
      have e3 : 1 / 2 * (1 / (2 * p)) * (2 / π ^ 2 * x ^ 2) ≤ w0 * w * (2 / π ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_right e1 (by positivity)
      have e4 : x ^ 2 / (π ^ 2 * p) = 2 * (1 / 2 * (1 / (2 * p)) * (2 / π ^ 2 * x ^ 2)) := by
        field_simp
      linarith
    have k1 := hg w1 s f1 c1
    have k2 := hg w2 t f2 c2
    have f0' : 0 ≤ w0 := by linarith
    have f1' : 0 ≤ w1 := by linarith
    have f2' : 0 ≤ w2 := by linarith
    have e : (w0 + w1 + w2 + w3) ^ 2 = 1 := by rw [hf, one_pow]
    have m1 := hk w0 w3 (s * -1 + t * -1) f0' f3
    have m2 := hk w3 w0 (s * -1 + t * -1) f3 f0'
    have m3 := hk w1 w2 (s - t) f1' f2'
    have m4 := hk w2 w1 (t - s) f2' f1'
    have m5 := hk w1 w3 (s - (s * -1 + t * -1)) f1' f3
    have m6 := hk w3 w1 (s * -1 + t * -1 - s) f3 f1'
    have m7 := hk w2 w3 (t - (s * -1 + t * -1)) f2' f3
    have m8 := hk w3 w2 (s * -1 + t * -1 - t) f3 f2'
    rw [add_div]
    linarith
  refine le_of_sq_le_sq (hsq.trans ?_) (Real.exp_nonneg _)
  have h5 := Real.add_one_le_exp (-((s ^ 2 + t ^ 2) / (π ^ 2 * p)))
  refine le_trans (by linarith) (h5.trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

theorem integral_exp_int (n : ℤ) : ∫ s in Set.Ioc (-π) π, Complex.exp (((s * n : ℝ) : ℂ) * Complex.I)
    = if n = 0 then (2 * π : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp; ring
  · have hn : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ s : ℝ, (((s * n : ℝ) : ℂ) * Complex.I) = (n : ℂ) * Complex.I * s := fun s => by
      push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hn, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

theorem integral_gauss_le {b : ℝ} (hb : 0 < b) :
    ∫ s in Set.Ioc (-π) π, Real.exp (-b * s ^ 2) ≤ Real.sqrt (π / b) := by
  rw [← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (.of_forall fun _ => Real.exp_nonneg _)

variable {κ : Type*} [DecidableEq κ]

/-- The sum of the exponents over the primes of a class, for a label pattern. -/
def labelSum (cls : ℕ → κ) (S : Finset ℕ) (e : Fin 4 → ℤ) (i : κ) (z : S → Fin 4) : ℤ :=
  ∑ p : S, if cls p = i then e (z p) else 0

/-- The reciprocal sum of a class in a set of primes. -/
def mass (cls : ℕ → κ) (S : Finset ℕ) (i : κ) : ℝ := ∑ p ∈ S, if cls p = i then 1 / (p : ℝ) else 0

/-- The joint atoms of the two sums in the model. -/
theorem atom_le {q : Fin 3 → Quad} (hq : Function.Injective q) (h0 : q 0 ≠ .add)
    (h1 : q 1 ≠ .add) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 29 ≤ p) (cls : ℕ → κ)
    {ι : Type*} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hm : ∀ i, 0 < mass cls S (f i)) (u v : ι → ℤ) :
    modelE q S (fun z => if (∀ i, labelSum cls S aexp (f i) z = u i) ∧
      (∀ i, labelSum cls S bexp (f i) z = v i) then 1 else 0) ≤
        ∏ i, (π / (2 * mass cls S (f i))) := by
  classical
  have hpi := Real.pi_pos
  let n : (S → Fin 4) → ι ⊕ ι → ℤ := fun z => Sum.elim
    (fun i => labelSum cls S aexp (f i) z - u i) (fun i => labelSum cls S bexp (f i) z - v i)
  let ρ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc (-π) π)
  let m : ι ⊕ ι → ℝ := Sum.elim (fun i => mass cls S (f i)) fun i => mass cls S (f i)
  have hm' : ∀ b, 0 < m b := by rintro (i | i) <;> exact hm i
  let w : ι ⊕ ι → ℤ := Sum.elim u v
  let θ : (ι ⊕ ι → ℝ) → ℕ → Fin 4 → ℝ := fun ω p j =>
    ∑ i, if cls p = f i then ω (.inl i) * aexp j + ω (.inr i) * bexp j else 0
  -- Fourier inversion for the indicator
  have e1 : ∀ z, ((2 * π : ℂ) ^ Fintype.card (ι ⊕ ι)) * (((if (∀ i, labelSum cls S aexp (f i) z = u i) ∧
      (∀ i, labelSum cls S bexp (f i) z = v i) then 1 else 0 : ℝ)) : ℂ) =
      ∫ ω, ∏ b, Complex.exp (((ω b * n z b : ℝ) : ℂ) * Complex.I) ∂ρ := by
    intro z
    rw [integral_fintype_prod_eq_prod (fun (b : ι ⊕ ι) (s : ℝ) =>
      Complex.exp (((s * n z b : ℝ) : ℂ) * Complex.I))]
    simp only [integral_exp_int]
    by_cases h : (∀ i, labelSum cls S aexp (f i) z = u i) ∧
      (∀ i, labelSum cls S bexp (f i) z = v i)
    · rw [ite_eq_left h, prod_congr rfl fun b _ => ite_eq_left (show n z b = 0 by
        rcases b with i | i
        · exact sub_eq_zero.mpr (h.1 i)
        · exact sub_eq_zero.mpr (h.2 i))]
      simp
    · rw [ite_eq_right h]
      have : ∃ b, n z b ≠ 0 := by
        by_contra! hc
        exact h ⟨fun i => sub_eq_zero.mp (hc (.inl i)), fun i => sub_eq_zero.mp (hc (.inr i))⟩
      obtain ⟨b, hb⟩ := this
      rw [prod_eq_zero (mem_univ b) (ite_eq_right hb)]; simp
  -- the integrand as a product over primes
  have e2 : ∀ z ω, ∏ b, Complex.exp (((ω b * n z b : ℝ) : ℂ) * Complex.I) =
      (∏ b, Complex.exp (((-(ω b * w b) : ℝ) : ℂ) * Complex.I)) *
        ∏ p : S, Complex.exp (((θ ω p (z p) : ℝ) : ℂ) * Complex.I) := by
    intro z ω
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add,
      ← sum_mul, ← sum_mul, ← sum_mul, ← add_mul]
    congr 2
    have e3 : ∑ b, ω b * n z b = ∑ b, -(ω b * w b) + ∑ p : S, θ ω p (z p) := by
      simp only [θ, Fintype.sum_sum_type, n, w, Sum.elim_inl, Sum.elim_inr, labelSum]
      rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have e4 : ∑ p : S, (if cls p = f i then ω (.inl i) * aexp (z p) + ω (.inr i) * bexp (z p)
          else 0) = ω (.inl i) * (∑ p : S, if cls p = f i then (aexp (z p) : ℝ) else 0) +
            ω (.inr i) * ∑ p : S, if cls p = f i then (bexp (z p) : ℝ) else 0 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [e4]; push_cast; ring
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) e3
  have hint : ∀ z, Integrable (fun ω => ∏ b, Complex.exp (((ω b * n z b : ℝ) : ℂ) * Complex.I))
      ρ := fun z => by
    refine Integrable.of_bound (C := 1) ?_ (.of_forall fun ω => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · rw [norm_prod]
      exact (prod_congr rfl fun b _ => Complex.norm_exp_ofReal_mul_I _).trans prod_const_one |>.le
  have e5 : ((2 * π : ℂ) ^ Fintype.card (ι ⊕ ι)) * ((modelE q S fun z =>
      if (∀ i, labelSum cls S aexp (f i) z = u i) ∧
        (∀ i, labelSum cls S bexp (f i) z = v i) then 1 else 0 : ℝ) : ℂ) =
      ∫ ω, (∏ b, Complex.exp (((-(ω b * w b) : ℝ) : ℂ) * Complex.I)) *
        ∏ p : S, ∑ j, (freq q p j : ℂ) * Complex.exp (((θ ω p j : ℝ) : ℂ) * Complex.I) ∂ρ := by
    rw [modelE, Complex.ofReal_sum, mul_sum]
    have e6 : ∀ z : S → Fin 4, ((2 * π : ℂ) ^ Fintype.card (ι ⊕ ι)) *
        (((∏ p : S, freq q p (z p)) * (if (∀ i, labelSum cls S aexp (f i) z = u i) ∧
          (∀ i, labelSum cls S bexp (f i) z = v i) then 1 else 0) : ℝ) : ℂ) =
        ∫ ω, ((∏ p : S, freq q p (z p) : ℝ) : ℂ) *
          ∏ b, Complex.exp (((ω b * n z b : ℝ) : ℂ) * Complex.I) ∂ρ := fun z => by
      rw [integral_const_mul, ← e1 z, Complex.ofReal_mul]; ring
    rw [sum_congr rfl fun z _ => e6 z, ← integral_finsetSum _ fun z _ => (hint z).const_mul _]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [e2, prod_mul_distrib]; push_cast; ring
  -- the Gaussian bound
  have hbound : ∀ᵐ ω ∂ρ, ‖(∏ b, Complex.exp (((-(ω b * w b) : ℝ) : ℂ) * Complex.I)) *
        ∏ p : S, ∑ j, (freq q p j : ℂ) * Complex.exp (((θ ω p j : ℝ) : ℂ) * Complex.I)‖ ≤
      ∏ b, Real.exp (-(m b / (2 * π ^ 2)) * ω b ^ 2) := by
    have hρ : ρ = (Measure.pi fun _ : ι ⊕ ι => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc (-π) π) := (Measure.restrict_pi_pi _ _).symm
    rw [hρ]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with ω hω
    have hω' : ∀ b, |ω b| ≤ π := fun b => by
      have := hω b (Set.mem_univ b)
      exact abs_le.mpr ⟨this.1.le, this.2⟩
    rw [norm_mul, norm_prod, prod_congr rfl fun b _ => Complex.norm_exp_ofReal_mul_I _,
      prod_const_one, one_mul, norm_prod, ← Real.exp_sum]
    have hp : ∀ p : S, ‖∑ j, (freq q p j : ℂ) * Complex.exp (((θ ω p j : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (∑ i, if cls p = f i then
          -(ω (.inl i) ^ 2 + ω (.inr i) ^ 2) / (2 * π ^ 2 * p) else 0) := by
      intro p
      by_cases h : ∃ i, cls p = f i
      · obtain ⟨i, hi⟩ := h
        have e7 : ∀ g : ι → ℝ, ∑ i', (if cls p = f i' then g i' else 0) = g i := fun g => by
          rw [sum_eq_single i (fun i' _ hne => ite_eq_right fun h => hne (hf (h.symm.trans hi)))
            (fun h => absurd (mem_univ i) h), ite_eq_left hi]
        simp only [θ, e7]
        exact norm_char_le hq h0 h1 (hS p p.2).1 (hS p p.2).2 (hω' _) (hω' _)
      · push Not at h
        simp only [θ, h, ite_false, sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          mul_one, Real.exp_zero]
        rw [← Complex.ofReal_sum, sum_freq q (hS p p.2).1.pos]; simp
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hp p).trans (le_of_eq ?_)
    rw [← Real.exp_sum]
    congr 1
    rw [sum_comm, Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [m, Sum.elim_inl, Sum.elim_inr, mass]
    rw [← sum_coe_sort S fun p => if cls p = f i then 1 / (p : ℝ) else 0]
    rw [neg_mul, neg_mul, ← neg_add, ← mul_add, sum_div, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · have : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (hS p p.2).1.pos
      field_simp
    · simp
  have h6 : (2 * π) ^ Fintype.card (ι ⊕ ι) * modelE q S (fun z =>
      if (∀ i, labelSum cls S aexp (f i) z = u i) ∧
        (∀ i, labelSum cls S bexp (f i) z = v i) then 1 else 0) ≤
      ∏ b, Real.sqrt (π / (m b / (2 * π ^ 2))) := by
    have h7 := norm_integral_le_of_norm_le (μ := ρ) (by
      refine Integrable.fintype_prod (f := fun (b : ι ⊕ ι) (s : ℝ) =>
        Real.exp (-(m b / (2 * π ^ 2)) * s ^ 2)) fun b => ?_
      exact (integrable_exp_neg_mul_sq (by have := hm' b; positivity)).restrict) hbound
    rw [← e5, integral_fintype_prod_eq_prod (fun (b : ι ⊕ ι) (s : ℝ) =>
        Real.exp (-(m b / (2 * π ^ 2)) * s ^ 2)), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (modelE_nonneg fun z => by split_ifs <;> norm_num)] at h7
    have h8 : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h8] at h7
    exact h7.trans (prod_le_prod₀ (fun b _ => integral_nonneg fun _ => Real.exp_nonneg _)
      fun b _ => integral_gauss_le (by have := hm' b; positivity))
  rw [Fintype.prod_sum_type, ← prod_mul_distrib, Fintype.card_sum, ← two_mul, pow_mul] at h6
  have h9 : ∏ i, (Real.sqrt (π / (m (.inl i) / (2 * π ^ 2))) *
      Real.sqrt (π / (m (.inr i) / (2 * π ^ 2)))) =
      ((2 * π) ^ 2) ^ Fintype.card ι * ∏ i, (π / (2 * mass cls S (f i))) := by
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h10 := hm i
    simp only [m, Sum.elim_inl, Sum.elim_inr]
    rw [Real.mul_self_sqrt (by positivity)]
    field_simp
  rw [h9] at h6
  exact le_of_mul_le_mul_left h6 (by positivity)

end PythagoreanAverages

end
