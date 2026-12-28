import Conjectures.HarmonicOvershoots.Wronskian
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Taylor coefficients of exponential polynomials, and Siegel's lemma

For an integer sequence `a` supported on `[0, N]` we consider `exp (-κ z) ∑ a ℓ z ^ ℓ / ℓ!`.
Its derivatives at `0` are integers of exponential size, and `N!` clears the denominators of its
twisted derivatives at `1`.
-/

namespace HarmonicOvershoots

open Polynomial

/-- The polynomial `∑_{ℓ ≤ N} a ℓ X ^ ℓ / ℓ!`. -/
noncomputable def epoly (N : ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  ∑ ℓ ∈ Finset.range (N + 1), monomial ℓ (a ℓ / ℓ.factorial)

lemma epoly_natDegree_le (N : ℕ) (a : ℕ → ℚ) : (epoly N a).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
  exact (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hℓ)

lemma epoly_coeff (N : ℕ) (a : ℕ → ℚ) (ℓ : ℕ) :
    (epoly N a).coeff ℓ = if ℓ ≤ N then a ℓ / ℓ.factorial else 0 := by
  simp [epoly, finsetSum_coeff, coeff_monomial]

lemma epoly_sum {ι : Type*} (s : Finset ι) (N : ℕ) (c : ι → ℚ) (a : ι → ℕ → ℚ) :
    epoly N (fun ℓ => ∑ i ∈ s, c i * a i ℓ) = ∑ i ∈ s, c i • epoly N (a i) := by
  ext ℓ
  simp only [epoly_coeff, finsetSum_coeff, coeff_smul, smul_eq_mul]
  split_ifs
  · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-- Evaluation of an iterated twisted derivative, as a linear functional. -/
noncomputable def twEval (κ z : ℚ) (j : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  (Polynomial.aeval z).toLinearMap ∘ₗ
    ((derivative : Module.End ℚ ℚ[X]) + (-κ) • (1 : Module.End ℚ ℚ[X])) ^ j

lemma twEval_apply (κ z : ℚ) (j : ℕ) (f : ℚ[X]) :
    twEval κ z j f = ((tw κ)^[j] f).eval z := by
  have h2 : (tw κ)^[j] f =
      (((derivative : Module.End ℚ ℚ[X]) + (-κ) • (1 : Module.End ℚ ℚ[X])) ^ j) f := by
    rw [Module.End.pow_apply]
    congr 1
    funext g
    simp [tw, smul_eq_C_mul, sub_eq_add_neg]
  rw [h2]
  simp [twEval, coe_aeval_eq_eval]

/-- Iterates of the twisted derivative as combinations of derivatives. -/
lemma tw_iterate_eq (κ : ℚ) (f : ℚ[X]) (j : ℕ) :
    (tw κ)^[j] f = ∑ ℓ ∈ Finset.range (j + 1),
      ((j.choose ℓ : ℚ) * (-κ) ^ (j - ℓ)) • derivative^[ℓ] f := by
  have h1 : ∀ g : ℚ[X], tw κ g = ((derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) +
      (-κ) • (1 : Module.End ℚ ℚ[X])) g := by
    intro g
    simp [tw, smul_eq_C_mul, sub_eq_add_neg]
  have h2 : (tw κ)^[j] f = (((derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) +
      (-κ) • (1 : Module.End ℚ ℚ[X])) ^ j) f := by
    rw [Module.End.pow_apply]
    congr 1
    funext g; exact h1 g
  have hc : Commute (derivative : Module.End ℚ ℚ[X]) ((-κ) • (1 : Module.End ℚ ℚ[X])) :=
    (Commute.one_right _).smul_right _
  rw [h2, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [smul_pow, one_pow, mul_smul_comm, mul_one, smul_mul_assoc, LinearMap.smul_apply,
    ← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply, Module.End.pow_apply, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul]

lemma eval_zero_derivative_epoly (N : ℕ) (a : ℕ → ℚ) (ℓ : ℕ) (ha : ∀ i, N < i → a i = 0) :
    (derivative^[ℓ] (epoly N a)).eval 0 = a ℓ := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, epoly_coeff]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have : (ℓ.factorial : ℚ) ≠ 0 := by exact_mod_cast ℓ.factorial_ne_zero
  split_ifs with h
  · field_simp
  · rw [ha ℓ (not_le.1 h), mul_zero]

/-- The `j`-th derivative at zero of `exp (-κ z) ∑ a ℓ z ^ ℓ / ℓ!`. -/
def jet (κ : ℤ) (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ ℓ ∈ Finset.range (j + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ

lemma eval_zero_tw (κ : ℤ) (N : ℕ) (a : ℕ → ℤ) (ha : ∀ i, N < i → a i = 0) (j : ℕ) :
    ((tw κ)^[j] (epoly N fun ℓ => (a ℓ : ℚ))).eval 0 = (jet κ a j : ℚ) := by
  rw [tw_iterate_eq, eval_finsetSum, jet]
  push_cast
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [eval_smul, eval_zero_derivative_epoly N _ ℓ fun i hi => by simp [ha i hi], smul_eq_mul]

lemma abs_jet_le (κ : ℤ) (a : ℕ → ℤ) (j : ℕ) {B : ℝ} (hB : ∀ ℓ, |(a ℓ : ℝ)| ≤ B) :
    |(jet κ a j : ℝ)| ≤ (|(κ : ℝ)| + 1) ^ j * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold jet
  push_cast
  rw [add_comm |(κ : ℝ)| 1, add_pow, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast, one_pow, one_mul,
    mul_comm (|(κ : ℝ)| ^ _)]
  exact mul_le_mul_of_nonneg_left (hB ℓ) (by positivity)

/-- Factorial denominators suffice at the point one. -/
lemma exists_int_eval_one (κ : ℤ) (N : ℕ) (a : ℕ → ℤ) (j : ℕ) :
    ∃ z : ℤ, (N.factorial : ℚ) * ((tw κ)^[j] (epoly N fun ℓ => (a ℓ : ℚ))).eval 1 = z := by
  have h1 : ∀ ℓ, ∃ z : ℤ,
      (N.factorial : ℚ) * (derivative^[ℓ] (epoly N fun i => (a i : ℚ))).eval 1 = z := by
    intro ℓ
    have h2 : ∀ i ∈ Finset.range (N + 1), ∃ z : ℤ, (N.factorial : ℚ) *
        (derivative^[ℓ] (monomial i ((a i : ℚ) / i.factorial))).eval 1 = z := by
      intro i hi
      have hi' : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
      obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hi'
      refine ⟨q * (i.descFactorial ℓ) * a i, ?_⟩
      have : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
      rw [← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_natCast_mul, hq]
      push_cast
      simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_X, one_pow, mul_one]
      field_simp
    choose! z hz using h2
    refine ⟨∑ i ∈ Finset.range (N + 1), z i, ?_⟩
    rw [epoly, Polynomial.iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl hz
  choose z hz using h1
  refine ⟨∑ ℓ ∈ Finset.range (j + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * z ℓ, ?_⟩
  rw [tw_iterate_eq, eval_finsetSum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [eval_smul, smul_eq_mul, ← hz ℓ]; ring

attribute [local instance] Matrix.seminormedAddCommGroup in
/-- Siegel's lemma for systems whose number of equations is a smaller multiple of `N` than the
number of unknowns and whose coefficients have exponential size. -/
theorem siegel_exp (d : ℕ) {θ C₁ M : ℝ} (hθ : θ < d) (hC : 0 ≤ C₁) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (α β : Type) [Fintype α] [Fintype β]
      (A : Matrix α β ℤ), Fintype.card β = d * (N + 1) → 0 < Fintype.card α →
      (Fintype.card α : ℝ) ≤ θ * N → (∀ i j, |(A i j : ℝ)| ≤ M * Real.exp (C₁ * N)) →
      ∃ t : β → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧ ∀ j, |(t j : ℝ)| ≤ Real.exp (C * N) := by
  classical
  set e₀ : ℝ := θ / (d - θ) with he₀
  have hd : 0 < (d : ℝ) - θ := by linarith
  by_cases hθ0 : θ < 0
  · refine ⟨0, le_rfl, fun N hN α β _ _ A _ hα hαN _ => ?_⟩
    have h1 : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hθ' : 0 ≤ θ := not_lt.1 hθ0
  have he : 0 ≤ e₀ := div_nonneg hθ' hd.le
  refine ⟨(2 * d + (M + C₁)) * e₀, by positivity, fun N hN α β _ _ A hβ hα hαN hA => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ' : (Fintype.card β : ℝ) = d * (N + 1) := by rw [hβ]; push_cast; ring
  have hgap : ((d : ℝ) - θ) * N ≤ Fintype.card β - Fintype.card α := by
    rw [hβ']; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hgap0 : (0 : ℝ) < Fintype.card β - Fintype.card α := by
    refine lt_of_lt_of_le ?_ hgap
    positivity
  have hlt : Fintype.card α < Fintype.card β := by
    have : (Fintype.card α : ℝ) < Fintype.card β := by linarith
    exact_mod_cast this
  obtain ⟨t, ht0, htA, ht⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hα
  refine ⟨t, ht0, htA, fun j => ?_⟩
  have h1 : |(t j : ℝ)| ≤ ‖t‖ := by
    have := norm_le_pi_norm t j
    rwa [Int.norm_eq_abs] at this
  refine h1.trans (ht.trans ?_)
  have hME : M * Real.exp (C₁ * N) ≤ Real.exp ((M + C₁) * N) := by
    rw [add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (M * N)
    nlinarith
  have hbase : (Fintype.card β : ℝ) * max 1 ‖A‖ ≤ Real.exp ((2 * d + (M + C₁)) * N) := by
    rw [add_mul, Real.exp_add]
    refine mul_le_mul ?_ (max_le ?_ ?_) (by positivity) (Real.exp_pos _).le
    · have := Real.add_one_le_exp (2 * (d : ℝ) * N)
      rw [hβ']
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · exact Real.one_le_exp (by positivity)
    · refine (Matrix.norm_le_iff (Real.exp_pos _).le).2 fun i j => ?_
      rw [Int.norm_eq_abs]
      exact (hA i j).trans hME
  have hexp : (Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α) ≤ e₀ := by
    rw [he₀, div_le_div_iff₀ hgap0 hd]
    nlinarith
  have hE1 : 1 ≤ Real.exp ((2 * d + (M + C₁)) * N) := Real.one_le_exp (by positivity)
  calc _ ≤ Real.exp ((2 * d + (M + C₁)) * N) ^
        ((Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α)) :=
        Real.rpow_le_rpow (by positivity) hbase (div_nonneg (Nat.cast_nonneg _) hgap0.le)
    _ ≤ Real.exp ((2 * d + (M + C₁)) * N) ^ e₀ := Real.rpow_le_rpow_of_exponent_le hE1 hexp
    _ = _ := by rw [← Real.exp_mul]; ring_nf

/-- The Taylor expansion at zero, evaluated at one, for an exponential polynomial. -/
lemma hasSum_tw (κ : ℚ) (f : ℚ[X]) :
    HasSum (fun l : ℕ => ((((tw κ)^[l] f).eval 0 : ℚ) : ℝ) / l.factorial)
      (Real.exp (-κ) * ((f.eval 1 : ℚ) : ℝ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : ∀ l, ((tw κ)^[l] (p + q)).eval 0 =
        ((tw κ)^[l] p).eval 0 + ((tw κ)^[l] q).eval 0 := by
      intro l
      simp only [← twEval_apply, map_add]
    simp only [hadd, eval_add]
    push_cast
    simp only [add_div, mul_add]
    exact hp.add hq
  | monomial i c =>
    have h1 : HasSum (fun l : ℕ => (c : ℝ) * ((-κ : ℝ) ^ l / l.factorial))
        (c * Real.exp (-κ)) := by
      have := NormedSpace.expSeries_div_hasSum_exp (-κ : ℝ)
      rw [← Real.exp_eq_exp_ℝ] at this
      exact this.mul_left _
    have h2 : ∀ l, ((((tw κ)^[l] (monomial i c)).eval 0 : ℚ) : ℝ) / l.factorial =
        if i ≤ l then (c : ℝ) * ((-κ : ℝ) ^ (l - i) / (l - i).factorial) else 0 := by
      intro l
      have e1 : ((tw κ)^[l] (monomial i c)).eval 0 =
          ∑ ℓ ∈ Finset.range (l + 1), if ℓ = i then
            (l.choose i : ℚ) * (-κ) ^ (l - i) * (i.factorial * c) else 0 := by
        rw [tw_iterate_eq, eval_finsetSum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [eval_smul, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, coeff_monomial,
          smul_eq_mul]
        by_cases h : ℓ = i
        · subst h; simp [Nat.descFactorial_self]
        · rw [ite_eq_right h, ite_eq_right (by omega)]; simp
      rw [e1, Finset.sum_ite_eq']
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      split_ifs with h
      · have h3 := Nat.choose_mul_factorial_mul_factorial h
        have h4 : (l.choose i : ℝ) * i.factorial * (l - i).factorial = l.factorial := by
          exact_mod_cast h3
        have h5 : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
        have h6 : ((l - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (l - i).factorial_ne_zero
        push_cast
        rw [← mul_div_assoc, div_eq_div_iff h5 h6, ← h4]; ring
      · simp
    simp only [h2, eval_monomial, one_pow, mul_one]
    rw [← hasSum_nat_add_iff' i, Finset.sum_eq_zero, sub_zero, mul_comm]
    · simpa using h1
    · intro l hl
      rw [ite_eq_right (by simpa using hl)]

/-- A convergent series whose first `T` terms vanish and whose terms are bounded by those of an
exponential series is bounded by the corresponding tail. -/
lemma abs_le_of_hasSum_tail {u : ℕ → ℝ} {v c x : ℝ} (T : ℕ) (hu : HasSum u v)
    (h0 : ∀ l < T, u l = 0) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hb : ∀ l, |u l| ≤ c * (x ^ l / l.factorial)) :
    |v| ≤ c * x ^ T * Real.exp x / T.factorial := by
  have h1 : HasSum (fun l => u (l + T)) v := by
    have := (hasSum_nat_add_iff' T).2 hu
    rwa [Finset.sum_eq_zero (fun l hl => h0 l (Finset.mem_range.1 hl)), sub_zero] at this
  have h2 : HasSum (fun l : ℕ => c * x ^ T / T.factorial * (x ^ l / l.factorial))
      (c * x ^ T / T.factorial * Real.exp x) := by
    have := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have h3 := h1.norm_le_of_bounded h2 (fun l => by
    refine (hb (l + T)).trans ?_
    have h4 : (l.factorial : ℝ) * T.factorial ≤ (l + T).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add l T)
    calc c * (x ^ (l + T) / (l + T).factorial)
        ≤ c * (x ^ (l + T) / (l.factorial * T.factorial)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp)
  rw [Real.norm_eq_abs] at h3
  exact h3.trans (le_of_eq (by ring))

end HarmonicOvershoots
