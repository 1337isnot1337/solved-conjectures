import Conjectures.TaylorSeriesCentre.Points
import Conjectures.TaylorSeriesCentre.LogSums
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The product formula for the coefficients at the centre `0`

For the points `ζ_ε = exp(i ∑ ε_l λ_l)` the sums `∑_ε ζ_ε conj ζ_ε ^ n` are the products
`∏_l 2 cos ((n - 1) λ_l)`. With `λ_l = 2π / 10^(l+1)` their weighted means are at most
`1.36 ^ j + o(1)`, and `1.36 < √2`.
-/

namespace TaylorSeriesCentre

open ComplexConjugate Filter Topology
open scoped Real

noncomputable section

/-! ### The angles -/

/-- The angles `λ_l = 2π / 10^(l+1)`. -/
def ang (l : ℕ) : ℝ := 2 * π / 10 ^ (l + 1)

/-- The integer with the decimal digits `c 0, …, c (j - 1)`. -/
def digits (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => 10 * digits c j + c j

lemma sum_ang (c : ℕ → ℤ) (j : ℕ) :
    ∑ l ∈ Finset.range j, (c l : ℝ) * ang l = 2 * π * (digits c j / 10 ^ j) := by
  induction j with
  | zero => simp [digits]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, digits, ang]
    push_cast
    field_simp
    ring

lemma abs_digits_lt {c : ℕ → ℤ} (hc : ∀ l, |c l| ≤ 4) (j : ℕ) : |digits c j| < 10 ^ j := by
  induction j with
  | zero => simp [digits]
  | succ j ih =>
    have h1 := abs_lt.1 ih
    have h2 := abs_le.1 (hc j)
    rw [digits, pow_succ, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma digits_eq_zero {c : ℕ → ℤ} (hc : ∀ l, |c l| ≤ 4) (j : ℕ) (h : digits c j = 0) :
    ∀ l < j, c l = 0 := by
  induction j with
  | zero => intro l hl; omega
  | succ j ih =>
    rw [digits] at h
    have h2 := abs_le.1 (hc j)
    have h3 : c j = 0 := by omega
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h4 | rfl
    · exact ih (by omega) l h4
    · exact h3

/-- There are no resonances of the angles with coefficients of absolute value at most `4`. -/
lemma nonresonant {j : ℕ} {c : Fin j → ℤ} (hc : ∀ l, |c l| ≤ 4)
    (h : Complex.exp (Complex.I * ((∑ l, (c l : ℝ) * ang l : ℝ) : ℂ)) = 1) : ∀ l, c l = 0 := by
  set c' : ℕ → ℤ := fun l => if hl : l < j then c ⟨l, hl⟩ else 0 with hc'
  have hb : ∀ l, |c' l| ≤ 4 := by
    intro l; simp only [hc']; split_ifs
    · exact hc _
    · simp
  have e : ∑ l, (c l : ℝ) * ang l = ∑ l ∈ Finset.range j, (c' l : ℝ) * ang l := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun l _ => by simp [hc']
  rw [e, sum_ang, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (digits c' j : ℝ) / 10 ^ j = n := by
    have h2 : Complex.I * (2 * π) * ((digits c' j / 10 ^ j : ℝ) : ℂ) =
        Complex.I * (2 * π) * ((n : ℝ) : ℂ) := by
      push_cast at hn ⊢
      linear_combination hn
    have h3 : Complex.I * (2 * π : ℂ) ≠ 0 := by simp
    exact_mod_cast mul_left_cancel₀ h3 h2
  have h2 : digits c' j = n * 10 ^ j := by
    rw [div_eq_iff (by positivity)] at h1
    exact_mod_cast h1
  have h3 := abs_digits_lt hb j
  have h4 : n = 0 := by
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 10 ^ j)] at h3
    have : |n| < 1 := by
      by_contra h5
      push Not at h5
      nlinarith [(by positivity : (0 : ℤ) < 10 ^ j)]
    exact Int.abs_lt_one_iff.1 this
  rw [h4, zero_mul] at h2
  intro l
  have := digits_eq_zero hb j h2 l l.2
  simpa [hc'] using this

/-- The points with these angles are different. -/
lemma point_ang_injective (j : ℕ) : Function.Injective (point ang j) := by
  intro ε ε' h
  rw [point, point] at h
  have h1 := nonresonant (c := fun l => (if ε l then 1 else -1) - (if ε' l then 1 else -1))
    (fun l => by split_ifs <;> norm_num) (by
      have e : (∑ l, (((if ε l then 1 else -1) - (if ε' l then 1 else -1) : ℤ) : ℝ) * ang l : ℝ) =
          (∑ l, (if ε l then 1 else -1) * ang l) - ∑ l, (if ε' l then 1 else -1) * ang l := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> push_cast <;> ring
      rw [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)])
  funext l
  have h3 := h1 l
  rcases Bool.eq_false_or_eq_true (ε l) with h4 | h4 <;>
    rcases Bool.eq_false_or_eq_true (ε' l) with h5 | h5 <;> simp [h4, h5] at h3 ⊢

/-! ### The product formula -/

lemma sum_point (lam : ℕ → ℝ) (j n : ℕ) :
    ∑ ε, point lam j ε * conj (point lam j ε) ^ n =
      ((∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * lam l) : ℝ) : ℂ) := by
  have h1 : ∀ ε : Fin j → Bool, point lam j ε * conj (point lam j ε) ^ n =
      ∏ l, Complex.exp (-(Complex.I * ((n : ℝ) - 1 : ℝ) * ((if ε l then 1 else -1 : ℝ) * lam l))) := by
    intro ε
    rw [← Complex.exp_sum, point, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, Finset.sum_neg_distrib, ← Finset.mul_sum]
    push_cast
    ring
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin j => (Finset.univ : Finset Bool))
    (fun l b => Complex.exp (-(Complex.I * ((n : ℝ) - 1 : ℝ) * ((if b then 1 else -1 : ℝ) * lam l))))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  push_cast
  rw [Complex.two_cos, add_comm]
  congr 1 <;> · congr 1; simp; ring

/-! ### A trigonometric majorant of `|2 cos θ|` -/

/-- The frequencies of the majorant. -/
def frq : Fin 5 → ℤ := ![0, 2, -2, 4, -4]

/-- The coefficients of the majorant. -/
def cof : Fin 5 → ℝ := ![1.36, 0.355, 0.355, -0.03, -0.03]

lemma majorant (θ : ℝ) : |2 * Real.cos θ| ≤ ∑ i, cof i * Real.cos (frq i * θ) := by
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have e : ∑ i, cof i * Real.cos (frq i * θ) =
      1.36 + 0.71 * Real.cos (2 * θ) - 0.06 * Real.cos (4 * θ) := by
    simp only [Fin.sum_univ_five, cof, frq]
    simp only [Matrix.cons_val]
    push_cast
    have e2 : Real.cos (-2 * θ) = Real.cos (2 * θ) := by rw [neg_mul, Real.cos_neg]
    have e4 : Real.cos (-4 * θ) = Real.cos (4 * θ) := by rw [neg_mul, Real.cos_neg]
    rw [e2, e4, zero_mul, Real.cos_zero]
    ring
  rw [e, h4, h2]
  set u := |2 * Real.cos θ| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu2 : u ≤ 2 := by
    rw [hu, abs_mul, abs_two]; linarith [Real.abs_cos_le_one θ]
  have hc : Real.cos θ ^ 2 = u ^ 2 / 4 := by rw [hu, sq_abs]; ring
  rw [hc]
  have hq : 0 ≤ 0.2986 - 0.03 * u ^ 2 - 0.084 * u := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (u - 1.4)) hq]

/-- The characters in the product of the majorants. -/
def chr (j : ℕ) (k : Fin j → Fin 5) : ℂ :=
  Complex.exp (Complex.I * ((∑ l, (frq (k l) : ℝ) * ang l : ℝ) : ℂ))

lemma norm_chr (j : ℕ) (k : Fin j → Fin 5) : ‖chr j k‖ = 1 := by
  rw [chr, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma prod_majorant (j n : ℕ) :
    ((∏ l : Fin j, ∑ i, cof i * Real.cos (frq i * (((n : ℝ) - 1) * ang l)) : ℝ) : ℂ) =
      ∑ k : Fin j → Fin 5, ((∏ l, cof (k l) : ℝ) : ℂ) * ((chr j k)⁻¹ * chr j k ^ n) := by
  have h1 : ∀ θ : ℝ, ((∑ i, cof i * Real.cos (frq i * θ) : ℝ) : ℂ) =
      ∑ i, (cof i : ℂ) * Complex.exp (Complex.I * (frq i * θ)) := by
    intro θ
    simp only [Fin.sum_univ_five, cof, frq]
    simp only [Matrix.cons_val]
    push_cast
    have e1 : ∀ x : ℂ, Complex.exp (Complex.I * x) = Complex.cos x + Complex.sin x * Complex.I := by
      intro x; rw [mul_comm, Complex.exp_mul_I]
    simp only [e1, neg_mul, Complex.cos_neg, Complex.sin_neg]
    simp only [zero_mul, Complex.sin_zero]
    ring
  rw [Complex.ofReal_prod]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin j => (Finset.univ : Finset (Fin 5)))
    (fun l i => (cof i : ℂ) * Complex.exp (Complex.I * (frq i * (((n : ℝ) - 1) * ang l : ℝ))))
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
  congr 1
  rw [chr, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  rw [← Finset.mul_sum]
  have : ∑ l : Fin j, (frq (k l) : ℂ) * (((n : ℂ) - 1) * ang l) =
      ((n : ℂ) - 1) * ∑ l : Fin j, (frq (k l) : ℂ) * ang l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]; ring

/-! ### Weighted means -/

lemma hasSum_weight_char {χ : ℂ} (hχ : ‖χ‖ = 1) (σ : ℝ) :
    HasSum (fun n => (weight 1 n σ : ℂ) * χ ^ n)
      (Real.exp (-σ) / (1 + Real.exp (-σ) - χ)) := by
  set x := Real.exp (-σ) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have h1 : (1 + x : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + x : ℝ) ≠ 0)
  have hn : ‖χ / (1 + x : ℂ)‖ < 1 := by
    have : (1 + x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, hχ, this, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (by positivity)]
    linarith
  have h2 := (hasSum_geometric_of_norm_lt_one hn).mul_left ((x : ℂ) / (1 + x))
  have h3 : 1 + x - χ ≠ 0 := by
    intro h
    have : χ / (1 + x : ℂ) = 1 := by rw [div_eq_one_iff_eq h1]; linear_combination -h
    rw [this] at hn; simp at hn
  convert h2 using 1
  · funext n
    rw [weight, one_mul, ← hx, div_pow]
    push_cast
    field_simp
    ring
  · have h4 : 1 - χ / (1 + x : ℂ) ≠ 0 := by
      intro h; rw [← sub_eq_zero.1 h] at hn; simp at hn
    field_simp

lemma norm_le_of_ne {χ : ℂ} (hχ : ‖χ‖ = 1) (h1 : χ ≠ 1) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) / (1 + x - χ)‖ ≤ x / ‖1 - χ‖ := by
  have h0 : 0 < ‖1 - χ‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
  refine div_le_div_of_nonneg_left hx.le h0 ?_
  have hre : χ.re ≤ 1 := (Complex.re_le_norm χ).trans hχ.le
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  nlinarith

/-- The weighted means of the products are at most `1.36 ^ j + O(e^{-σ})`. -/
lemma sum_weight_prod_le (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (σ : ℝ) (N : ℕ),
    ∑ n ∈ Finset.range N, weight 1 n σ * |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| ≤
      1.36 ^ j + D * Real.exp (-σ) := by
  classical
  set A : (Fin j → Fin 5) → ℝ := fun k => ∏ l, cof (k l) with hA
  refine ⟨∑ k with k ≠ 0, |A k| / ‖1 - chr j k‖, Finset.sum_nonneg fun k _ => by positivity,
    fun σ N => ?_⟩
  set x := Real.exp (-σ) with hx
  have hx0 : 0 < x := Real.exp_pos _
  set R : ℕ → ℝ := fun n => ∏ l : Fin j, ∑ i, cof i * Real.cos (frq i * (((n : ℝ) - 1) * ang l))
    with hR
  have hPR : ∀ n : ℕ, |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| ≤ R n := by
    intro n
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => majorant _
  have hsumC : HasSum (fun n => ((weight 1 n σ * R n : ℝ) : ℂ))
      (∑ k, (A k : ℂ) * (chr j k)⁻¹ * (x / (1 + x - chr j k))) := by
    have : ∀ n : ℕ, ((weight 1 n σ * R n : ℝ) : ℂ) =
        ∑ k, (A k : ℂ) * (chr j k)⁻¹ * ((weight 1 n σ : ℂ) * chr j k ^ n) := by
      intro n
      rw [Complex.ofReal_mul, hR, prod_majorant, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this]
    exact hasSum_sum fun k _ => (hasSum_weight_char (norm_chr j k) σ).mul_left _
  set T := ∑ k, (A k : ℂ) * (chr j k)⁻¹ * (x / (1 + x - chr j k)) with hT
  have hsumR : HasSum (fun n => weight 1 n σ * R n) T.re := by
    have := Complex.hasSum_re hsumC
    simpa using this
  have h1 : ∑ n ∈ Finset.range N, weight 1 n σ *
      |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| ≤ T.re := by
    refine le_trans (Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hPR n) (weight_nonneg one_pos n σ)) ?_
    exact sum_le_hasSum _ (fun n _ => mul_nonneg (weight_nonneg one_pos n σ)
      ((abs_nonneg _).trans (hPR n))) hsumR
  refine h1.trans ((Complex.re_le_norm T).trans ?_)
  have hsplit : T = (A 0 : ℂ) * (chr j 0)⁻¹ * (x / (1 + x - chr j 0)) +
      ∑ k with k ≠ 0, (A k : ℂ) * (chr j k)⁻¹ * (x / (1 + x - chr j k)) := by
    rw [hT, Finset.filter_ne' Finset.univ 0]
    exact (Finset.add_sum_erase Finset.univ
      (fun k => (A k : ℂ) * (chr j k)⁻¹ * (x / (1 + x - chr j k))) (Finset.mem_univ 0)).symm
  have hc0 : chr j 0 = 1 := by simp [chr, frq]
  have hA0 : A 0 = 1.36 ^ j := by simp [hA, cof]
  have hx1 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [hsplit, hc0, hA0]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [add_sub_cancel_left, div_self hx1, inv_one, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2
    have hne : chr j k ≠ 1 := by
      intro h
      have h2 := nonresonant (c := fun l => frq (k l)) (fun l => by
        generalize k l = i; fin_cases i <;> simp [frq]) h
      apply hk0
      funext l
      have := h2 l
      generalize k l = i at this
      fin_cases i <;> simp [frq] at this ⊢
    rw [norm_mul, norm_mul, norm_inv, norm_chr, inv_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    calc _ ≤ |A k| * (x / ‖1 - chr j k‖) :=
          mul_le_mul_of_nonneg_left (norm_le_of_ne (norm_chr j k) hne hx0) (abs_nonneg _)
      _ = _ := by ring

end

end TaylorSeriesCentre
