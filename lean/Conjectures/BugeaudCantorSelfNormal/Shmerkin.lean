import Conjectures.BugeaudCantorSelfNormal.SelfSimilar
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.LiminfLimsup

/-!
# `L^q` dimensions and Shmerkin's convolution theorem

`ShmerkinConvolution` states Theorem 7.2 of P. Shmerkin, *On Furstenberg's intersection
conjecture, self-similar measures, and the `L^q` norms of convolutions*, Ann. of Math. 189 (2019).
It is a hypothesis of the results that use it. The rest of the file relates `L^q` dimensions to
power bounds for the masses of intervals.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality Polynomial
open scoped ENNReal

namespace BugeaudCantorSelfNormal

/-- The dyadic interval `[j 2^{-l}, (j + 1) 2^{-l})`. -/
def cell (l : ℕ) (j : ℤ) : Set ℝ := Ico (j / 2 ^ l) ((j + 1) / 2 ^ l)

/-- The sum of the `q`-th powers of the masses of the dyadic intervals of length `2^{-l}`. -/
noncomputable def lqSum (μ : Measure ℝ) (q : ℝ) (l : ℕ) : ℝ := ∑' j : ℤ, μ.real (cell l j) ^ q

/-- The lower `L^q` dimension of a probability with bounded support, for `q > 1`. -/
noncomputable def lqDim (μ : Measure ℝ) (q : ℝ) : ℝ :=
  liminf (fun l : ℕ => -Real.log (lqSum μ q l) / ((q - 1) * (l * Real.log 2))) atTop

/-- **Shmerkin's Theorem 7.2.** Let `η₁`, `η₂` be the laws of `∑ l_j^n X_n` for independent letters
with finitely supported laws, `0 < l₂ < l₁ < 1`, and suppose that `log l₂ / log l₁` is irrational.
Suppose that for some `R > 0` and infinitely many `n`, all nonzero polynomials of degree at most
`n` with coefficients in the difference set of the `j`-th alphabet have absolute value at least
`l₁ ^ (R n)` at `l_j`, for `j = 1, 2`. Then for all finite `q > 1` the `L^q` dimension of the
convolution is the smaller of the sum of the dimensions and 1. -/
def ShmerkinConvolution : Prop :=
  ∀ (m₁ m₂ : ℕ) (p₁ t₁ : Fin m₁ → ℝ) (p₂ t₂ : Fin m₂ → ℝ) (l₁ l₂ : ℝ),
    Weights p₁ → Weights p₂ → Function.Injective t₁ → Function.Injective t₂ →
    0 < l₂ → l₂ < l₁ → l₁ < 1 → Irrational (Real.log l₂ / Real.log l₁) →
    (∃ R : ℝ, 0 < R ∧ ∃ᶠ n : ℕ in atTop,
      (∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ n → (∀ i, ∃ a b, P.coeff i = t₁ a - t₁ b) →
        l₁ ^ (R * n) ≤ |P.eval l₁|) ∧
      (∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ n → (∀ i, ∃ a b, P.coeff i = t₂ a - t₂ b) →
        l₁ ^ (R * n) ≤ |P.eval l₂|)) →
    ∀ q : ℝ, 1 < q → lqDim (ssLaw p₁ l₁ t₁ ∗ ssLaw p₂ l₂ t₂) q
      = min (lqDim (ssLaw p₁ l₁ t₁) q + lqDim (ssLaw p₂ l₂ t₂) q) 1

lemma measurableSet_cell (l : ℕ) (j : ℤ) : MeasurableSet (cell l j) := measurableSet_Ico

lemma mem_cell_floor (l : ℕ) (x : ℝ) : x ∈ cell l ⌊2 ^ l * x⌋ := by
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  constructor
  · rw [div_le_iff₀ h2, mul_comm]; exact Int.floor_le _
  · rw [lt_div_iff₀ h2, mul_comm]; exact Int.lt_floor_add_one _

lemma pairwise_disjoint_cell (l : ℕ) : Pairwise (Function.onFun Disjoint (cell l)) := by
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  intro i j hij
  refine Set.disjoint_left.2 fun x hx hy => hij ?_
  have h1 : ∀ k, x ∈ cell l k → ⌊2 ^ l * x⌋ = k := fun k hk => by
    rw [Int.floor_eq_iff, mul_comm]
    exact ⟨(div_le_iff₀ h2).1 hk.1, (lt_div_iff₀ h2).1 hk.2⟩
  exact (h1 i hx).symm.trans (h1 j hy)

lemma hasSum_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :
    HasSum (fun j => μ.real (cell l j)) 1 := by
  have h := measure_iUnion (μ := μ) (pairwise_disjoint_cell l) (measurableSet_cell l)
  rw [eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, mem_cell_floor l x⟩, measure_univ] at h
  have h1 := ENNReal.hasSum_toReal (h ▸ ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _, ← h] at h1

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
include hq

/-- A bound for the masses of the cells bounds the `q`-th power sum. -/
lemma lqSum_le {t : ℝ} {l : ℕ} (h : ∀ j, μ.real (cell l j) ≤ t) :
    Summable (fun j => μ.real (cell l j) ^ q) ∧ lqSum μ q l ≤ t ^ (q - 1) := by
  have hs := hasSum_cell μ l
  have h1 : ∀ j, μ.real (cell l j) ^ q ≤ t ^ (q - 1) * μ.real (cell l j) := by
    intro j
    have h0 : 0 ≤ μ.real (cell l j) := measureReal_nonneg
    calc _ = μ.real (cell l j) ^ (q - 1) * μ.real (cell l j) := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring,
            Real.rpow_add_of_nonneg h0 (by linarith) zero_le_one, Real.rpow_one]
      _ ≤ _ := by gcongr; exact h j
  have h2 := hs.mul_left (t ^ (q - 1))
  have h3 : Summable (fun j => μ.real (cell l j) ^ q) :=
    Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg measureReal_nonneg _) h1 h2.summable
  refine ⟨h3, (h3.tsum_le_tsum h1 h2.summable).trans ?_⟩
  rw [h2.tsum_eq, mul_one]

lemma rpow_cell_le (l : ℕ) (j : ℤ) : μ.real (cell l j) ^ q ≤ lqSum μ q l :=
  (lqSum_le hq (t := 1) fun _ => measureReal_le_one).1.le_tsum j
    fun _ _ => Real.rpow_nonneg measureReal_nonneg _

lemma lqSum_pos (l : ℕ) : 0 < lqSum μ q l := by
  obtain ⟨j, hj⟩ : ∃ j, μ.real (cell l j) ≠ 0 := by
    by_contra! h
    have := (hasSum_cell μ l).tsum_eq
    simp [h] at this
  exact (Real.rpow_pos_of_pos (measureReal_nonneg.lt_of_ne' hj) _).trans_le (rpow_cell_le hq l j)

lemma isBoundedUnder_lq :
    IsBoundedUnder (· ≥ ·) atTop
      fun l : ℕ => -Real.log (lqSum μ q l) / ((q - 1) * (l * Real.log 2)) := by
  refine isBoundedUnder_of ⟨0, fun l => ?_⟩
  have h1 := (lqSum_le (μ := μ) hq (t := 1) (l := l) fun _ => measureReal_le_one).2
  rw [Real.one_rpow] at h1
  have h2 := Real.log_nonpos (lqSum_pos (μ := μ) hq l).le h1
  have h3 := Real.log_nonneg one_le_two
  have h4 : 0 ≤ q - 1 := by linarith
  exact div_nonneg (by linarith) (by positivity)

lemma isCoboundedUnder_lq {K : ℕ} (hK : μ (Icc (-K : ℝ) K)ᶜ = 0) :
    IsCoboundedUnder (· ≥ ·) atTop
      fun l : ℕ => -Real.log (lqSum μ q l) / ((q - 1) * (l * Real.log 2)) := by
  have hl2 := Real.log_pos one_lt_two
  have hq1 : 0 < q - 1 := by linarith
  set A := q * (Real.log (2 * K + 1) + Real.log 2) / ((q - 1) * Real.log 2) with hA
  have hb : ∀ᶠ l : ℕ in atTop,
      -Real.log (lqSum μ q l) / ((q - 1) * (l * Real.log 2)) ≤ A := by
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : (0 : ℝ) < 2 ^ l := by positivity
    set s : Finset ℤ := Finset.Icc (-(K * 2 ^ l)) (K * 2 ^ l) with hs
    have hcard : (s.card : ℝ) ≤ (2 * K + 1) * 2 ^ l := by
      have h3 : s.card = 2 * (K * 2 ^ l) + 1 := by
        rw [hs, Int.card_Icc]; zify; rw [Int.toNat_of_nonneg (by linarith [show (0 : ℤ) ≤ K * 2 ^ l by positivity])]; ring
      rw [h3]; push_cast
      have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
      nlinarith
    have hcov : (1 : ℝ) ≤ ∑ j ∈ s, μ.real (cell l j) := by
      have h3 : μ.real (Icc (-K : ℝ) K) = 1 := by
        rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Icc).1 hK]; simp
      rw [← h3]
      refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s (cell l))
      refine mem_iUnion₂.2 ⟨_, ?_, mem_cell_floor l x⟩
      rw [hs, Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; nlinarith [hx.1]
      · have : (⌊2 ^ l * x⌋ : ℝ) ≤ K * 2 ^ l := (Int.floor_le _).trans (by nlinarith [hx.2])
        exact_mod_cast this
    set N := (2 * (K : ℝ) + 1) * 2 ^ l with hN
    have hN0 : 0 < N := by positivity
    obtain ⟨j, -, hj⟩ : ∃ j ∈ s, N⁻¹ ≤ μ.real (cell l j) := by
      by_contra! h
      have hne : s.Nonempty := ⟨0, by
        rw [hs, Finset.mem_Icc]; exact ⟨neg_nonpos.2 (by positivity), by positivity⟩⟩
      have h4 := Finset.sum_lt_sum_of_nonempty hne h
      rw [Finset.sum_const, nsmul_eq_mul] at h4
      have h5 : s.card * N⁻¹ ≤ N * N⁻¹ := by gcongr
      rw [mul_inv_cancel₀ hN0.ne'] at h5
      linarith
    have h5 : N⁻¹ ^ q ≤ lqSum μ q l :=
      (Real.rpow_le_rpow (by positivity) hj (by linarith)).trans (rpow_cell_le hq l j)
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_rpow (by positivity), Real.log_inv, hN, Real.log_mul (by positivity) h2.ne',
      Real.log_pow] at h6
    have h7 : 0 ≤ Real.log (2 * K + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ K := K.cast_nonneg
      linarith)
    rw [div_le_iff₀ (by positivity)]
    have h8 : A * ((q - 1) * (l * Real.log 2)) = q * (Real.log (2 * K + 1) + Real.log 2) * l := by
      rw [hA]; field_simp
    rw [h8]
    have h9 : Real.log (2 * K + 1) ≤ Real.log (2 * K + 1) * l := le_mul_of_one_le_right h7 hl'
    have h10 : 0 ≤ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h9 h10]
  exact (isBoundedUnder_of_eventually_le hb).isCoboundedUnder_ge

/-- A power bound for the masses of intervals bounds the `L^q` dimension below. -/
lemma le_lqDim {K : ℕ} (hK : μ (Icc (-K : ℝ) K)ᶜ = 0) {C s : ℝ} (hC : 1 ≤ C)
    (h : ∀ c h : ℝ, 0 < h → μ (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ s)) : s ≤ lqDim μ q := by
  have hl2 := Real.log_pos one_lt_two
  have hq1 : 0 < q - 1 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  refine le_liminf_of_le (isCoboundedUnder_lq hq hK) ?_
  obtain ⟨l0, hl0⟩ := exists_nat_ge (Real.log C / (ε * Real.log 2))
  filter_upwards [eventually_ge_atTop l0, eventually_ge_atTop 1] with l hl hl1
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl1
  have h1 : ∀ j, μ.real (cell l j) ≤ C * ((2 : ℝ) ^ l)⁻¹ ^ s := by
    intro j
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun x hx => ?_).trans
      (h (j / 2 ^ l) ((2 ^ l)⁻¹) (by positivity)))
    refine ⟨hx.1, hx.2.le.trans (le_of_eq ?_)⟩
    ring
  have h2 := (lqSum_le hq h1).2
  have h3 := Real.log_le_log (lqSum_pos hq l) h2
  have hC0 : 0 < C := by linarith
  rw [Real.log_rpow (by positivity), Real.log_mul hC0.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_inv, Real.log_pow] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 : Real.log C ≤ l * (ε * Real.log 2) := by
    rw [← div_le_iff₀ (by positivity)]; exact hl0.trans (by exact_mod_cast hl)
  have h5 := mul_le_mul_of_nonneg_left h4 hq1.le
  nlinarith

/-- A lower bound for the `L^q` dimension gives a power bound for the masses of intervals. -/
lemma power_bound_of_lqDim {s s' : ℝ} (hs : 0 < s) (hs' : s ≤ (1 - 1 / q) * s')
    (h : s' < lqDim μ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c h : ℝ, 0 < h → μ (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ s) := by
  have hl2 := Real.log_pos one_lt_two
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have h1 := eventually_lt_of_lt_liminf h (isBoundedUnder_lq hq)
  obtain ⟨l0, hl0⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  have hcell : ∀ l ≥ l0, ∀ j, μ.real (cell l j) ≤ ((2 : ℝ) ^ l)⁻¹ ^ s := by
    intro l hl j
    obtain ⟨h2, h3⟩ := hl0 l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast h3
    rw [lt_div_iff₀ (by positivity)] at h2
    rcases (measureReal_nonneg (μ := μ) (s := cell l j)).eq_or_lt with h4 | h4
    · rw [← h4]; positivity
    · have h5 := Real.log_le_log (Real.rpow_pos_of_pos h4 _) (rpow_cell_le (μ := μ) hq l j)
      rw [Real.log_rpow h4] at h5
      rw [← Real.log_le_log_iff h4 (by positivity), Real.log_rpow (by positivity), Real.log_inv,
        Real.log_pow]
      have h6 : s * q ≤ (q - 1) * s' := by
        calc _ ≤ (1 - 1 / q) * s' * q := by gcongr
          _ = _ := by field_simp
      have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ l * Real.log 2)
      have h8 : q * Real.log (μ.real (cell l j)) ≤ q * (s * -(l * Real.log 2)) := by nlinarith
      exact le_of_mul_le_mul_left h8 hq0
  set h0 : ℝ := ((2 : ℝ) ^ l0)⁻¹ with hh0
  have hh00 : 0 < h0 := by positivity
  refine ⟨max (2 * 2 ^ s) (max 1 (h0⁻¹ ^ s)), (le_max_left _ _).trans (le_max_right _ _),
    fun c x hx => ?_⟩
  have hxs : 0 < x ^ s := by positivity
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total x h0 with hx0 | hx0
  · obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near_of_lt_one (x := x) hx
      (hx0.trans (by rw [hh0]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
      (y := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hl : l0 ≤ l := by
      by_contra hc
      have h9 : ((1 : ℝ) / 2) ^ l0 ≤ (1 / 2) ^ (l + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hh0, ← inv_pow] at hx0
      norm_num at h9 hl1 hx0
      linarith
    have hi : ((1 : ℝ) / 2) ^ l = ((2 : ℝ) ^ l)⁻¹ := by rw [one_div, inv_pow]
    have h2l : (0 : ℝ) < 2 ^ l := by positivity
    have hcov : Icc c (c + x) ⊆ cell l ⌊2 ^ l * c⌋ ∪ cell l (⌊2 ^ l * c⌋ + 1) := by
      intro y hy
      have h9 := Int.floor_le (2 ^ l * c)
      have h10 := Int.lt_floor_add_one (2 ^ l * c)
      rw [hi] at hl2
      have h11 : 2 ^ l * x ≤ 1 := by
        calc _ ≤ 2 ^ l * ((2 : ℝ) ^ l)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ h2l.ne'
      have h12 := mul_le_mul_of_nonneg_left hy.1 h2l.le
      have h13 := mul_le_mul_of_nonneg_left hy.2 h2l.le
      simp only [cell, mem_union, mem_Ico, div_le_iff₀ h2l, lt_div_iff₀ h2l]
      push_cast
      rcases lt_or_ge (2 ^ l * y) (⌊2 ^ l * c⌋ + 1) with h14 | h14
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    calc _ ≤ μ.real (cell l ⌊2 ^ l * c⌋) + μ.real (cell l (⌊2 ^ l * c⌋ + 1)) :=
          (measureReal_mono hcov).trans (measureReal_union_le _ _)
      _ ≤ ((2 : ℝ) ^ l)⁻¹ ^ s + ((2 : ℝ) ^ l)⁻¹ ^ s := add_le_add (hcell l hl _) (hcell l hl _)
      _ = 2 * ((2 : ℝ) ^ l)⁻¹ ^ s := by ring
      _ ≤ 2 * (2 * x) ^ s := by
          gcongr
          rw [← hi]; rw [pow_succ] at hl1; linarith
      _ = 2 * 2 ^ s * x ^ s := by rw [Real.mul_rpow (by norm_num) hx.le]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · refine measureReal_le_one.trans ?_
    have h9 : 1 ≤ (h0⁻¹ * x) ^ s := by
      refine Real.one_le_rpow ?_ hs.le
      rw [inv_mul_eq_div]; exact (one_le_div hh00).2 hx0
    rw [Real.mul_rpow (by positivity) hx.le] at h9
    refine h9.trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

end

/-- The coded law has bounded support. -/
lemma exists_support {m : ℕ} (p : Fin m → ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Fin m → ℝ) :
    ∃ K : ℕ, ssLaw p r u (Icc (-K : ℝ) K)ᶜ = 0 := by
  obtain ⟨D, hD0, hD⟩ := exists_code_bound hr0 hr1 u
  obtain ⟨K, hK⟩ := exists_nat_ge D
  refine ⟨K, ?_⟩
  rw [ssLaw_apply _ _ _ measurableSet_Icc.compl]
  convert measure_empty (μ := codeLaw p)
  refine eq_empty_of_forall_notMem fun ω hω => hω ?_
  have := abs_le.1 (hD ω)
  exact ⟨by linarith, by linarith⟩

/-- Polynomials with coefficients in the difference set are differences of coded sums. -/
lemma poly_separated {m : ℕ} {t : Fin m → ℝ} {l c : ℝ} {n : ℕ}
    (h : ∀ v w : Fin (n + 1) → Fin m, v ≠ w → c ^ (n + 1) ≤ |psum l t v - psum l t w|)
    {P : ℝ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ n) (hc : ∀ i, ∃ a b, P.coeff i = t a - t b) :
    c ^ (n + 1) ≤ |P.eval l| := by
  choose a b hab using hc
  have h1 : P.eval l = psum l t (fun i : Fin (n + 1) => a i) - psum l t fun i : Fin (n + 1) => b i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), psum, psum, ← Finset.sum_sub_distrib,
      Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hab]; ring
  rw [h1]
  refine h _ _ fun h2 => hP ?_
  ext i
  rw [coeff_zero]
  rcases Nat.lt_or_ge i (n + 1) with hi | hi
  · rw [hab, show a i = b i from congrFun h2 ⟨i, hi⟩, sub_self]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The separation hypothesis of Shmerkin's theorem. -/
lemma common_separation {m₁ m₂ : ℕ} {t₁ : Fin m₁ → ℝ} {t₂ : Fin m₂ → ℝ} {l₁ l₂ : ℝ} (h2 : 0 < l₂)
    (h21 : l₂ < l₁) (h1 : l₁ < 1) (hs : ExpSep l₁ t₁)
    (hs' : ∀ n, ∀ v w : Fin n → Fin m₂, v ≠ w → l₂ ^ n ≤ |psum l₂ t₂ v - psum l₂ t₂ w|) :
    ∃ R : ℝ, 0 < R ∧ ∃ᶠ n : ℕ in atTop,
      (∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ n → (∀ i, ∃ a b, P.coeff i = t₁ a - t₁ b) →
        l₁ ^ (R * n) ≤ |P.eval l₁|) ∧
      (∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ n → (∀ i, ∃ a b, P.coeff i = t₂ a - t₂ b) →
        l₁ ^ (R * n) ≤ |P.eval l₂|) := by
  obtain ⟨c, hc0, hc1, hf⟩ := hs
  have hl0 : 0 < l₁ := h2.trans h21
  have hlog : Real.log l₁ < 0 := Real.log_neg hl0 h1
  set e := min c l₂ with he
  have he0 : 0 < e := lt_min hc0 h2
  have he1 : e < 1 := (min_le_left _ _).trans_lt hc1
  have hle : Real.log e < 0 := Real.log_neg he0 he1
  refine ⟨2 * (Real.log e / Real.log l₁), mul_pos two_pos (div_pos_of_neg_of_neg hle hlog), ?_⟩
  rw [frequently_atTop]
  intro a
  obtain ⟨n', hn', hsep⟩ := frequently_atTop.1 hf (a + 2)
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have key : l₁ ^ (2 * (Real.log e / Real.log l₁) * n) ≤ e ^ (n + 1) := by
    have h3 : l₁ ^ (2 * (Real.log e / Real.log l₁) * n) = e ^ (2 * n) := by
      rw [Real.rpow_def_of_pos hl0, show Real.log l₁ * (2 * (Real.log e / Real.log l₁) * n)
        = ((2 * n : ℕ) : ℝ) * Real.log e by push_cast; field_simp [hlog.ne], Real.exp_nat_mul,
        Real.exp_log he0]
    rw [h3]
    exact pow_le_pow_of_le_one he0.le he1.le (by omega)
  refine ⟨n, by omega, fun P hP hd hc => ?_, fun P hP hd hc => ?_⟩
  · refine key.trans (le_trans ?_ (poly_separated hsep hP hd hc))
    gcongr; exact min_le_left _ _
  · refine key.trans (le_trans ?_ (poly_separated (hs' (n + 1)) hP hd hc))
    gcongr; exact min_le_right _ _

/-- **Power bound for the convolution**, from Shmerkin's theorem. -/
theorem conv_power_bound (hSh : ShmerkinConvolution) {m₁ m₂ : ℕ} {p₁ t₁ : Fin m₁ → ℝ}
    {p₂ t₂ : Fin m₂ → ℝ} {l₁ l₂ : ℝ} (hp₁ : Weights p₁) (hp₂ : Weights p₂)
    (ht₁ : Function.Injective t₁) (ht₂ : Function.Injective t₂) (h2 : 0 < l₂) (h21 : l₂ < l₁)
    (h1 : l₁ < 1) (hirr : Irrational (Real.log l₂ / Real.log l₁)) (hs : ExpSep l₁ t₁)
    (hs' : ∀ n, ∀ v w : Fin n → Fin m₂, v ≠ w → l₂ ^ n ≤ |psum l₂ t₂ v - psum l₂ t₂ w|)
    {C₁ C₂ α d s : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hb₁ : ∀ c h : ℝ, 0 < h → ssLaw p₁ l₁ t₁ (Icc c (c + h)) ≤ ENNReal.ofReal (C₁ * h ^ α))
    (hb₂ : ∀ c h : ℝ, 0 < h → ssLaw p₂ l₂ t₂ (Icc c (c + h)) ≤ ENNReal.ofReal (C₂ * h ^ d))
    (hs0 : 0 < s) (hs1 : s < 1) (hsd : s < α + d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c h : ℝ, 0 < h →
      (ssLaw p₁ l₁ t₁ ∗ ssLaw p₂ l₂ t₂) (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ s) := by
  have := isProbabilityMeasure_ssLaw hp₁ l₁ t₁
  have := isProbabilityMeasure_ssLaw hp₂ l₂ t₂
  obtain ⟨K₁, hK₁⟩ := exists_support p₁ (h2.trans h21) h1 t₁
  obtain ⟨K₂, hK₂⟩ := exists_support p₂ h2 (h21.trans h1) t₂
  set D := min (α + d) 1 with hD
  have hsD : s < D := lt_min hsd hs1
  have hD0 : 0 < D := hs0.trans hsD
  set s' := (s + D) / 2 with hs'def
  have hss' : s < s' := by rw [hs'def]; linarith
  have hs'D : s' < D := by rw [hs'def]; linarith
  have hs'0 : 0 < s' := hs0.trans hss'
  set q := 2 + s' / (s' - s) with hq
  have hq0 : 0 < s' / (s' - s) := div_pos hs'0 (by linarith)
  have hq1 : 1 < q := by rw [hq]; linarith
  have hqs : s ≤ (1 - 1 / q) * s' := by
    have h3 : s' / (s' - s) ≤ q := by rw [hq]; linarith
    rw [div_le_iff₀ (by linarith)] at h3
    have h4 : 1 / q * s' ≤ s' - s := by
      rw [one_div, inv_mul_le_iff₀ (by linarith)]; exact h3
    linarith
  refine power_bound_of_lqDim hq1 hs0 hqs (hs'D.trans_le ?_)
  rw [hSh m₁ m₂ p₁ t₁ p₂ t₂ l₁ l₂ hp₁ hp₂ ht₁ ht₂ h2 h21 h1 hirr
    (common_separation h2 h21 h1 hs hs') q hq1]
  exact min_le_min_right _ (add_le_add (le_lqDim hq1 hK₁ hC₁ hb₁) (le_lqDim hq1 hK₂ hC₂ hb₂))

end BugeaudCantorSelfNormal
