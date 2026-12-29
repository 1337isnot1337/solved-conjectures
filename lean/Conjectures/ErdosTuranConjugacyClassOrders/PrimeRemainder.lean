import Conjectures.ErdosTuranConjugacyClassOrders.Contour
import Conjectures.ErdosTuranConjugacyClassOrders.PrimeSums

/-!
# The prime number theorem with remainder

`ψ(x) - x` and `θ(x) - x` are `O(x / (log x)^2)`, and
`π(u) = ∫_2^u ds / log s + O(u / (log u)^3)`.
-/

open Real Filter Topology MeasureTheory intervalIntegral Chebyshev
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosTuranConjugacyClassOrders

/-- The Riesz mean `∑_{n ≤ X} Λ(n) (X - n)`. -/
noncomputable def rieszP (X : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (X - n)

lemma riesz_term {X : ℝ} (hX : 0 < X) (a : ℕ → ℝ) :
    ∑' n : ℕ, a n * rieszK (n / X) = (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, a n * (X - n)) / X := by
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊X⌋₊), Finset.sum_div]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc, Nat.le_floor_iff hX.le] at hn
    have h1 : (n / X : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.2 hn.1) hX, (div_le_one hX).2 hn.2⟩
    rw [rieszK, Set.indicator_of_mem h1]
    field_simp
  · intro n hn
    rw [Finset.mem_Ioc, Nat.le_floor_iff hX.le, not_and_or] at hn
    have h1 : (n / X : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := by
      rintro ⟨h2, h3⟩
      rcases hn with hn | hn
      · have : n = 0 := by omega
        rw [this] at h2; simp at h2
      · exact hn ((div_le_one hX).1 h3)
    rw [rieszK, Set.indicator_of_notMem h1, mul_zero]

lemma sum_sub_nat (X : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (X - n) = N * X - N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
    push_cast; ring

lemma sum_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (X - n) - X ^ 2 / 2| ≤ X := by
  rw [sum_sub_nat]
  have h1 := Nat.floor_le (by linarith : 0 ≤ X)
  have h2 := Nat.lt_floor_add_one X
  have h0 : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

lemma log_pow_four_le {X : ℝ} (hX : 1 ≤ X) : log X ^ 4 ≤ 24 * X := by
  have h := Real.pow_div_factorial_le_exp (log X) (log_nonneg hX) 4
  rw [exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  norm_num [Nat.factorial] at h
  linarith

/-- `∑_{n ≤ X} Λ(n) (X - n) = X^2 / 2 + O(X^2 / (log X)^4)`. -/
lemma rieszP_bound : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, exp 1 ≤ X →
    |rieszP X - X ^ 2 / 2| ≤ K * (X ^ 2 / log X ^ 4) := by
  obtain ⟨K, hK, h⟩ := smooth_sum_le
  refine ⟨K + 24, by positivity, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (one_le_exp zero_le_one).trans hX
  have hX0 : 0 < X := by linarith
  have hu : 1 ≤ log X := (le_log_iff_exp_le hX0).2 hX
  have h1 := h X hX
  rw [riesz_term hX0, abs_div, abs_of_pos hX0, div_le_iff₀ hX0] at h1
  have h2 : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n - 1) * (X - n) =
      rieszP X - ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (X - n) := by
    rw [rieszP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h2] at h1
  have h3 : X ≤ 24 * (X ^ 2 / log X ^ 4) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [log_pow_four_le hX1]
  calc |rieszP X - X ^ 2 / 2| = |(rieszP X - ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (X - n)) +
        (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (X - n) - X ^ 2 / 2)| := by congr 1; ring
    _ ≤ K * X / log X ^ 4 * X + X := (abs_add_le _ _).trans (add_le_add h1 (sum_sub_le hX1))
    _ ≤ K * X / log X ^ 4 * X + 24 * (X ^ 2 / log X ^ 4) := by gcongr
    _ = _ := by ring

/-- Convexity: `ψ(X)` is the slope of the Riesz mean at `X`. -/
lemma rieszP_convex {X Y : ℝ} (hY : 0 ≤ Y) :
    rieszP X + (Y - X) * psi X ≤ rieszP Y := by
  have h1 : rieszP X + (Y - X) * psi X = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (Y - n) := by
    rw [rieszP, psi, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h1, rieszP]
  have h2 : ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, Λ n * (Y - n) =
      ∑ n ∈ Finset.Ioc 0 (max N ⌊Y⌋₊), if n ≤ N then Λ n * (Y - n) else 0 := fun N => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_filter]
    omega
  have h3 : ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, Λ n * (Y - n) =
      ∑ n ∈ Finset.Ioc 0 (max ⌊X⌋₊ ⌊Y⌋₊), if n ≤ ⌊Y⌋₊ then Λ n * (Y - n) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_filter]
    omega
  rw [h2, h3]
  refine Finset.sum_le_sum fun n _ => ?_
  have h4 : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h5 : n ≤ ⌊Y⌋₊
  · have h6 : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY).1 h5
    rw [ite_eq_left h5]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg h4 (by linarith)
  · have h6 : Y < n := (Nat.floor_lt hY).1 (not_le.1 h5)
    rw [ite_eq_right h5]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)
    · exact le_rfl

/-- `ψ(X) = X + O(X / (log X)^2)`. -/
lemma psi_sub_le : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, exp 4 ≤ X → |psi X - X| ≤ K * (X / log X ^ 2) := by
  obtain ⟨K, hK, h⟩ := rieszP_bound
  refine ⟨1 / 2 + 65 * K, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := (exp_pos 4).trans_le hX
  have hu : 4 ≤ log X := (le_log_iff_exp_le hX0).2 hX
  set L := log X with hL
  set d := X / L ^ 2 with hd
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ X / 2 := by
    rw [hd]; gcongr; nlinarith
  have hsq : X ^ 2 / L ^ 4 = d ^ 2 := by rw [hd]; field_simp
  have key : ∀ Y : ℝ, X / 2 ≤ Y → Y ≤ 2 * X →
      (Y - X) * psi X ≤ (Y ^ 2 - X ^ 2) / 2 + 65 * K * d ^ 2 := fun Y h1 h2 => by
    have hY0 : 0 < Y := by linarith
    have hlY : L / 2 ≤ log Y := by
      have h3 : log (X / 2) ≤ log Y := log_le_log (by positivity) h1
      rw [log_div hX0.ne' two_ne_zero] at h3
      linarith [log_two_lt_d9]
    have hYe : exp 1 ≤ Y := (le_log_iff_exp_le hY0).1 (by linarith)
    have hXe : exp 1 ≤ X := (exp_le_exp.2 (by norm_num)).trans hX
    have h4 := (abs_le.1 (h X hXe)).1
    have h5 := (abs_le.1 (h Y hYe)).2
    rw [hsq] at h4
    have h6 : Y ^ 2 / log Y ^ 4 ≤ 64 * d ^ 2 := by
      calc Y ^ 2 / log Y ^ 4 ≤ (2 * X) ^ 2 / (L / 2) ^ 4 := by gcongr
        _ = 64 * d ^ 2 := by rw [hd]; field_simp; norm_num
    have h7 := rieszP_convex (X := X) hY0.le
    have h8 : K * (Y ^ 2 / log Y ^ 4) ≤ K * (64 * d ^ 2) := by gcongr
    linarith
  have h1 := key (X + d) (by linarith) (by linarith)
  have h2 := key (X - d) (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hd0
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hd0
    nlinarith

lemma log_pow_le_sqrt {x : ℝ} (hx : 1 ≤ x) : log x ^ 2 ≤ 8 * √x ∧ log x ^ 3 ≤ 48 * √x := by
  have h0 : 0 < √x := sqrt_pos.2 (by linarith)
  have h1 : 0 ≤ log √x := log_nonneg (one_le_sqrt.2 hx)
  have h2 : log x = 2 * log √x := by rw [log_sqrt (by linarith)]; ring
  have h3 := pow_div_factorial_le_exp _ h1 2
  have h4 := pow_div_factorial_le_exp _ h1 3
  rw [exp_log h0, div_le_iff₀ (by positivity)] at h3 h4
  norm_num [Nat.factorial] at h3 h4
  rw [h2]
  constructor <;> nlinarith

/-- `θ(x) = x + O(x / (log x)^2)`. -/
lemma theta_sub_le : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → |theta x - x| ≤ K * (x / log x ^ 2) := by
  obtain ⟨K, hK, h⟩ := psi_sub_le
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨K + 8 * |C| + 32, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hq : 0 < x / log x ^ 2 := by positivity
  rcases le_total (exp 4) x with h1 | h1
  · have h2 := h x h1
    have h3 := hC x
    have h4 := theta_le_psi x
    have h5 : √x ≤ 8 * (x / log x ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [(log_pow_le_sqrt (by linarith : 1 ≤ x)).1, sqrt_nonneg x, mul_self_sqrt hx0.le]
    have h6 : C * √x ≤ |C| * (8 * (x / log x ^ 2)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg x)).trans (by gcongr)
    calc |theta x - x| = |(psi x - x) + -(psi x - theta x)| := by congr 1; ring
      _ ≤ K * (x / log x ^ 2) + |C| * (8 * (x / log x ^ 2)) := by
          refine (abs_add_le _ _).trans (add_le_add h2 ?_)
          rw [abs_neg, abs_of_nonneg (by linarith)]
          linarith
      _ ≤ _ := by nlinarith
  · have h2 : log x ≤ 4 := (log_le_iff_le_exp hx0).2 h1
    have h3 := theta_le_log4_mul_x hx0.le
    have h4 := theta_nonneg x
    have h5 : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast; linarith [log_two_lt_d9]
    have h6 : 2 * x ≤ 32 * (x / log x ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hx0 hl]
    have h7 : |theta x - x| ≤ 2 * x := by
      rw [abs_le]; constructor <;> nlinarith
    refine h7.trans (h6.trans ?_)
    gcongr
    linarith [abs_nonneg C]

lemma cont_inv_log_pow (k : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContinuousOn (fun t : ℝ => 1 / log t ^ k) (Set.uIcc a b) := fun t ht => by
  have h1 : 1 < t := (lt_min ha hb).trans_le ht.1
  exact (continuousAt_const.div ((continuousAt_log (by linarith)).pow k)
    (pow_ne_zero _ (log_pos h1).ne')).continuousWithinAt

lemma integral_log_four : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 2 ≤ u →
    ∫ t in (2 : ℝ)..u, 1 / log t ^ 4 ≤ C * (u / log u ^ 3) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨48 / log 2 ^ 4 + 16 / log 2, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hl : log 2 ≤ log u := log_le_log two_pos hu
  have hlu : 0 < log u := by linarith
  have hsu : √u ≤ u := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  set m := max 2 √u with hm
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmu : m ≤ u := max_le hu hsu
  have hlm : log u / 2 ≤ log m := by
    rw [← log_sqrt hu0.le]
    exact log_le_log (sqrt_pos.2 hu0) (le_max_right _ _)
  have hint : ∀ a b : ℝ, 1 < a → 1 < b → IntervalIntegrable (fun t : ℝ => 1 / log t ^ 4) volume a b :=
    fun a b ha hb => (cont_inv_log_pow 4 ha hb).intervalIntegrable
  have hb : ∀ a b : ℝ, 1 < a → a ≤ b →
      ∫ t in a..b, 1 / log t ^ 4 ≤ (b - a) / log a ^ 4 := fun a b ha hab => by
    have hla := log_pos ha
    have := integral_mono_on hab (hint a b ha (by linarith)) (intervalIntegrable_const
      (c := 1 / log a ^ 4)) fun t ht => by
        have : log a ≤ log t := log_le_log (by linarith) ht.1
        gcongr
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at this
    exact this
  rw [← integral_add_adjacent_intervals (hint 2 m (by norm_num) (by linarith))
    (hint m u (by linarith) (by linarith))]
  have h1 := hb 2 m (by norm_num) hm2
  have h2 := hb m u (by linarith) hmu
  have h3 : (m - 2) / log 2 ^ 4 ≤ 48 / log 2 ^ 4 * (u / log u ^ 3) := by
    have h4 : m - 2 ≤ √u := by
      rcases max_cases 2 √u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hm, h] <;> linarith [sqrt_nonneg u]
    have h5 : √u ≤ 48 * (u / log u ^ 3) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [(log_pow_le_sqrt (by linarith : 1 ≤ u)).2, sqrt_nonneg u, mul_self_sqrt hu0.le]
    calc (m - 2) / log 2 ^ 4 ≤ (48 * (u / log u ^ 3)) / log 2 ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have h4 : (u - m) / log m ^ 4 ≤ 16 / log 2 * (u / log u ^ 3) := by
    calc (u - m) / log m ^ 4 ≤ u / (log u / 2) ^ 4 := by gcongr; linarith
      _ = 16 / log u * (u / log u ^ 3) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  rw [add_mul]
  linarith

lemma integral_inv_log {u : ℝ} (hu : 2 ≤ u) :
    ∫ s in (2 : ℝ)..u, 1 / log s =
      u / log u - 2 / log 2 + ∫ t in (2 : ℝ)..u, 1 / log t ^ 2 := by
  have hi1 := int_inv_log le_rfl hu
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / log t ^ 2) volume 2 u :=
    (cont_inv_log_pow 2 one_lt_two (by linarith)).intervalIntegrable
  have h := integral_eq_sub_of_hasDerivAt (f := fun t => t / log t)
    (f' := fun t => 1 / log t - 1 / log t ^ 2) (a := 2) (b := u) (fun t ht => by
      rw [Set.uIcc_of_le hu] at ht
      have h0 : t ≠ 0 := by linarith [ht.1]
      have h1 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
      refine ((hasDerivAt_id' t).fun_div (hasDerivAt_log h0) h1).congr_deriv ?_
      field_simp) (hi1.sub hi2)
  rw [integral_sub hi1 hi2] at h
  linarith

/-- **The prime number theorem with remainder**, `π(u) = ∫_2^u ds / log s + O(u / (log u)^3)`. -/
theorem primeCountingRemainder : PrimeCountingRemainder := by
  obtain ⟨K, hK, h⟩ := theta_sub_le
  obtain ⟨C, hC, hI⟩ := integral_log_four
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨K + K * C + 96 / log 2, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hlu : 0 < log u := log_pos (by linarith)
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / log t ^ 2) volume 2 u :=
    (cont_inv_log_pow 2 one_lt_two (by linarith)).intervalIntegrable
  have hi4 : IntervalIntegrable (fun t : ℝ => 1 / log t ^ 4) volume 2 u :=
    (cont_inv_log_pow 4 one_lt_two (by linarith)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t : ℝ => theta t / (t * log t ^ 2)) volume 2 u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu]
    exact integrableOn_theta_div_id_mul_log_sq u
  have e : (Nat.primeCounting ⌊u⌋₊ : ℝ) - ∫ s in (2 : ℝ)..u, 1 / log s =
      (theta u - u) / log u + 2 / log 2 +
        ∫ t in (2 : ℝ)..u, (theta t / (t * log t ^ 2) - 1 / log t ^ 2) := by
    rw [primeCounting_eq_theta_div_log_add_integral hu, integral_inv_log hu, integral_sub hi3 hi2]
    ring
  have h1 : |(theta u - u) / log u| ≤ K * (u / log u ^ 3) := by
    rw [abs_div, abs_of_pos hlu, div_le_iff₀ hlu]
    refine (h u hu).trans (le_of_eq ?_)
    field_simp
  have h2 : |2 / log 2| ≤ 96 / log 2 * (u / log u ^ 3) := by
    have h3 : 1 ≤ 48 * (u / log u ^ 3) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h4 := (log_pow_le_sqrt (by linarith : 1 ≤ u)).2
      have h5 : √u ≤ u := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith
    rw [abs_of_pos (by positivity)]
    calc 2 / log 2 = 2 / log 2 * 1 := by ring
      _ ≤ 2 / log 2 * (48 * (u / log u ^ 3)) := by gcongr
      _ = _ := by ring
  have h3 : |∫ t in (2 : ℝ)..u, (theta t / (t * log t ^ 2) - 1 / log t ^ 2)| ≤
      K * (C * (u / log u ^ 3)) := by
    have h4 := norm_integral_le_of_norm_le (f := fun t : ℝ => theta t / (t * log t ^ 2) - 1 / log t ^ 2)
      (g := fun t => K * (1 / log t ^ 4)) hu (Eventually.of_forall fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : 0 < log t := log_pos (by linarith [ht.1])
        have h5 := h t ht.1.le
        have h6 : theta t / (t * log t ^ 2) - 1 / log t ^ 2 = (theta t - t) / (t * log t ^ 2) := by
          field_simp
        rw [h6, norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * log t ^ 2),
          div_le_iff₀ (by positivity)]
        refine h5.trans (le_of_eq ?_)
        field_simp) (hi4.const_mul K)
    rw [norm_eq_abs, intervalIntegral.integral_const_mul] at h4
    exact h4.trans (by gcongr; exact hI u hu)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
  ring

end ErdosTuranConjugacyClassOrders
