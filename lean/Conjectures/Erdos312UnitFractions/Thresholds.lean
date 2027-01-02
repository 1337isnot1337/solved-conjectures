import Conjectures.Erdos312UnitFractions.PrimeSpectrum

/-!
# Prime-count thresholds (`heavy-primes.md`, `cube-threshold.md`)

Assembly of the two threshold theorems from the analytic claims of the note.
-/

namespace Erdos312UnitFractions

open Real Finset

lemma primeDivisorCount_mono (A : Multiset ℕ) {L L' : ℝ} (h : L ≤ L') :
    primeDivisorCount A L ≤ primeDivisorCount A L' :=
  Finset.card_le_card fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨h1, lt_of_lt_of_le h2 (Real.exp_le_exp.2 h)⟩

lemma le_log_of_not_lt_exp {p : ℕ} {L : ℝ} (h : ¬ (p : ℝ) < Real.exp L) :
    L ≤ Real.log p := by
  rw [not_lt] at h
  have := Real.log_le_log (Real.exp_pos L) h
  rwa [Real.log_exp] at this

/-! ### `heavy-primes.md` -/

/-- **Theorem (1) of `heavy-primes.md`.** Assuming the main estimate (1) of
`frequency-count.md`, the subsum claim of `prime-spectrum.md` and the heavy-prime count (2):
for `Δ(A) > 0`, `x = max(x₀, log (1/Δ(A)))` and every `L > 0`,
`M(A) ≤ P_A(L) + C (x + x²/L²)`. -/
theorem heavy_primes_mass (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim)
    (hH : HeavyPrimeCount) :
    ∃ C x₀ : ℝ, 0 < C ∧ 1 ≤ x₀ ∧ ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → 0 < gap A →
      ∀ L > 0, mass A ≤ primeDivisorCount A L +
        C * (max x₀ (Real.log (gap A)⁻¹) + max x₀ (Real.log (gap A)⁻¹) ^ 2 / L ^ 2) := by
  obtain ⟨C₁, x₁, hx₁, hM⟩ := mass_le_heavyPart' hF
  obtain ⟨C₂, x₂, hC₂, hT⟩ := heavy_card_total hP
  obtain ⟨C₃, x₃, hH⟩ := hH
  obtain ⟨x₄, hx₄1, hx₄⟩ := spectrum_sizes
  set x₀ := max (max x₁ x₂) (max x₃ x₄)
  set C := 1 + |C₁| + (|C₃| + 256 * C₂)
  refine ⟨C, x₀, by positivity, hx₁.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun A hA hg L hL => ?_⟩
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hxx₀ : x₀ ≤ x := le_max_left _ _
  have h1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx₀
  have h2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx₀
  have h3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx₀
  have h4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx₀
  obtain ⟨hlog, -, -⟩ := hx₄ x h4
  have hx1 : 1 ≤ x := hx₁.trans h1
  have hx0 : 0 < x := by linarith
  obtain ⟨R, hR, hm⟩ := hM A hA hg x h1 (le_max_right _ _)
  have hsplit := heavyPart_le_split hA hR L
  set B := (heavySet x R).filter (fun p : ℕ => ¬ (p : ℝ) < Real.exp L)
  have hBsum : ∑ p ∈ B, (R.count p : ℝ) * ((p : ℝ))⁻¹ ≤ B.card :=
    sum_heavy_le_card hR.1 (Finset.filter_subset _ _)
  have hBcard : (B.card : ℝ) ≤ (|C₃| + 256 * C₂) * (x / L) ^ 2 := by
    rcases lt_or_ge x L with hxL | hxL
    · -- no heavy prime is at least `e^L > e^x`
      have : B = ∅ := by
        refine Finset.filter_false_of_mem fun p hp hpL => ?_
        obtain ⟨-, -, hpe, -, -⟩ := heavy_facts hR hp
        exact hpL (lt_trans hpe (Real.exp_lt_exp.2 hxL))
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    rcases le_or_gt (16 * Real.log x) L with hLl | hLl
    · have := hH x h3 L hLl hxL B (fun p => R.count p) (fun p hp => by
          obtain ⟨hp, hpL⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpp, hlt, hpe, -, hheavy⟩ := heavy_facts hR hp
          exact ⟨hpp, le_log_of_not_lt_exp hpL, hpe, hlt, hheavy⟩)
        (not_hasCloseSubsum hR.2.2 fun p _ => le_rfl)
      have : C₃ * (x / L) ^ 2 ≤ |C₃| * (x / L) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith [sq_nonneg (x / L)]
    · have hc1 : (B.card : ℝ) ≤ (heavySet x R).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hc2 := hT x h2 A R hR
      have hl0 : 0 < Real.log x := by linarith
      have hratio : x / Real.log x ≤ 16 * (x / L) := by
        rw [div_le_iff₀ hl0, mul_comm 16, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hL]
        nlinarith
      have hsq : (x / Real.log x) ^ 2 ≤ 256 * (x / L) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hratio 2
        nlinarith
      nlinarith [abs_nonneg C₃, sq_nonneg (x / L)]
  have hxL2 : (x / L) ^ 2 = x ^ 2 / L ^ 2 := div_pow _ _ _
  rw [← hxL2]
  have : 0 ≤ (x / L) ^ 2 := sq_nonneg _
  have : (0 : ℝ) ≤ |C₃| + 256 * C₂ := by positivity
  nlinarith [abs_nonneg C₁]

/-- **Corollary of `heavy-primes.md` (1).** Under the same hypotheses, writing `K = M(A)`:
for large `K` and every `L > 0`, `P_A(L) ≤ K/2` implies
`Δ(A) ≤ exp(-c min(K, L √K))`. -/
theorem heavy_primes_bound (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim)
    (hH : HeavyPrimeCount) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K₀ ≤ mass A → ∀ L > 0,
      (primeDivisorCount A L : ℝ) ≤ mass A / 2 →
      gap A ≤ Real.exp (-c * min (mass A) (L * Real.sqrt (mass A))) := by
  obtain ⟨C, x₀, hC, hx₀, hM⟩ := heavy_primes_mass hF hP hH
  set c₁ := min (1 / (4 * C)) (1 / (2 * Real.sqrt C))
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  set c := c₁ * min 1 (Real.log 2 / x₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := mul_pos hc₁ (lt_min one_pos (by positivity))
  refine ⟨c, hc, 2, fun A hA hK L hL hPL => ?_⟩
  set K := mass A
  have hK0 : 0 < K := by linarith
  have hmin0 : 0 ≤ min K (L * Real.sqrt K) := le_min hK0.le (by positivity)
  rcases (gap_nonneg A).eq_or_lt with h0 | hg
  · rw [← h0]; exact (Real.exp_pos _).le
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hx1 : 1 ≤ x := hx₀.trans (le_max_left _ _)
  have hm := hM A hA hg L hL
  -- `c₁ min(K, L√K) ≤ x`
  have hkey : c₁ * min K (L * Real.sqrt K) ≤ x := by
    have hsum : K / 2 ≤ C * x + C * (x ^ 2 / L ^ 2) := by
      have : K ≤ K / 2 + C * (x + x ^ 2 / L ^ 2) := by linarith
      linarith
    rcases le_total (K / 4) (C * x) with hcase | hcase
    · have : K / (4 * C) ≤ x := by rw [div_le_iff₀ (by positivity)]; linarith
      have h1 : c₁ * K ≤ K / (4 * C) := by
        have := mul_le_mul_of_nonneg_right (min_le_left (1 / (4 * C)) (1 / (2 * Real.sqrt C)))
          hK0.le
        rw [show 1 / (4 * C) * K = K / (4 * C) by ring] at this
        exact this
      have h2 : c₁ * min K (L * Real.sqrt K) ≤ c₁ * K :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hc₁.le
      linarith
    · have hx2 : K * L ^ 2 / (4 * C) ≤ x ^ 2 := by
        have h1 : K / 4 ≤ C * (x ^ 2 / L ^ 2) := by linarith
        rw [div_le_iff₀ (by positivity)]
        rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h1
        nlinarith
      have h3 : L * Real.sqrt K / (2 * Real.sqrt C) ≤ x := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hK0.le, Real.sq_sqrt hC.le]
        calc L ^ 2 * K / (2 ^ 2 * C) = K * L ^ 2 / (4 * C) := by ring
          _ ≤ x ^ 2 := hx2
      have h1 : c₁ * (L * Real.sqrt K) ≤ L * Real.sqrt K / (2 * Real.sqrt C) := by
        have := mul_le_mul_of_nonneg_right (min_le_right (1 / (4 * C)) (1 / (2 * Real.sqrt C)))
          (by positivity : 0 ≤ L * Real.sqrt K)
        rw [show 1 / (2 * Real.sqrt C) * (L * Real.sqrt K) = L * Real.sqrt K / (2 * Real.sqrt C)
          by ring] at this
        exact this
      have h2 : c₁ * min K (L * Real.sqrt K) ≤ c₁ * (L * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le
      linarith
  have hcc : c ≤ c₁ := mul_le_of_le_one_right hc₁.le (min_le_left _ _)
  rcases le_total x₀ (Real.log (gap A)⁻¹) with hl | hl
  · -- `x = log (1/Δ)`
    have hx : x = Real.log (gap A)⁻¹ := max_eq_right hl
    rw [gap_eq_exp hg, ← hx]
    refine Real.exp_le_exp.2 ?_
    have : c * min K (L * Real.sqrt K) ≤ c₁ * min K (L * Real.sqrt K) :=
      mul_le_mul_of_nonneg_right hcc hmin0
    linarith
  · -- `x = x₀`: use `Δ ≤ 1/2`
    have hx : x = x₀ := max_eq_left hl
    have hg2 := gap_le_half hA (by linarith)
    have hcm : c * min K (L * Real.sqrt K) ≤ Real.log 2 := by
      have hx0pos : 0 < x₀ := by linarith
      have e1 : c * min K (L * Real.sqrt K) =
          min 1 (Real.log 2 / x₀) * (c₁ * min K (L * Real.sqrt K)) := by ring
      rw [e1]
      calc min 1 (Real.log 2 / x₀) * (c₁ * min K (L * Real.sqrt K))
          ≤ Real.log 2 / x₀ * x₀ := by
            apply mul_le_mul (min_le_right _ _) (hx ▸ hkey) (by positivity) (by positivity)
        _ = Real.log 2 := by field_simp
    have : (1 : ℝ) / 2 ≤ Real.exp (-c * min K (L * Real.sqrt K)) := by
      rw [neg_mul, Real.exp_neg, one_div]
      refine (inv_le_inv₀ two_pos (Real.exp_pos _)).2 ?_
      calc Real.exp (c * min K (L * Real.sqrt K)) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.2 hcm
        _ = 2 := Real.exp_log (by norm_num)
    linarith

/-! ### `cube-threshold.md` -/

lemma cubeCut_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : cubeCut a ≤ cubeCut b := by
  unfold cubeCut
  have ha0 : 0 < a := by linarith
  apply mul_le_mul (Real.rpow_le_rpow ha0.le hab (by norm_num))
    (pow_le_pow_left₀ (Real.log_nonneg ha) (Real.log_le_log ha0 hab) 8)
    (pow_nonneg (Real.log_nonneg ha) 8) (Real.rpow_nonneg (by linarith) _)

/-- For large `x`: `1 ≤ log x`, `16 log x ≤ L ≤ x` and `x ≤ L³`, where `L = x^{1/3}(log x)^8`. -/
lemma cube_sizes : ∃ x₁ : ℝ, 1 ≤ x₁ ∧ ∀ x ≥ x₁, 1 ≤ Real.log x ∧
    16 * Real.log x ≤ cubeCut x ∧ cubeCut x ≤ x ∧ x ≤ cubeCut x ^ 3 := by
  obtain ⟨x₁, hx₁⟩ := eventually_log_pow_le 8 (by norm_num : (0 : ℝ) < 2 / 3)
  refine ⟨max (max x₁ 4096) (Real.exp 1), le_trans (by norm_num) (le_trans (le_max_right x₁ _)
    (le_max_left _ _)), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx4 : 4096 ≤ x := le_trans (le_max_right _ _) ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hl0 : 0 ≤ Real.log x := by linarith
  have hx13 : 16 ≤ x ^ (1 / 3 : ℝ) := by
    have : (4096 : ℝ) = 16 ^ (3 : ℝ) := by norm_num
    calc (16 : ℝ) = (16 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (this ▸ hx4) (by norm_num)
  refine ⟨hlog, ?_, ?_, ?_⟩
  · unfold cubeCut
    have : Real.log x ≤ Real.log x ^ 8 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 8 := pow_le_pow_right₀ hlog (by norm_num)
    nlinarith [pow_nonneg hl0 8]
  · unfold cubeCut
    have h := hx₁ x ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc x ^ (1 / 3 : ℝ) * Real.log x ^ 8 ≤ x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  · unfold cubeCut
    have e : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [mul_pow, e]
    have : (1 : ℝ) ≤ (Real.log x ^ 8) ^ 3 := one_le_pow₀ (one_le_pow₀ hlog)
    nlinarith

/-- **Theorem (1) of `cube-threshold.md`.** Assuming the main estimate (1) of
`frequency-count.md`, the heavy-prime count (2) of `heavy-primes.md` and the two-scale subsum
claim of Section 1 of `cube-threshold.md` (which rests on the curve estimate): for
`Δ(A) > 0` and `x = max(x₀, log (1/Δ(A)))`,
`M(A) ≤ P_A(x^{1/3} (log x)^8) + C x`. -/
theorem cube_threshold_mass (hF : FrequencyMainEstimate) (hH : HeavyPrimeCount)
    (hQ : CubeSubsumClaim) :
    ∃ C x₀ : ℝ, 0 < C ∧ 1 ≤ x₀ ∧ ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → 0 < gap A →
      mass A ≤ primeDivisorCount A (cubeCut (max x₀ (Real.log (gap A)⁻¹))) +
        C * max x₀ (Real.log (gap A)⁻¹) := by
  obtain ⟨C₁, x₁, hx₁, hM⟩ := mass_le_heavyPart' hF
  obtain ⟨C₃, x₃, hH⟩ := hH
  obtain ⟨C₀, x₂, hQ⟩ := hQ
  obtain ⟨x₄, hx₄1, hx₄⟩ := cube_sizes
  set x₀ := max (max x₁ x₂) (max x₃ x₄)
  set C := 1 + |C₁| + |C₃| + |C₀|
  refine ⟨C, x₀, by positivity, hx₁.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun A hA hg => ?_⟩
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hxx₀ : x₀ ≤ x := le_max_left _ _
  have h1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx₀
  have h2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx₀
  have h3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx₀
  have h4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx₀
  obtain ⟨hlog, hL16, hLx, hL3⟩ := hx₄ x h4
  have hx1 : 1 ≤ x := hx₁.trans h1
  have hx0 : 0 < x := by linarith
  set L := cubeCut x
  have hL0 : 0 < L := by linarith [Real.log_nonneg hx1]
  obtain ⟨R, hR, hm⟩ := hM A hA hg x h1 (le_max_right _ _)
  have hsplit := heavyPart_le_split hA hR L
  set B := (heavySet x R).filter (fun p : ℕ => ¬ (p : ℝ) < Real.exp L)
  -- the count of the heavy primes above `e^L`
  have hBcard : (B.card : ℝ) ≤ |C₃| * (x / L) ^ 2 := by
    have := hH x h3 L hL16 hLx B (fun p => R.count p) (fun p hp => by
        obtain ⟨hp, hpL⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hlt, hpe, -, hheavy⟩ := heavy_facts hR hp
        exact ⟨hpp, le_log_of_not_lt_exp hpL, hpe, hlt, hheavy⟩)
      (not_hasCloseSubsum hR.2.2 fun p _ => le_rfl)
    have : C₃ * (x / L) ^ 2 ≤ |C₃| * (x / L) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  -- split `B` at mass `1/L`
  set B₁ := B.filter (fun p : ℕ => (R.count p : ℝ) * ((p : ℝ))⁻¹ < 1 / L)
  set B₂ := B.filter (fun p : ℕ => ¬ (R.count p : ℝ) * ((p : ℝ))⁻¹ < 1 / L)
  have hB : ∑ p ∈ B, (R.count p : ℝ) * ((p : ℝ))⁻¹ =
      ∑ p ∈ B₁, (R.count p : ℝ) * ((p : ℝ))⁻¹ + ∑ p ∈ B₂, (R.count p : ℝ) * ((p : ℝ))⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hB₁ : ∑ p ∈ B₁, (R.count p : ℝ) * ((p : ℝ))⁻¹ ≤ |C₃| * x := by
    have e1 : ∑ p ∈ B₁, (R.count p : ℝ) * ((p : ℝ))⁻¹ ≤ B₁.card * (1 / L) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.le
    have e2 : (B₁.card : ℝ) ≤ B.card := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _))
    have e3 : (x / L) ^ 2 * (1 / L) ≤ x := by
      rw [div_pow, div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
      have : x ^ 2 ≤ x * L ^ 3 := by nlinarith
      nlinarith
    have : |C₃| * (x / L) ^ 2 * (1 / L) ≤ |C₃| * x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
    have e4 : (B₁.card : ℝ) * (1 / L) ≤ |C₃| * (x / L) ^ 2 * (1 / L) :=
      mul_le_mul_of_nonneg_right (e2.trans hBcard) (by positivity)
    nlinarith [abs_nonneg C₃]
  have hB₂ : ∑ p ∈ B₂, (R.count p : ℝ) * ((p : ℝ))⁻¹ ≤ |C₀| * x := by
    have hsub : B₂ ⊆ heavySet x R := fun p hp =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have e1 := sum_heavy_le_card hR.1 hsub
    have e2 : (B₂.card : ℝ) < C₀ * x := by
      by_contra hc
      rw [not_lt] at hc
      refine not_hasCloseSubsum hR.2.2 (m := fun p => R.count p) (fun p _ => le_rfl)
        (hQ x h2 B₂ _ (fun p hp => ?_) hc)
      obtain ⟨hpB, hpm⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp', hpL⟩ := Finset.mem_filter.1 hpB
      obtain ⟨hpp, hlt, hpe, -, -⟩ := heavy_facts hR hp'
      refine ⟨hpp, not_lt.1 hpL, hpe, hlt, ?_⟩
      rw [not_lt] at hpm
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hpm (by positivity : (0 : ℝ) ≤ p * L)
      rw [show (p : ℝ) * L * (1 / L) = p by field_simp,
        show (p : ℝ) * L * ((R.count p : ℝ) * (p : ℝ)⁻¹) = R.count p * L by field_simp] at this
      exact this
    have : C₀ * x ≤ |C₀| * x := mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
    linarith
  have : (1 : ℝ) ≤ x := hx1
  nlinarith [abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₀]

/-- **Corollary of `cube-threshold.md` (1).** Under the same hypotheses, there are `c > 0` and
`K₀` such that `M(A) > K ≥ K₀` and `P_A(K^{1/3} (log K)^8) ≤ K/2` give `Δ(A) < e^{-cK}`.
Multiplicities and composite denominators are unrestricted. -/
theorem cube_threshold_bound (hF : FrequencyMainEstimate) (hH : HeavyPrimeCount)
    (hQ : CubeSubsumClaim) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K < mass A →
      (primeDivisorCount A (cubeCut K) : ℝ) ≤ K / 2 → gap A < Real.exp (-c * K) := by
  obtain ⟨C, x₀, hC, hx₀, hM⟩ := cube_threshold_mass hF hH hQ
  set C' := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  refine ⟨1 / (2 * C'), by positivity, 2 * C' * x₀ + 1, fun K hK A hA hm hPK => ?_⟩
  have hK0 : 0 < K := by nlinarith
  rcases (gap_nonneg A).eq_or_lt with h0 | hg
  · rw [← h0]; exact Real.exp_pos _
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hx1 : 1 ≤ x := hx₀.trans (le_max_left _ _)
  have hmx := hM A hA hg
  have hkey : K / (2 * C') < x := by
    rcases le_or_gt x K with hxK | hxK
    · have hP : (primeDivisorCount A (cubeCut x) : ℝ) ≤ K / 2 :=
        le_trans (by exact_mod_cast primeDivisorCount_mono A (cubeCut_mono hx1 hxK)) hPK
      have : C * x ≤ C' * x := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have : K / (2 * C') ≤ K / 2 := div_le_div_of_nonneg_left hK0.le two_pos (by linarith)
      linarith
  have hKx₀ : x₀ < K / (2 * C') := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hx : x = Real.log (gap A)⁻¹ := by
    rcases le_total x₀ (Real.log (gap A)⁻¹) with h | h
    · exact max_eq_right h
    · exfalso; have : x = x₀ := max_eq_left h; linarith
  rw [gap_eq_exp hg, ← hx]
  refine Real.exp_lt_exp.2 ?_
  have : -(1 / (2 * C')) * K = -(K / (2 * C')) := by ring
  linarith

end Erdos312UnitFractions
