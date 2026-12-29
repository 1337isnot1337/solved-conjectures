import Conjectures.EffectiveSelfSimilarNormality.Freeze
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fourier cancellation near a lattice of logarithms
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

lemma abs_exp_sub_exp_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
  have h1 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (y - x)
  have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
  have h4 : 0 < Real.exp x := Real.exp_pos x
  have h5 : Real.exp (y - x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h1]
  nlinarith

lemma abs_rpow_neg_sub_le {b x y : ℝ} (hb : 1 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |b ^ (-x) - b ^ (-y)| ≤ Real.log b * |x - y| := by
  have hb0 : 0 < b := by linarith
  have hl : 0 < Real.log b := Real.log_pos hb
  rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0]
  refine (abs_exp_sub_exp_le (by nlinarith) (by nlinarith)).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_pos hl, neg_sub_neg, abs_sub_comm]

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- The estimate for the measure with frozen ratios, in the form used below. -/
lemma frozen_exp {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) {w₀ : ℝ} (hw0 : 0 < w₀) (hw1 : w₀ ≤ 1)
    {A : ℝ} (hA1 : 1 ≤ A) (m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ {ν : Measure ℝ} {p r t : Fin m → ℝ}
      (_ : IsSelfSimilar ν p r t) (_ : ∀ k, w₀ ≤ p k) {q : ℕ} (_ : 1 ≤ q) {n : Fin m → ℕ}
      (_ : ∀ i, 0 < n i) (_ : ∀ i, (n i : ℝ) / q ≤ A)
      (_ : ∀ i, |r i| = (B : ℝ) ^ (-((n i : ℝ) / q))) (_ : ∃ i, ¬ q ∣ n i) {i j : Fin m}
      (_ : i ≠ j) {ξ H : ℝ} (_ : H₀ ≤ H) (_ : ξ * ((1 - r j) * t i - (1 - r i) * t j) ≠ 0)
      (_ : H / 2 ≤ Real.logb B |ξ * ((1 - r j) * t i - (1 - r i) * t j)|),
      ‖ft ν ξ‖ ≤ 3 * Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  set lw := -Real.log w₀ with hlw
  have hlw0 : 0 ≤ lw := by have := Real.log_nonpos hw0.le hw1; linarith
  have hwe : w₀ = Real.exp (-lw) := by rw [hlw, neg_neg, Real.exp_log hw0]
  set C₁ := lw * (2 * m * A + 1) + 2 * A * Real.log B with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set c₁ := 4 * w₀ ^ 2 / 9 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 := by have : w₀ ^ 2 ≤ 1 := pow_le_one₀ hw0.le hw1
                           rw [hc₁]; linarith
  set C₀ := A + 2 + A * (2 * A + m * A ^ 2) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  -- the threshold
  have hthr : ∀ᶠ H : ℝ in atTop, 2 * C₀ * Real.log H ≤ H ^ (1 / 2 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < 1 / (2 * C₀) by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with H h1 hH
    rw [Real.norm_of_nonneg (Real.log_nonneg hH), Real.norm_of_nonneg (by positivity)] at h1
    calc 2 * C₀ * Real.log H ≤ 2 * C₀ * (1 / (2 * C₀) * H ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hthr
  refine ⟨c₁ / 80, C₁ + 40, by positivity, by linarith, by positivity, max 1 H₀, le_max_left _ _, ?_⟩
  intro ν p r t h hw q hq n hn hnA hr hnon i j hij ξ H hH hξ hV
  have hP := h.prob
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hthr := hH₀ H ((le_max_right _ _).trans hH)
  have hlH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set lH := Real.log H with hlHdef
  rcases le_or_gt (Real.exp ((C₁ + 40) * q)) lH with hbig | hsmall
  swap
  · -- the claimed bound is trivial
    have h1 : c₁ / 80 * Real.exp (-((C₁ + 40) * q)) * lH ≤ 1 := by
      calc _ ≤ 1 * Real.exp (-((C₁ + 40) * q)) * Real.exp ((C₁ + 40) * q) := by
            gcongr
            linarith
        _ = 1 := by rw [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ‖ft ν ξ‖ ≤ 1 := norm_ft_le _ _
      _ ≤ 3 * Real.exp (-1) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
          linarith [Real.exp_one_lt_three]
      _ ≤ _ := by gcongr
  have h40 : Real.exp (40 * q) ≤ lH := by
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    nlinarith
  have h80 : 80 * (q : ℝ) ≤ lH := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 40 * (q : ℝ))
    nlinarith
  set N := ⌊lH / (40 * q)⌋₊ with hN
  have hN1 : (N : ℝ) * (40 * q) ≤ lH := by
    rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have hN2 : lH / (80 * q) ≤ N := by
    have h1 : lH / (40 * q) < N + 1 := Nat.lt_floor_add_one _
    have h2 : 1 ≤ lH / (80 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : lH / (40 * q) = 2 * (lH / (80 * q)) := by field_simp; ring
    linarith
  have hfit : C₀ * (20 * q) ^ (N + 2) ≤ Real.logb B |ξ * ((1 - r j) * t i - (1 - r i) * t j)| := by
    refine le_trans ?_ hV
    have h1 : (20 * (q : ℝ)) ^ (N + 2) ≤ Real.exp (lH / 2 + 40 * q) := by
      have h2 : 20 * (q : ℝ) ≤ Real.exp (20 * q) := by linarith [Real.add_one_le_exp (20 * (q : ℝ))]
      calc _ ≤ Real.exp (20 * q) ^ (N + 2) := pow_le_pow_left₀ (by positivity) h2 _
        _ = Real.exp ((N + 2 : ℕ) * (20 * q)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by rw [Real.exp_le_exp]; push_cast; linarith
    have hHe : Real.exp (lH / 2) = H ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith), ← hlHdef]; congr 1; ring
    have hHH : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hH0 : 0 < H ^ (1 / 2 : ℝ) := by positivity
    calc _ ≤ C₀ * (H ^ (1 / 2 : ℝ) * lH) := by
          gcongr
          refine h1.trans ?_
          rw [Real.exp_add, hHe]; gcongr
      _ = H ^ (1 / 2 : ℝ) * (2 * C₀ * lH) / 2 := by ring
      _ ≤ H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) / 2 := by gcongr
      _ = _ := by rw [hHH]
  have hmain := frozen_decay hB2 hB h hw0 hw hA1 hq hn hnA hr hnon hij hξ hfit
  set e := w₀ ^ (2 * m * ⌊A * q⌋₊ + 1) * (4 * w₀ ^ 2 * (1 / (3 * (B : ℝ) ^ (A * q))) ^ 2) with he
  have helow : c₁ * Real.exp (-(C₁ * q)) ≤ e := by
    have h1 : Real.exp (-(lw * (2 * m * A + 1) * q)) ≤ w₀ ^ (2 * m * ⌊A * q⌋₊ + 1) := by
      conv_rhs => rw [hwe]
      rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
      push_cast
      have h2 : (⌊A * q⌋₊ : ℝ) ≤ A * q := Nat.floor_le (by positivity)
      have h3 : 2 * (m : ℝ) * ⌊A * q⌋₊ + 1 ≤ (2 * m * A + 1) * q := by
        have : 2 * (m : ℝ) * ⌊A * q⌋₊ ≤ 2 * m * (A * q) := by gcongr
        linarith
      calc _ ≤ (2 * (m : ℝ) * A + 1) * q * lw := by gcongr
        _ = _ := by ring
    have h2 : 4 * w₀ ^ 2 * (1 / (3 * (B : ℝ) ^ (A * q))) ^ 2
        = c₁ * Real.exp (-(2 * A * Real.log B * q)) := by
      have h3 : (B : ℝ) ^ (A * q) = Real.exp (A * Real.log B * q) := by
        rw [Real.rpow_def_of_pos hB0]; congr 1; ring
      have h4 : Real.exp (-(2 * A * Real.log B * q)) = (Real.exp (A * Real.log B * q) ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [h3, h4, hc₁]; field_simp; norm_num
    rw [he, h2]
    calc _ = Real.exp (-(lw * (2 * m * A + 1) * q)) * (c₁ * Real.exp (-(2 * A * Real.log B * q))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; rw [hC₁]; ring
      _ ≤ _ := by gcongr
  have hNe : c₁ / 80 * Real.exp (-((C₁ + 40) * q)) * lH ≤ N * e := by
    have h1 : Real.exp (-((C₁ + 40) * q)) ≤ Real.exp (-(C₁ * q)) / q := by
      rw [le_div_iff₀ hq0]
      calc _ ≤ Real.exp (-((C₁ + 40) * q)) * Real.exp (40 * q) := by
            gcongr
            linarith [Real.add_one_le_exp (40 * (q : ℝ))]
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ c₁ / 80 * (Real.exp (-(C₁ * q)) / q) * lH := by gcongr
      _ = lH / (80 * q) * (c₁ * Real.exp (-(C₁ * q))) := by field_simp
      _ ≤ _ := by gcongr
  have he1 : e ≤ 1 := by
    have h1 : 1 / (3 * (B : ℝ) ^ (A * q)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.one_le_rpow hB1.le (by positivity : 0 ≤ A * q)])
    have h2 : 0 ≤ 1 / (3 * (B : ℝ) ^ (A * q)) := by positivity
    calc e ≤ 1 * (4 * 1 ^ 2 * (1 / 2) ^ 2) := by
          rw [he]
          have h3 := pow_le_one₀ (n := 2 * m * ⌊A * q⌋₊ + 1) hw0.le hw1
          gcongr
      _ = 1 := by norm_num
  calc ‖ft ν ξ‖ ≤ (1 - e) ^ N := hmain
    _ ≤ Real.exp (-e) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg e) N
    _ = Real.exp (-(N * e)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(c₁ / 80 * Real.exp (-((C₁ + 40) * q)) * lH)) := by
        rw [Real.exp_le_exp]; linarith
    _ ≤ _ := by linarith [Real.exp_pos (-(c₁ / 80 * Real.exp (-((C₁ + 40) * q)) * lH))]

/-- **The lattice lemma.** If the numbers `-log_B |r i|` are within `B ^ (-4H)` of fractions with a
common denominator `q`, not all integers, then the Fourier transform is small for frequencies between
`B ^ H` and `B ^ (2H)`. The two maps with different fixed points are the only separation
assumption. -/
theorem lattice_decay (h : IsSelfSimilar μ p r t) {i j : Fin m}
    (hfix : (1 - r j) * t i ≠ (1 - r i) * t j) {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ q : ℕ, 1 ≤ q → ∀ P : Fin m → ℤ,
      (∀ k, |lens B r k - P k / q| ≤ (B : ℝ) ^ (-(4 * H))) → (∃ k, ¬ (q : ℤ) ∣ P k) →
      ∀ ξ : ℝ, (B : ℝ) ^ H ≤ |ξ| → |ξ| ≤ (B : ℝ) ^ (2 * H) →
        ‖ft μ ξ‖ ≤ C * Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
  have hP := h.prob
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB2r : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hB0 : (0 : ℝ) < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  have hij : i ≠ j := fun he => hfix (by rw [he])
  obtain ⟨a₀, A₀, ha0, ha, hA, hA0⟩ := exists_len_bounds
    fun k => lens_pos (b := B) hB1 h.ratio_ne h.ratio_lt k
  obtain ⟨w₀, hw0, hw⟩ : ∃ w, 0 < w ∧ ∀ k, w ≤ p k := by
    obtain ⟨k, -, hk⟩ := exists_min_image univ p ⟨i, mem_univ i⟩
    exact ⟨p k, h.weights.pos k, fun x => hk x (mem_univ x)⟩
  have hw1 : w₀ ≤ 1 := (hw i).trans (h.weights.sum ▸
    single_le_sum (f := p) (fun k _ => (h.weights.pos k).le) (mem_univ i))
  obtain ⟨c, C, hc0, hc1, hC0, H₁, hH₁1, hmain⟩ :=
    frozen_exp hB2 hB hw0 hw1 (A := A₀ + 1) (by linarith) m
  obtain ⟨-, D₀, -, -, hD₀0, -, -, hD₀⟩ := exists_code_bounds h.contracting t
  set D := (1 - r j) * t i - (1 - r i) * t j with hD
  have hDne : D ≠ 0 := sub_ne_zero.2 hfix
  set ρ := (B : ℝ) ^ (-(a₀ / 2)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB1 (by linarith)
  set Cf := 2 * Real.pi * (Real.log B * D₀ / (1 - ρ)) with hCf
  have h1ρ : 0 < 1 - ρ := by linarith
  have hCf0 : 0 ≤ Cf := by positivity
  have hsmall : ∀ ε > 0, ∀ᶠ H : ℝ in atTop, (B : ℝ) ^ (-(4 * H)) ≤ ε := by
    intro ε hε
    have h1 : Tendsto (fun H : ℝ => (B : ℝ) ^ (-(4 * H))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one _ hB1).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num)))
    exact h1.eventually (ge_mem_nhds hε)
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.1 ((hsmall _ (half_pos ha0)).and
    ((hsmall 1 one_pos).and ((hsmall (|D| / 2 / (Real.log B * (|t i| + |t j|) + 1))
      (by positivity)).and ((eventually_ge_atTop (-(2 * Real.logb B (|D| / 2)))).and
        (eventually_ge_atTop (max 1 H₁))))))
  refine ⟨c, max C (3 + Cf), hc0, lt_max_of_lt_left hC0, H₂, fun H hH q hq P hPq hnon ξ hξ1 hξ2 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hH₂ H hH
  have hH1 : 1 ≤ H := (le_max_left _ _).trans h5
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set δ := (B : ℝ) ^ (-(4 * H)) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the frozen exponents
  have hPlow : ∀ k, a₀ / 2 ≤ P k / q := fun k => by
    have := (abs_le.1 (hPq k)).2; linarith [ha k]
  have hPup : ∀ k, (P k : ℝ) / q ≤ A₀ + 1 := fun k => by
    have := (abs_le.1 (hPq k)).1; linarith [hA k]
  have hPpos : ∀ k, 0 < P k := fun k => by
    have h6 : 0 < (P k : ℝ) / q := lt_of_lt_of_le (by linarith) (hPlow k)
    have h7 : (0 : ℝ) < P k := (div_pos_iff_of_pos_right hq0).1 h6
    exact_mod_cast h7
  choose n hn using fun k => Int.eq_ofNat_of_zero_le (hPpos k).le
  have hnP : ∀ k, (P k : ℝ) = n k := fun k => by rw [hn]; simp
  let r' : Fin m → ℝ := fun k => SignType.sign (r k) * (B : ℝ) ^ (-((P k : ℝ) / q))
  have hr' : ∀ k, |r' k| = (B : ℝ) ^ (-((P k : ℝ) / q)) := fun k => by
    have h6 : |((SignType.sign (r k) : SignType) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne (h.ratio_ne k) with h7 | h7
      · simp [sign_neg h7]
      · simp [sign_pos h7]
    simp only [r']
    rw [abs_mul, h6, one_mul, abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  have hr'ρ : ∀ k, |r' k| ≤ ρ := fun k => by
    rw [hr']; exact Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith [hPlow k])
  have hrr : ∀ k, |r k - r' k| ≤ Real.log B * δ := fun k => by
    have h6 : r k = SignType.sign (r k) * (B : ℝ) ^ (-lens B r k) := by
      rw [lens, neg_neg, Real.rpow_logb hB0 hB1.ne' (abs_pos.2 (h.ratio_ne k)), sign_mul_abs]
    have h7 : |((SignType.sign (r k) : SignType) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy (r k) 0 with h7 | h7 | h7
      · simp [sign_neg h7]
      · simp [h7]
      · simp [sign_pos h7]
    calc |r k - r' k| = |((SignType.sign (r k) : SignType) : ℝ)|
          * |(B : ℝ) ^ (-lens B r k) - (B : ℝ) ^ (-((P k : ℝ) / q))| := by
          conv_lhs => rw [h6]
          rw [← abs_mul, mul_sub]
      _ ≤ 1 * (Real.log B * |lens B r k - P k / q|) := by
          gcongr
          exact abs_rpow_neg_sub_le hB1 (ha0.le.trans (ha k)) (by linarith [hPlow k])
      _ ≤ _ := by rw [one_mul]; gcongr; exact hPq k
  have hν := isSelfSimilar_map_pt t h.weights
    (fun k h6 => by have := hr' k; rw [h6, abs_zero] at this
                    exact (Real.rpow_pos_of_pos hB0 _).ne this) fun k => (hr'ρ k).trans_lt hρ1
  set D' := (1 - r' j) * t i - (1 - r' i) * t j with hD'
  have hDD : |D| / 2 ≤ |D'| := by
    have h6 : |D - D'| ≤ |D| / 2 := by
      have e1 : D - D' = -(r j - r' j) * t i + (r i - r' i) * t j := by rw [hD, hD']; ring
      calc |D - D'| ≤ Real.log B * δ * |t i| + Real.log B * δ * |t j| := by
            rw [e1]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_neg]
            gcongr
            · exact hrr j
            · exact hrr i
        _ ≤ δ * (Real.log B * (|t i| + |t j|) + 1) := by linarith
        _ ≤ |D| / 2 / (Real.log B * (|t i| + |t j|) + 1) * (Real.log B * (|t i| + |t j|) + 1) := by
            gcongr
        _ = _ := div_mul_cancel₀ _ (by positivity)
    have := abs_sub_abs_le_abs_sub D D'
    linarith
  have hD2 : 0 < |D| / 2 := by positivity
  have hξ0 : 0 < |ξ| := lt_of_lt_of_le (by positivity) hξ1
  have hξD : ξ * D' ≠ 0 :=
    mul_ne_zero (abs_pos.1 hξ0) (abs_pos.1 (hD2.trans_le hDD))
  have hV : H / 2 ≤ Real.logb B |ξ * D'| := by
    rw [abs_mul, Real.logb_mul hξ0.ne' (hD2.trans_le hDD).ne']
    have h6 : H ≤ Real.logb B |ξ| := (Real.le_logb_iff_rpow_le hB1 hξ0).2 hξ1
    have h7 : Real.logb B (|D| / 2) ≤ Real.logb B |D'| := Real.logb_le_logb_of_le hB1 hD2 hDD
    linarith
  have hfr := hmain hν hw hq (n := n) (fun k => by have := hPpos k; rw [hn] at this; exact_mod_cast this)
    (fun k => by rw [← hnP]; exact hPup k) (fun k => by rw [hr', hnP])
    (by obtain ⟨k, hk⟩ := hnon
        exact ⟨k, fun h6 => hk (by rw [hn]; exact_mod_cast h6)⟩) hij
    ((le_max_right _ _).trans h5) hξD hV
  -- the freezing error
  have hclose := norm_ft_sub_ft_le h.weights
    (pt_sub_le h.contracting hρ0.le hρ1 hr'ρ hD₀ hrr) ξ
  rw [h.map_pt] at hclose
  have hlH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hqe : Real.exp (-(C * q)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
  have herr : 2 * Real.pi * |ξ| * (Real.log B * δ * D₀ / (1 - ρ))
      ≤ Cf * Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
    have h6 : |ξ| * δ ≤ Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
      calc |ξ| * δ ≤ (B : ℝ) ^ (2 * H) * δ := by gcongr
        _ = (B : ℝ) ^ (-(2 * H)) := by rw [hδ, ← Real.rpow_add hB0]; congr 1; ring
        _ ≤ (Real.exp 1) ^ (-H) := by
            have h9 : (1 / 2 : ℝ) ≤ Real.log B := by
              have := Real.log_le_log (by norm_num) hB2r
              linarith [Real.log_two_gt_d9]
            rw [Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
              Real.exp_le_exp]
            nlinarith
        _ = Real.exp (-H) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ _ := by
            rw [Real.exp_le_exp, neg_le_neg_iff]
            calc _ ≤ 1 * 1 * Real.log H := by gcongr
              _ ≤ H := by rw [one_mul, one_mul]; exact Real.log_le_self (by linarith)
    calc _ = Cf * (|ξ| * δ) := by rw [hCf]; ring
      _ ≤ _ := by gcongr
  have hC' : Real.exp (-(c * Real.exp (-(C * q)) * Real.log H))
      ≤ Real.exp (-(c * Real.exp (-(max C (3 + Cf) * q)) * Real.log H)) := by
    gcongr
    exact le_max_left _ _
  have h6 : ‖ft μ ξ‖ ≤ (3 + Cf) * Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
    have h7 := norm_le_norm_add_norm_sub' (ft μ ξ) (ft ((codeLaw p).map (pt r' t)) ξ)
    linarith
  refine h6.trans ?_
  gcongr
  exact le_max_right _ _

end EffectiveSelfSimilarNormality
