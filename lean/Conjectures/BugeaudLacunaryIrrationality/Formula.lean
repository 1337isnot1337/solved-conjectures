import Conjectures.BugeaudLacunaryIrrationality.Gap

/-!
# The scores give lower bounds for the exponent (`PROOF.md`, Section 2)

For a lacunary sequence and a fixed `H ≥ 8`, if `T_H(m) > y m` for infinitely many `m`
(`Beats n m H y`), then `y ≤ μ(ξ)`. This is the inequality
`max{2, sup_{H ≥ 8} limsup_m T_H(m)/m} ≤ μ(ξ)` of formula (1), in threshold form.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset
open scoped Classical

/-- Counting the window: if `c * n j ≤ n (j+1)` for `j ≥ J` and `H² < c ^ k₀`, then every
window has at most `J + k₀` elements. -/
theorem window_card_le_of {n : ℕ → ℕ} (hm : StrictMono n) (h0 : 0 < n 0) {c : ℝ} (hc : 1 < c)
    {J : ℕ} (hJ : ∀ j, J ≤ j → c * n j ≤ n (j + 1)) (H k₀ : ℕ) (hk₀ : (H : ℝ) ^ 2 < c ^ k₀)
    (m : ℕ) : (window n m H).card ≤ J + k₀ := by
  have hc0 : 0 < c := by linarith
  have hgrow : ∀ j, J ≤ j → ∀ k, c ^ k * n j ≤ n (j + k) := by
    intro j hj k
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * n j = c * (c ^ k * n j) := by ring
        _ ≤ c * n (j + k) := mul_le_mul_of_nonneg_left ih hc0.le
        _ ≤ n (j + k + 1) := hJ (j + k) (by omega)
        _ = n (j + (k + 1)) := by rw [Nat.add_assoc]
  set I := (range (H * m + 1)).filter fun j => n j ∈ window n m H
  have hWI : window n m H ⊆ I.image n := by
    intro x hx
    have hx' := hx
    simp only [window, Finset.mem_filter, Finset.mem_range, Set.mem_range] at hx'
    obtain ⟨hxr, -, j, rfl⟩ := hx'
    refine Finset.mem_image.2 ⟨j, ?_, rfl⟩
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (hm.id_le j) hxr, hx⟩
  have h1 := (Finset.card_le_card hWI).trans Finset.card_image_le
  have h2 : I.card ≤ J + k₀ := by
    rw [← Finset.card_filter_add_card_filter_not (fun j => j < J)]
    have hA : (I.filter fun j => j < J).card ≤ J := by
      calc _ ≤ (range J).card := Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter] at hj; exact Finset.mem_range.2 hj.2)
        _ = J := Finset.card_range J
    have hB : (I.filter fun j => ¬ j < J).card ≤ k₀ := by
      set I2 := I.filter fun j => ¬ j < J
      by_cases hne : I2.Nonempty
      · set j₁ := I2.min' hne
        have hj₁ : j₁ ∈ I2 := I2.min'_mem hne
        have hsub : I2 ⊆ Finset.Ico j₁ (j₁ + k₀) := by
          intro j hj
          have hle : j₁ ≤ j := I2.min'_le j hj
          rw [Finset.mem_Ico]
          refine ⟨hle, ?_⟩
          by_contra hcon
          push Not at hcon
          simp only [I2, I, Finset.mem_filter, window, Finset.mem_range, Set.mem_range]
            at hj hj₁
          have hJ1 : J ≤ j₁ := by omega
          have hgr := hgrow j₁ hJ1 (j - j₁)
          rw [Nat.add_sub_cancel' hle] at hgr
          have hpow : c ^ k₀ ≤ c ^ (j - j₁) := pow_le_pow_right₀ hc.le (by omega)
          have hn1 : (0 : ℝ) < n j₁ := by
            exact_mod_cast h0.trans_le (hm.monotone (Nat.zero_le _))
          have hup : (n j : ℝ) ≤ H * m := by
            have := hj.1.2.1
            exact_mod_cast (by omega : n j ≤ H * m)
          have hlow : (m : ℝ) < H * n j₁ := by exact_mod_cast hj₁.1.2.2.1
          have hH0 : (0 : ℝ) ≤ H := by positivity
          have : (H : ℝ) ^ 2 * n j₁ < c ^ k₀ * n j₁ := mul_lt_mul_of_pos_right hk₀ hn1
          nlinarith
        calc I2.card ≤ (Finset.Ico j₁ (j₁ + k₀)).card := Finset.card_le_card hsub
          _ = k₀ := by simp
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    omega
  omega

/-- The window has boundedly many elements for fixed `H` (by lacunarity). -/
theorem window_card_le {n : ℕ → ℕ} (hn : IsLacunary n) (H : ℕ) :
    ∃ Kb : ℕ, ∀ m, (window n m H).card ≤ Kb := by
  obtain ⟨hm, h0, c, hc, J, hJ⟩ := hn
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ((H : ℝ) ^ 2) hc
  exact ⟨J + k₀, window_card_le_of hm h0 hc hJ H k₀ hk₀⟩

theorem sq_lt_two_pow {H : ℕ} (hH : 5 ≤ H) : H ^ 2 < 2 ^ H := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    omega

/-- Uniform count: `|W(m, H)| ≤ J + A H` for all `H ≥ 5` and all `m`, with constants
depending only on the sequence (this gives `|W| = O(1 + H)`, weaker than the
`O(1 + log H)` of `PROOF.md` but sufficient for the varying-`H` formula). -/
theorem window_card_le_linear {n : ℕ → ℕ} (hn : IsLacunary n) :
    ∃ J A : ℕ, ∀ H, 5 ≤ H → ∀ m, (window n m H).card ≤ J + A * H := by
  obtain ⟨hm, h0, c, hc, J, hJ⟩ := hn
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  refine ⟨J, A, fun H hH m => window_card_le_of hm h0 hc hJ H (A * H) ?_ m⟩
  have h1 : ((H : ℝ)) ^ 2 < 2 ^ H := by exact_mod_cast sq_lt_two_pow hH
  calc ((H : ℝ)) ^ 2 < 2 ^ H := h1
    _ ≤ (c ^ A) ^ H := pow_le_pow_left₀ (by norm_num) hA.le H
    _ = c ^ (A * H) := by rw [pow_mul]

/-- A rate estimate: `α 2^(-y m) < (β 2^m)^(-t)` for all large `m` when `t < y`. -/
theorem eventually_rate {α β t y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hty : t < y) :
    ∀ᶠ m : ℕ in atTop, α * (2 : ℝ) ^ (-(y * m)) < (β * (2 : ℝ) ^ (m : ℝ)) ^ (-t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hyt : 0 < (y - t) * Real.log 2 := mul_pos (by linarith) hl2
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log α + t * Real.log β) / ((y - t) * Real.log 2))
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul hα.ne' (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow (by positivity),
    Real.log_mul hβ.ne' (by positivity), Real.log_rpow (by norm_num)]
  rw [div_lt_iff₀ hyt] at hN
  nlinarith

theorem eventually_small {α y ε : ℝ} (hα : 0 < α) (hy : 0 < y) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, α * (2 : ℝ) ^ (-(y * m)) < ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log α - Real.log ε) / (y * Real.log 2))
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.log_lt_log_iff (by positivity) hε, Real.log_mul hα.ne' (by positivity),
    Real.log_rpow (by norm_num)]
  rw [div_lt_iff₀ (mul_pos hy hl2)] at hN
  have : (N : ℝ) * (y * Real.log 2) ≤ m * (y * Real.log 2) :=
    mul_le_mul_of_nonneg_right hmN (by positivity)
  nlinarith

/-- Reduction of a fraction. -/
theorem exists_reduced (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ (p' : ℤ) (q' : ℕ), 0 < q' ∧ q' ≤ q ∧ Nat.Coprime p'.natAbs q' ∧
      (p' : ℝ) / q' = (p : ℝ) / q := by
  set r : ℚ := (p : ℚ) / q
  refine ⟨r.num, r.den, r.den_pos, ?_, r.reduced, ?_⟩
  · have hd : ((r.den : ℕ) : ℤ) ∣ (q : ℤ) := by
      have := Rat.den_dvd p q
      rwa [Rat.divInt_eq_div] at this
    exact Nat.le_of_dvd hq (by exact_mod_cast hd)
  · rw [← Rat.cast_def]; simp [r]

/-- `PROOF.md`, Section 2 (fixed `H`): if `T_H(m) > y m` for infinitely many `m`, then
`GoodApprox ξ t` for every `0 < t < y`. -/
theorem goodApprox_of_frequently_beats {n : ℕ → ℕ} (hn : IsLacunary n) {H : ℕ} (hH : 8 ≤ H)
    {y t : ℝ} (ht : 0 < t) (hty : t < y) (hfr : ∃ᶠ m in atTop, Beats n m H y) :
    GoodApprox (binarySum n) t := by
  have hy : 0 < y := ht.trans hty
  obtain ⟨Kb, hKb⟩ := window_card_le hn H
  set C := H * (H * Kb)
  have hH0 : (0 : ℝ) < (H : ℝ) ^ 2 := by
    have : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    positivity
  set α : ℝ := 16 * (H : ℝ) ^ 2
  set β : ℝ := (H : ℝ) ^ 2 * 2 ^ C
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  -- for each good scale we get a reduced fraction
  have hgood : ∀ m, Beats n m H y → ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Nat.Coprime p.natAbs q ∧
      (q : ℝ) ≤ β * 2 ^ (m : ℝ) ∧ |binarySum n - p / q| ≤ α * (2 : ℝ) ^ (-(y * m)) := by
    intro m hb
    obtain ⟨hcap, S, c, hch, hsurv⟩ := hb
    have hym : 0 ≤ y * m := by positivity
    set T := ⌊y * m⌋₊ + 1
    have hT : T ≤ H * m + 1 := by
      have : ⌊y * m⌋₊ < H * m := (Nat.floor_lt hym).2 (by exact_mod_cast hcap)
      omega
    obtain ⟨p, q, hq, hqle, herr⟩ := approx_of_choice hn.1 hH hT hch (fun l r hC hl hne => by
      have := hsurv l r hC hl hne
      have : ⌊y * m⌋₊ < l := (Nat.floor_lt hym).2 this
      omega)
    obtain ⟨p', q', hq', hq'le, hcop, heq⟩ := exists_reduced p hq
    refine ⟨p', q', hq', hcop, ?_, ?_⟩
    · calc (q' : ℝ) ≤ q := by exact_mod_cast hq'le
        _ ≤ (H : ℝ) ^ 2 * 2 ^ (m + H * (H * (window n m H).card)) := hqle
        _ ≤ (H : ℝ) ^ 2 * 2 ^ (m + C) := by
            apply mul_le_mul_of_nonneg_left _ hH0.le
            apply pow_le_pow_right₀ (by norm_num)
            have := hKb m
            have : H * (window n m H).card ≤ H * Kb := Nat.mul_le_mul_left _ this
            have : H * (H * (window n m H).card) ≤ H * (H * Kb) := Nat.mul_le_mul_left _ this
            omega
        _ = β * 2 ^ (m : ℝ) := by
            rw [Real.rpow_natCast, pow_add]; ring
    · rw [heq]
      refine herr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.rpow_natCast, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : y * m < (T : ℝ) := by
        simp only [T]; push_cast; exact Nat.lt_floor_add_one _
      linarith
  -- infinitely many
  have hirr := binarySum_irrational hn
  refine infinite_of_arbitrarily_close hirr _ (fun ε hε => ?_)
  obtain ⟨m, hm, hr, hs⟩ := (hfr.and_eventually
    ((eventually_rate hα hβ hty).and (eventually_small hα hy hε))).exists
  obtain ⟨p, q, hq, hcop, hqle, herr⟩ := hgood m hm
  refine ⟨(p, q), ⟨hq, hcop, ?_⟩, hq, herr.trans_lt hs⟩
  refine lt_of_le_of_lt herr (lt_of_lt_of_le hr ?_)
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq) hqle (by linarith)

/-- **Formula (1), lower bound, fixed `H`.** If the score `T_H(m)` exceeds `y m` for
infinitely many `m`, then `y ≤ μ(ξ)`. Equivalently,
`max{2, sup_{H ≥ 8} limsup_{m→∞} T_H(m)/m} ≤ μ(ξ)`. -/
theorem le_irrationalityExponent_of_frequently_beats {n : ℕ → ℕ} (hn : IsLacunary n) {H : ℕ}
    (hH : 8 ≤ H) {y : ℝ} (hfr : ∃ᶠ m in atTop, Beats n m H y) :
    (y : EReal) ≤ irrationalityExponent (binarySum n) := by
  by_cases hy : y ≤ 2
  · have h2 := two_le_irrationalityExponent (binarySum_irrational hn)
    refine le_trans ?_ h2
    have : (y : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hy
    exact this.trans (le_of_eq rfl)
  · push Not at hy
    refine le_irrationalityExponent_of_forall fun t ht => ?_
    exact goodApprox_anti (le_max_left t 1)
      (goodApprox_of_frequently_beats hn hH (lt_of_lt_of_le one_pos (le_max_right t 1))
        (max_lt ht (by linarith)) hfr)

/-- The implication "finite test ⇒ exponent" of the prove2me formal goal
`Prove2MeLacunaryBinary.fixed_window`, under the same hypotheses. -/
theorem fixed_window_reverse (n : ℕ → ℕ) (hn : StrictMono n) (hp : 0 < n 0)
    (hl : ∃ c : ℝ, 1 < c ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j → c * n j ≤ (n (j + 1) : ℝ))
    (a : ℝ) (h : ∃ (H : ℕ) (y : ℝ), 8 ≤ H ∧ a < y ∧
      ∀ M : ℕ, ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ Beats n m H y) :
    ∃ t : ℝ, a < t ∧ GoodApprox (∑' j : ℕ, (2 : ℝ)⁻¹ ^ n j) t := by
  obtain ⟨H, y, hH, hay, hM⟩ := h
  have hlac : IsLacunary n := ⟨hn, hp, hl⟩
  have hfr : ∃ᶠ m in atTop, Beats n m H y := by
    rw [Filter.frequently_atTop]
    intro M; obtain ⟨m, -, hMm, hb⟩ := hM M; exact ⟨m, hMm, hb⟩
  have := le_irrationalityExponent_of_frequently_beats hlac hH hfr
  exact lt_irrationalityExponent_iff.1 (lt_of_lt_of_le (by exact_mod_cast hay) this)

end BugeaudLacunaryIrrationality
