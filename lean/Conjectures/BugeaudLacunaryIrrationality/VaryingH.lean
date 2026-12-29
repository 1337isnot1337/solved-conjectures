import Conjectures.BugeaudLacunaryIrrationality.Formula

/-!
# The lower bound with a varying parameter `H(m)` (`PROOF.md`, Sections 1–2)

For any choice `H(m) ≥ 8` with `H(m)^3 / m → 0`, if `T_{H(m)}(m) > y m` for infinitely many
`m`, then `y ≤ μ(ξ)`; that is, `max{2, limsup T_{H(m)}(m)/m} ≤ μ(ξ)`.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset Topology
open scoped Classical

theorem rate_of_log {α β t y : ℝ} {m : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (h : Real.log α + t * Real.log β < (y - t) * m * Real.log 2) :
    α * (2 : ℝ) ^ (-(y * m)) < (β * (2 : ℝ) ^ (m : ℝ)) ^ (-t) := by
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul hα.ne' (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow (by positivity),
    Real.log_mul hβ.ne' (by positivity), Real.log_rpow (by norm_num)]
  nlinarith

theorem small_of_log {α y ε : ℝ} {m : ℕ} (hα : 0 < α) (hε : 0 < ε)
    (h : Real.log α - Real.log ε < y * m * Real.log 2) : α * (2 : ℝ) ^ (-(y * m)) < ε := by
  rw [← Real.log_lt_log_iff (by positivity) hε, Real.log_mul hα.ne' (by positivity),
    Real.log_rpow (by norm_num)]
  nlinarith

theorem log_le_self' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx; linarith

/-- `PROOF.md`, Section 2, for a varying parameter `H(m)`. -/
theorem goodApprox_of_frequently_beats_varying {n : ℕ → ℕ} (hn : IsLacunary n) (Hf : ℕ → ℕ)
    (hH8 : ∀ m, 8 ≤ Hf m) (ho : Tendsto (fun m : ℕ => (Hf m : ℝ) ^ 3 / m) atTop (𝓝 0))
    {y t : ℝ} (ht : 0 < t) (hty : t < y) (hfr : ∃ᶠ m in atTop, Beats n m (Hf m) y) :
    GoodApprox (binarySum n) t := by
  have hy : 0 < y := ht.trans hty
  obtain ⟨J, A, hJA⟩ := window_card_le_linear hn
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  -- the per-scale constants
  set E : ℕ → ℕ := fun m => Hf m * (Hf m * (J + A * Hf m))
  set α : ℕ → ℝ := fun m => 16 * (Hf m : ℝ) ^ 2
  set β : ℕ → ℝ := fun m => (Hf m : ℝ) ^ 2 * 2 ^ E m
  have hHpos : ∀ m, (1 : ℝ) ≤ Hf m := fun m => by exact_mod_cast (by have := hH8 m; omega)
  have hα : ∀ m, 0 < α m := fun m => by have := hHpos m; simp only [α]; positivity
  have hβ : ∀ m, 0 < β m := fun m => by have := hHpos m; simp only [β]; positivity
  -- logarithmic bounds by `H³`
  have hlogα : ∀ m, Real.log (α m) ≤ 16 * (Hf m : ℝ) ^ 3 := by
    intro m
    have h1 := hHpos m
    refine (log_le_self' (hα m)).trans ?_
    simp only [α]; nlinarith
  have hlogβ : ∀ m, Real.log (β m) ≤ (1 + J + A) * (Hf m : ℝ) ^ 3 := by
    intro m
    have h1 := hHpos m
    simp only [β]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (2 : ℝ) (E m)]
    have h2 : Real.log ((Hf m : ℝ) ^ 2) ≤ (Hf m : ℝ) ^ 3 :=
      (log_le_self' (by positivity)).trans (by nlinarith)
    have h3 : ((E m : ℕ) : ℝ) ≤ (J + A) * (Hf m : ℝ) ^ 3 := by
      simp only [E]; push_cast
      have : (J : ℝ) * (Hf m) ^ 2 ≤ J * (Hf m) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      nlinarith
    have h4 : ((E m : ℕ) : ℝ) * Real.log 2 ≤ (E m : ℝ) :=
      mul_le_of_le_one_right (by positivity) hl2'
    nlinarith
  -- `H³ ≤ δ m` eventually
  have hev : ∀ δ > (0 : ℝ), ∀ᶠ m : ℕ in atTop, (Hf m : ℝ) ^ 3 < δ * m := by
    intro δ hδ
    filter_upwards [ho.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with m hm hm0
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    rwa [div_lt_iff₀ this] at hm
  -- good scales produce good reduced fractions
  have hgood : ∀ m, Beats n m (Hf m) y → ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Nat.Coprime p.natAbs q ∧
      (q : ℝ) ≤ β m * 2 ^ (m : ℝ) ∧ |binarySum n - p / q| ≤ α m * (2 : ℝ) ^ (-(y * m)) := by
    intro m hb
    obtain ⟨hcap, S, c, hch, hsurv⟩ := hb
    have hym : 0 ≤ y * m := by positivity
    set T := ⌊y * m⌋₊ + 1
    have hT : T ≤ Hf m * m + 1 := by
      have : ⌊y * m⌋₊ < Hf m * m := (Nat.floor_lt hym).2 (by exact_mod_cast hcap)
      omega
    obtain ⟨p, q, hq, hqle, herr⟩ := approx_of_choice hn.1 (hH8 m) hT hch
      (fun l r hC hl hne => by
        have := hsurv l r hC hl hne
        have : ⌊y * m⌋₊ < l := (Nat.floor_lt hym).2 this
        omega)
    obtain ⟨p', q', hq', hq'le, hcop, heq⟩ := exists_reduced p hq
    refine ⟨p', q', hq', hcop, ?_, ?_⟩
    · calc (q' : ℝ) ≤ q := by exact_mod_cast hq'le
        _ ≤ (Hf m : ℝ) ^ 2 * 2 ^ (m + Hf m * (Hf m * (window n m (Hf m)).card)) := hqle
        _ ≤ (Hf m : ℝ) ^ 2 * 2 ^ (m + E m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply pow_le_pow_right₀ (by norm_num)
            have h1 := hJA (Hf m) (by have := hH8 m; omega) m
            have h2 := Nat.mul_le_mul_left (Hf m) h1
            have h3 := Nat.mul_le_mul_left (Hf m) h2
            simp only [E]; omega
        _ = β m * 2 ^ (m : ℝ) := by
            rw [Real.rpow_natCast, pow_add]; simp only [β]; ring
    · rw [heq]
      refine herr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.rpow_natCast, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : y * m < (T : ℝ) := by
        simp only [T]; push_cast; exact Nat.lt_floor_add_one _
      linarith
  have hirr := binarySum_irrational hn
  refine infinite_of_arbitrarily_close hirr _ (fun ε hε => ?_)
  set K : ℝ := 16 + t * (1 + J + A)
  have hK : 0 < K := by positivity
  have hrate : ∀ᶠ m : ℕ in atTop,
      α m * (2 : ℝ) ^ (-(y * m)) < (β m * (2 : ℝ) ^ (m : ℝ)) ^ (-t) := by
    filter_upwards [hev ((y - t) * Real.log 2 / (2 * K))
      (div_pos (mul_pos (by linarith) hl2) (by positivity))] with m hm
    refine rate_of_log (hα m) (hβ m) ?_
    have h1 := hlogα m
    have h2 := hlogβ m
    have hm' : K * (Hf m : ℝ) ^ 3 < (y - t) * Real.log 2 / 2 * m := by
      have := mul_lt_mul_of_pos_left hm hK
      have e : K * ((y - t) * Real.log 2 / (2 * K) * m) = (y - t) * Real.log 2 / 2 * m := by
        field_simp
      linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hmm : (0 : ℝ) ≤ (y - t) * Real.log 2 / 2 * m := by
      have : 0 < y - t := by linarith
      positivity
    have e2 : (y - t) * m * Real.log 2 = 2 * ((y - t) * Real.log 2 / 2 * m) := by ring
    have h3 : t * Real.log (β m) ≤ t * ((1 + J + A) * (Hf m : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left h2 ht.le
    have e3 : 16 * (Hf m : ℝ) ^ 3 + t * ((1 + J + A) * (Hf m : ℝ) ^ 3) = K * (Hf m : ℝ) ^ 3 := by
      simp only [K]; ring
    linarith
  have hsmall : ∀ᶠ m : ℕ in atTop, α m * (2 : ℝ) ^ (-(y * m)) < ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log ε * 2 / (y * Real.log 2))
    filter_upwards [hev (y * Real.log 2 / 32) (by positivity), eventually_ge_atTop N]
      with m hm hmN
    refine small_of_log (hα m) hε ?_
    have h1 := hlogα m
    have hmN' : (N : ℝ) ≤ m := by exact_mod_cast hmN
    rw [div_lt_iff₀ (mul_pos hy hl2)] at hN
    have hc : 0 < y * Real.log 2 := mul_pos hy hl2
    have h4 : (N : ℝ) * (y * Real.log 2) ≤ m * (y * Real.log 2) :=
      mul_le_mul_of_nonneg_right hmN' hc.le
    nlinarith
  obtain ⟨m, hm, hr, hs⟩ := (hfr.and_eventually (hrate.and hsmall)).exists
  obtain ⟨p, q, hq, hcop, hqle, herr⟩ := hgood m hm
  refine ⟨(p, q), ⟨hq, hcop, ?_⟩, hq, herr.trans_lt hs⟩
  refine lt_of_le_of_lt herr (lt_of_lt_of_le hr ?_)
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq) hqle (by linarith)

/-- **Formula (1), second expression, lower bound.** For any `H(m) ≥ 8` with
`H(m)^3 / m → 0`, if `T_{H(m)}(m) > y m` for infinitely many `m`, then `y ≤ μ(ξ)`. -/
theorem le_irrationalityExponent_of_frequently_beats_varying {n : ℕ → ℕ} (hn : IsLacunary n)
    (Hf : ℕ → ℕ) (hH8 : ∀ m, 8 ≤ Hf m)
    (ho : Tendsto (fun m : ℕ => (Hf m : ℝ) ^ 3 / m) atTop (𝓝 0))
    {y : ℝ} (hfr : ∃ᶠ m in atTop, Beats n m (Hf m) y) :
    (y : EReal) ≤ irrationalityExponent (binarySum n) := by
  by_cases hy : y ≤ 2
  · have h2 := two_le_irrationalityExponent (binarySum_irrational hn)
    refine le_trans ?_ h2
    have : (y : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hy
    exact this.trans (le_of_eq rfl)
  · push Not at hy
    refine le_irrationalityExponent_of_forall fun t ht => ?_
    exact goodApprox_anti (le_max_left t 1)
      (goodApprox_of_frequently_beats_varying hn Hf hH8 ho
        (lt_of_lt_of_le one_pos (le_max_right t 1)) (max_lt ht (by linarith)) hfr)

end BugeaudLacunaryIrrationality
