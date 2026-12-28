import Conjectures.OneCrossSetPairs.Comparison

/-!
# Gaining a constant on every scale

Let `V k ≥ 1 / (k + 1)` be a nonincreasing sequence. Suppose that for every scale `n` one of the
values at `k + 1 = 3 * D * n` and `k + 1 = 4 * D * n` exceeds `1 / (k + 1)` by a factor `1 + δ`.
We build a comparison sequence whose tails are bounded by those of `V` and whose sum of square
roots is at least `log m - 1` plus a constant for every scale.
-/

namespace OneCrossSetPairs

open Finset

/-- The gain from one tent with left end `a` and half width `n`. -/
lemma tent_gain {σ s : ℝ} {D a n : ℕ} (hn : 0 < n) (hσ : 0 ≤ σ)
    (hσD : σ * (256 * (D : ℝ) ^ 3) ≤ 1) (hs : s = σ / (n : ℝ) ^ 2)
    (hD : a + 2 * n + 1 ≤ 4 * D * n) (hpos : ∀ l < a + 2 * n, s ≤ base l) :
    σ / 4 ≤ ∑ l ∈ Ico a (a + 2 * n), (√(base l + bump s a n l) - √(base l)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsplit : ∑ l ∈ Ico a (a + 2 * n), (√(base l + bump s a n l) - √(base l)) =
      ∑ j ∈ range n, ((√(base (a + j) + bump s a n (a + j)) - √(base (a + j))) +
        (√(base (a + n + j) + bump s a n (a + n + j)) - √(base (a + n + j)))) := by
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right a n) (by omega : a + n ≤ a + 2 * n),
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib,
      show a + n - a = n by omega, show a + 2 * n - (a + n) = n by omega]
  have hroot : ∀ l, l < a + 2 * n → root l ^ 3 ≤ (4 * D * n : ℝ) ^ 3 := by
    intro l hl
    have h1 : (l : ℝ) + 2 ≤ 4 * D * n := by exact_mod_cast (by omega : l + 2 ≤ 4 * D * n)
    exact pow_le_pow_left₀ (root_pos l).le ((root_le l).trans h1) 3
  have hterm : ∀ j ∈ range n, s * n / 2 - s ^ 2 * (4 * D * n : ℝ) ^ 3 ≤
      (√(base (a + j) + bump s a n (a + j)) - √(base (a + j))) +
        (√(base (a + n + j) + bump s a n (a + n + j)) - √(base (a + n + j))) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    rw [bump_up hj, bump_down hj]
    have h1 := sqrt_base_add (a + j) (-s) (by linarith [hpos (a + j) (by omega)])
    have h2 := sqrt_base_add (a + n + j) s (by linarith [base_pos (a + n + j)])
    have h3 := root_add (a + j) n
    rw [show a + j + n = a + n + j by omega] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hs0
    have h5 := mul_le_mul_of_nonneg_left (hroot (a + j) (by omega)) (sq_nonneg s)
    have h6 := mul_le_mul_of_nonneg_left (hroot (a + n + j) (by omega)) (sq_nonneg s)
    rw [neg_sq] at h1
    linarith
  rw [hsplit]
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs]
  have e : (n : ℝ) * (σ / (n : ℝ) ^ 2 * n / 2 - (σ / (n : ℝ) ^ 2) ^ 2 * (4 * D * n) ^ 3) =
      σ / 2 - σ * (σ * (256 * (D : ℝ) ^ 3)) / 4 := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hσD hσ]

/-- A comparison sequence after `j` scales. -/
structure Good (V : ℕ → ℝ) (m D j : ℕ) (γ : ℝ) (F : ℕ → ℝ) : Prop where
  tail : ∀ l, D * 4 ^ j ≤ l + 1 → F l = base l
  nonneg : ∀ l, 0 ≤ F l
  le : ∀ k < m, ∑ l ∈ Ico k (m - 1), F l ≤ V k - 1 / m
  gain : ∑ l ∈ range (m - 1), √(base l) + j * γ ≤ ∑ l ∈ range (m - 1), √(F l)

/-- Within distance `2 * n` below `R`, the tail `1 / (k + 1)` raised by the height of the tent is
at most `(1 + δ) / R`. -/
lemma room {δ σ : ℝ} {D n R k : ℕ} (hn : 0 < n) (hD : 2 ≤ D) (hδD : 2 ≤ δ * D)
    (hσD : σ * (8 * D) ≤ δ) (hR : 3 * D * n ≤ R) (hR' : R ≤ 4 * D * n)
    (hk : R ≤ k + 1 + 2 * n) :
    1 / ((k : ℝ) + 1) + σ / (n : ℝ) ^ 2 * n ≤ (1 + δ) / R := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hδ : 0 < δ := by
    by_contra h
    nlinarith
  have hDn : 2 * n ≤ D * n := Nat.mul_le_mul_right n hD
  have h1 : (3 : ℝ) * D * n ≤ R := by exact_mod_cast hR
  have h2 : (R : ℝ) ≤ 4 * D * n := by exact_mod_cast hR'
  have h3 : (R : ℝ) ≤ k + 1 + 2 * n := by exact_mod_cast hk
  have h4 : (2 : ℝ) * n ≤ D * n := by exact_mod_cast hDn
  have hDn0 : (0 : ℝ) < D * n := by positivity
  have hR0 : (0 : ℝ) < R := by linarith
  have hk0 : (2 : ℝ) * (D * n) ≤ k + 1 := by linarith
  have e1 : 1 / ((k : ℝ) + 1) ≤ (1 + δ / 2) / R := by
    rw [div_le_div_iff₀ (by linarith) hR0]
    have : (2 : ℝ) * n ≤ δ / 2 * (k + 1) := by
      calc (2 : ℝ) * n ≤ δ * D * n := mul_le_mul_of_nonneg_right hδD hn0.le
        _ = δ / 2 * (2 * (D * n)) := by ring
        _ ≤ δ / 2 * (k + 1) := mul_le_mul_of_nonneg_left hk0 (by positivity)
    linarith
  have e2 : σ / (n : ℝ) ^ 2 * n ≤ δ / 2 / R := by
    have : σ / (n : ℝ) ^ 2 * n = σ / n := by field_simp
    rw [this, div_le_div_iff₀ hn0 hR0]
    by_cases hσ : σ ≤ 0
    · have : 0 ≤ δ / 2 * n := by positivity
      exact (mul_nonpos_of_nonpos_of_nonneg hσ hR0.le).trans this
    · push Not at hσ
      calc σ * R ≤ σ * (4 * D * n) := mul_le_mul_of_nonneg_left h2 hσ.le
        _ = σ * (8 * D) * n / 2 := by ring
        _ ≤ δ * n / 2 := by gcongr
        _ = δ / 2 * n := by ring
  calc _ ≤ (1 + δ / 2) / R + δ / 2 / R := add_le_add e1 e2
    _ = (1 + δ) / R := by ring

/-- One more scale. -/
lemma Good.step {V : ℕ → ℝ} {m D j : ℕ} {δ σ : ℝ} {F : ℕ → ℝ} (hF : Good V m D j (σ / 4) F)
    (hD : 2 ≤ D) (hσ : 0 ≤ σ) (hδD : 2 ≤ δ * D) (hσ1 : σ * (256 * (D : ℝ) ^ 3) ≤ 1)
    (hσ2 : σ * (8 * D) ≤ δ) (hanti : Antitone V) (hm : D * 4 ^ (j + 1) ≤ m)
    (hV : V (3 * D * 4 ^ j - 1) ≥ (1 + δ) / (3 * D * 4 ^ j : ℕ) ∨
      V (4 * D * 4 ^ j - 1) ≥ (1 + δ) / (4 * D * 4 ^ j : ℕ)) :
    ∃ F', Good V m D (j + 1) (σ / 4) F' := by
  obtain ⟨n, hndef⟩ : ∃ n, n = 4 ^ j := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hndef]; positivity
  rw [← hndef] at hV
  have hm' : 4 * D * n ≤ m := by rw [hndef]; convert hm using 1; ring
  have hDn : 2 * n ≤ D * n := Nat.mul_le_mul_right n hD
  have a3 : 3 * D * n = 3 * (D * n) := by ring
  have a4 : 4 * D * n = 4 * (D * n) := by ring
  obtain ⟨R, hR3, hR4, hVR⟩ : ∃ R, 3 * D * n ≤ R ∧ R ≤ 4 * D * n ∧ V (R - 1) ≥ (1 + δ) / R := by
    rcases hV with h | h
    · exact ⟨_, le_rfl, by omega, h⟩
    · exact ⟨_, by omega, le_rfl, h⟩
  obtain ⟨a, ha⟩ : ∃ a, R = a + 2 * n + 1 := ⟨R - 2 * n - 1, by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = σ / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hFb : ∀ l, a ≤ l → F l = base l := fun l hl => hF.tail l (by rw [← hndef]; omega)
  have hsb : ∀ l < a + 2 * n, s ≤ base l := by
    intro l hl
    have h1 : (l : ℝ) + 2 ≤ 4 * D * n := by exact_mod_cast (by omega : l + 2 ≤ 4 * D * n)
    have h2 : ((l : ℝ) + 1) * (l + 2) ≤ (4 * D * n) * (4 * D * n) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : σ * (16 * (D : ℝ) ^ 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hσ) hσ1
      nlinarith [sq_nonneg (D : ℝ)]
    unfold base
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc σ * (((l : ℝ) + 1) * (l + 2)) ≤ σ * ((4 * D * n) * (4 * D * n)) :=
          mul_le_mul_of_nonneg_left h2 hσ
      _ = σ * (16 * (D : ℝ) ^ 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ 1 * (n : ℝ) ^ 2 := by gcongr
  have hbump : ∀ l, -s ≤ bump s a n l := by
    intro l
    by_cases h : l < a ∨ a + 2 * n ≤ l
    · rw [bump_outside h]; linarith
    · by_cases h2 : l < a + n
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ l)
        rw [bump_up (by omega)]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a + n ≤ l)
        rw [bump_down (by omega)]; linarith
  refine ⟨fun l => F l + bump s a n l, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have h1 : D * 4 ^ (j + 1) = 4 * D * n := by rw [hndef]; ring
    rw [h1] at hl
    change F l + bump s a n l = base l
    rw [hFb l (by omega), bump_outside (Or.inr (by omega)), add_zero]
  · intro l
    by_cases h : l < a ∨ a + 2 * n ≤ l
    · rw [bump_outside h, add_zero]
      exact hF.nonneg l
    · rw [hFb l (by omega)]
      linarith [hsb l (by omega), hbump l]
  · intro k hk
    have h1 : ∑ l ∈ Ico k (m - 1), bump s a n l = tent s a n k := by
      unfold bump
      rw [sum_Ico_telescope _ (by omega), tent_right (by omega : a + 2 * n ≤ m - 1), sub_zero]
    rw [Finset.sum_add_distrib, h1]
    by_cases h : k ≤ a ∨ a + 2 * n ≤ k
    · have : tent s a n k = 0 := h.elim tent_left tent_right
      rw [this, add_zero]
      exact hF.le k hk
    · have h2 : ∑ l ∈ Ico k (m - 1), F l = 1 / ((k : ℝ) + 1) - 1 / m := by
        rw [Finset.sum_congr rfl fun l hl => hFb l (by have := Finset.mem_Ico.1 hl; omega),
          sum_base (by omega), Nat.cast_sub (by omega)]
        simp
      have h3 := tent_le hs0 a n k
      have h4 := room hn hD hδD hσ2 hR3 hR4 (k := k) (by omega)
      have h5 : V (R - 1) ≤ V k := hanti (by omega)
      rw [← hs] at h4
      rw [h2]
      linarith
  · have h1 := tent_gain hn hσ hσ1 hs (a := a) (by omega) hsb
    have h2 : ∑ l ∈ Ico a (a + 2 * n), (√(base l + bump s a n l) - √(base l)) =
        ∑ l ∈ range (m - 1), (√(F l + bump s a n l) - √(F l)) := by
      rw [Finset.sum_congr rfl fun l hl => by rw [← hFb l (Finset.mem_Ico.1 hl).1]]
      apply Finset.sum_subset
      · intro l hl
        have := Finset.mem_Ico.1 hl
        exact Finset.mem_range.2 (by omega)
      · intro l _ hl
        rw [Finset.mem_Ico] at hl
        rw [bump_outside (by omega), add_zero, sub_self]
    rw [h2, Finset.sum_sub_distrib] at h1
    have h3 := hF.gain
    push_cast
    linarith

/-- A comparison sequence with `j` gains exists whenever `D * 4 ^ j ≤ m`. -/
lemma exists_good {V : ℕ → ℝ} {m D : ℕ} {δ σ : ℝ} (hD : 2 ≤ D) (hσ : 0 ≤ σ)
    (hδD : 2 ≤ δ * D) (hσ1 : σ * (256 * (D : ℝ) ^ 3) ≤ 1) (hσ2 : σ * (8 * D) ≤ δ)
    (hanti : Antitone V) (hV0 : ∀ k < m, 1 / ((k : ℝ) + 1) ≤ V k)
    (hV : ∀ q : ℕ, 0 < q → 4 * q ≤ m → V (3 * q - 1) ≥ (1 + δ) / (3 * q : ℕ) ∨
      V (4 * q - 1) ≥ (1 + δ) / (4 * q : ℕ)) :
    ∀ j, D * 4 ^ j ≤ m → ∃ F, Good V m D j (σ / 4) F := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨base, fun _ _ => rfl, fun l => (base_pos l).le, fun k hk => ?_, by simp⟩
    rw [sum_base (by omega), Nat.cast_sub (by omega)]
    have := hV0 k hk
    simp only [Nat.cast_one, sub_add_cancel]
    linarith
  | succ j ih =>
    intro hm
    have h1 : D * 4 ^ (j + 1) = 4 * (D * 4 ^ j) := by ring
    obtain ⟨F, hF⟩ := ih (by omega)
    refine hF.step hD hσ hδD hσ1 hσ2 hanti hm ?_
    have h2 := hV (D * 4 ^ j) (by positivity) (by omega)
    simpa only [mul_assoc] using h2

/-- The basic comparison sequence gives the main term `log m`, up to the constant `1`. -/
lemma log_le_sum_base (m : ℕ) (hm : 0 < m) :
    Real.log m - 1 ≤ ∑ l ∈ range (m - 1), √(base l) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h : ∀ k : ℕ, Real.log ((k : ℝ) + 2) - Real.log 2 ≤ ∑ l ∈ range k, √(base l) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / ((k : ℝ) + 2) ≤ √(base k) := by
        rw [sqrt_base]
        exact one_div_le_one_div_of_le (root_pos k) (root_le k)
      have h2 : Real.log ((k : ℝ) + 1 + 2) - Real.log (k + 2) ≤ 1 / ((k : ℝ) + 2) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
        ring
      push_cast
      linarith
  have h1 := h k
  have h2 : Real.log ((k : ℝ) + 1) ≤ Real.log (k + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  push_cast
  linarith

/-- The analytic part of the theorem. The constants `c > 0` and `K` depend only on `δ`. -/
theorem sum_sqrt_lower (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ K : ℝ, ∀ (N m : ℕ) (w : ℕ → ℝ), 0 < m → m ≤ N + 1 → (∀ l < N, 0 < w l) →
      (∀ l, l + 1 < N → w (l + 1) ≤ w l) →
      (∀ k < m, 1 / ((k : ℝ) + 1) ≤ ∑ l ∈ Ico k N, w l + 1 / m) →
      (∀ q : ℕ, 0 < q → 4 * q ≤ m →
        ∑ l ∈ Ico (3 * q - 1) N, w l + 1 / m ≥ (1 + δ) / (3 * q : ℕ) ∨
        ∑ l ∈ Ico (4 * q - 1) N, w l + 1 / m ≥ (1 + δ) / (4 * q : ℕ)) →
      (1 + c) * Real.log m - K ≤ ∑ l ∈ range N, √(w l) := by
  obtain ⟨D, hDδ⟩ := exists_nat_ge (2 / δ + 2)
  have hdpos : 0 < 2 / δ := by positivity
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hD0 : (0 : ℝ) < D := by linarith
  have hδD : 2 ≤ δ * D := by
    have : 2 / δ ≤ D := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  let σ : ℝ := min (1 / (256 * (D : ℝ) ^ 3)) (δ / (8 * D))
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ1 : σ * (256 * (D : ℝ) ^ 3) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
  have hσ2 : σ * (8 * D) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  let c := σ / 4 / Real.log 4
  have hc : 0 < c := by positivity
  refine ⟨c, hc, 1 + σ / 4 + (1 + c) * Real.log D, ?_⟩
  intro N m w hm hN hw hanti h0 hV
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hmD : m < D
  · have h1 : Real.log m ≤ Real.log D := Real.log_le_log hm0 (by exact_mod_cast hmD.le)
    have h2 : 0 ≤ ∑ l ∈ range N, √(w l) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + c)]
  · push Not at hmD
    let j := Nat.log 4 (m / D)
    have hquot : m / D ≠ 0 := (Nat.div_pos hmD (by omega)).ne'
    have hj : D * 4 ^ j ≤ m := by
      have := Nat.pow_log_le_self 4 hquot
      calc D * 4 ^ j ≤ D * (m / D) := Nat.mul_le_mul_left D this
        _ ≤ m := Nat.mul_div_le m D
    have hj' : m < D * 4 ^ (j + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (m / D)
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this
      rwa [mul_comm]
    let V : ℕ → ℝ := fun k => ∑ l ∈ Ico k N, w l + 1 / m
    have hVanti : Antitone V := by
      intro k k' hkk
      have : ∑ l ∈ Ico k' N, w l ≤ ∑ l ∈ Ico k N, w l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hkk)
          fun l hl _ => (hw l (Finset.mem_Ico.1 hl).2).le
      simp only [V]
      linarith
    obtain ⟨F, hF⟩ := exists_good hD2 hσ.le hδD hσ1 hσ2 hVanti h0 hV j hj
    have h1 := sum_sqrt_le N (m - 1) (by omega) w F hw hanti hF.nonneg (fun k hk => by
      have := hF.le k (by omega)
      simp only [V] at this
      linarith)
    have h2 := hF.gain
    have h3 := log_le_sum_base m hm
    have h4 : Real.log m ≤ Real.log D + (j + 1) * Real.log 4 := by
      have e : Real.log ((D : ℝ) * 4 ^ (j + 1)) = Real.log D + (j + 1) * Real.log 4 := by
        rw [Real.log_mul hD0.ne' (by positivity), Real.log_pow]
        push_cast
        ring
      rw [← e]
      exact Real.log_le_log hm0 (by exact_mod_cast hj'.le)
    have h5 : c * Real.log m ≤ c * Real.log D + (j + 1) * (σ / 4) := by
      calc c * Real.log m ≤ c * (Real.log D + (j + 1) * Real.log 4) :=
            mul_le_mul_of_nonneg_left h4 hc.le
        _ = c * Real.log D + (j + 1) * (σ / 4) := by
            simp only [c]
            field_simp
    linarith

end OneCrossSetPairs
