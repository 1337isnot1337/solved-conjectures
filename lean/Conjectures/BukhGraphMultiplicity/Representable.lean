import Conjectures.BukhGraphMultiplicity.Shift
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Representable numbers

For representable numbers the deficit is `O(√n)`.
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

variable {μ : ℝ}

theorem deg_mul_mult_of_conj (h : TotallyRealInt μ) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℤ}
    (hH : H.IsSymm)
    (hc : ∀ z : ℝ, 0 < mult (H.map (Int.cast : ℤ → ℝ)) z → aeval z (minpoly ℚ μ) = 0) :
    deg μ * mult (H.map (Int.cast : ℤ → ℝ)) μ = N := by
  classical
  obtain ⟨e, r, hr⟩ := h.exists_conj
  obtain ⟨U, ev, -, -, -, hev, -⟩ := exists_spectral (isSymm_cast hH)
  have h1 := hr.card_exceptional hH hev
  have h2 : #{k | ¬ ∃ j, r j = ev k} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    rw [not_not, ← hr.iff]
    refine hc _ ?_
    rw [← hev]
    exact Finset.card_pos.2 ⟨k, by simp⟩
  rw [h2, zero_add, Fintype.card_fin] at h1
  exact h1

theorem deficit_add_le (μ : ℝ) (a b : ℕ) :
    deficit μ (a + b) ≤ deficit μ a + deficit μ b := by
  have : (Es a μ + Es b μ : ℝ) ≤ Es (a + b) μ := by exact_mod_cast Es_add_le a b μ
  unfold deficit
  push_cast
  rw [add_div]; linarith

theorem deficit_le_self (h : TotallyRealInt μ) (n : ℕ) : deficit μ n ≤ n := by
  have h1 : (n : ℝ) / deg μ ≤ n :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast h.deg_pos)
  have : (0 : ℝ) ≤ Es n μ := Nat.cast_nonneg _
  unfold deficit; linarith

/-- **The square-root upper bound for representable numbers.** -/
theorem deficit_upper_sqrt (h : TotallyRealInt μ) (hrep : Representable μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, deficit μ n ≤ C * √n := by
  obtain ⟨N, H, hN, hH, hc⟩ := hrep
  have hd := h.deg_pos
  have hdM := deg_mul_mult_of_conj h hH hc
  set d := deg μ with hddef
  set M := mult (H.map (Int.cast : ℤ → ℝ)) μ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i j, |H i j| ≤ K := by
    refine ⟨∑ i, ∑ j, (H i j).natAbs, fun i j => ?_⟩
    have h1 : (H i j).natAbs ≤ ∑ i, ∑ j, (H i j).natAbs :=
      (Finset.single_le_sum (f := fun j => (H i j).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (H i j).natAbs)
          (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hblock : ∀ q : ℕ, q.Prime → K < q → deficit μ (N * q ^ 2) ≤ N * (K + 1) * q := by
    intro q hq hKq
    have : Fact q.Prime := ⟨hq⟩
    have h1 := blowup_mult H hH K hK q hKq μ
    have h2 : (M * q ^ 2 : ℝ) ≤ Es (N * q ^ 2) μ + N * (K + 1) * q := by exact_mod_cast h1
    have h3 : ((N * q ^ 2 : ℕ) : ℝ) / d = M * q ^ 2 := by
      rw [← hdM]; push_cast; field_simp
    unfold deficit
    rw [← hddef, h3]; linarith
  set C : ℝ := 8 * N * (2 * K + 3) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  set t := Nat.sqrt (n / N) with ht
  have ht1 : t ^ 2 * N ≤ n := by
    have h1 : t ^ 2 ≤ n / N := Nat.sqrt_le' _
    exact (Nat.mul_le_mul_right N h1).trans (Nat.div_mul_le_self _ _)
  have ht2 : n < (t + 1) ^ 2 * N := (Nat.div_lt_iff_lt_mul hN).1 (Nat.lt_succ_sqrt' _)
  rcases lt_or_ge t (2 * K + 2) with hsmall | hbig
  · refine (deficit_le_self h n).trans ?_
    have h1 : (n : ℝ) ≤ ((2 * K + 3) * N) ^ 2 := by
      have h2 : n ≤ ((2 * K + 3) * N) ^ 2 := by
        calc n ≤ (t + 1) ^ 2 * N := ht2.le
          _ ≤ (2 * K + 3) ^ 2 * N ^ 2 := by
              exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
                (Nat.le_self_pow two_ne_zero N)
          _ = _ := by ring
      exact_mod_cast h2
    have h2 : √(n : ℝ) ≤ (2 * K + 3) * N := (Real.sqrt_le_left (by positivity)).2 h1
    calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := hsq.symm
      _ ≤ ((2 * K + 3) * N) * √(n : ℝ) := by gcongr
      _ ≤ C * √(n : ℝ) := by gcongr; rw [hC]; nlinarith
  · obtain ⟨q, hqp, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (t / 2) (by omega)
    have hqt : q ≤ t := by omega
    have hqt' : t + 1 ≤ 2 * q := by omega
    have hKq : K < q := by omega
    have hle : N * q ^ 2 ≤ n := by
      calc N * q ^ 2 ≤ N * t ^ 2 := by gcongr
        _ = t ^ 2 * N := mul_comm _ _
        _ ≤ n := ht1
    have hbig' : n < 4 * (N * q ^ 2) := by
      calc n < (t + 1) ^ 2 * N := ht2
        _ ≤ (2 * q) ^ 2 * N := by gcongr
        _ = _ := by ring
    have hqpos := hqp.pos
    have hpos : 0 < N * q ^ 2 := by positivity
    have h1 := deficit_add_le μ (N * q ^ 2) (n - N * q ^ 2)
    rw [Nat.add_sub_cancel' hle] at h1
    have h2 := ih (n - N * q ^ 2) (by omega)
    have h3 : √((n - N * q ^ 2 : ℕ) : ℝ) ≤ 7 / 8 * √(n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub hle]
      have : (n : ℝ) < 4 * (N * q ^ 2 : ℕ) := by exact_mod_cast hbig'
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h4 : (q : ℝ) ≤ √(n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : q ^ 2 ≤ n := le_trans (Nat.le_mul_of_pos_left _ hN) hle
      exact_mod_cast this
    calc deficit μ n ≤ N * (K + 1) * q + C * √((n - N * q ^ 2 : ℕ) : ℝ) :=
          h1.trans (add_le_add (hblock q hqp hKq) h2)
      _ ≤ N * (K + 1) * √(n : ℝ) + C * (7 / 8 * √(n : ℝ)) := by gcongr
      _ = (N * (K + 1) + C * (7 / 8)) * √(n : ℝ) := by ring
      _ ≤ C * √(n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hs0
          rw [hC]; nlinarith

/-- **Theorem 2 of the deficit note.** If the conjugates of a representable number `μ` have sum
positive or below `-d`, the deficit has order exactly `√n`. -/
theorem deficit_isTheta_sqrt (h : TotallyRealInt μ)
    (hT : 0 < conjTrace μ ∨ conjTrace μ < -deg μ) (hrep : Representable μ) :
    deficit μ =Θ[Filter.atTop] fun n : ℕ => √(n : ℝ) := by
  obtain ⟨c, hc, n₀, hcn⟩ := deficit_lower_sqrt h hT
  obtain ⟨C, hC, hCn⟩ := deficit_upper_sqrt h hrep
  constructor
  · refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (deficit_nonneg h n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hCn n
  · refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    rw [Real.norm_of_nonneg (deficit_nonneg h n), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hcn n hn

end BukhGraphMultiplicity
